module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceVolume
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Matrix

import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-!
# Moonshine Groups $\Gamma_0(N)^+$ and Rescaled Atkin–Lehner Matrices

For every level $N \in \mathbb{N}$, the moonshine (Fricke–Atkin–Lehner) group
$\Gamma_0(N)^+ \le \mathrm{GL}_2(\mathbb{R})$ consists of all determinant-one rescalings
$e^{-1/2} M$ of integral Atkin–Lehner matrices $M$ attached to exact divisors $e \parallel N$.

## Main declarations

- `ModularForm.atkinLehnerGL`, `ModularForm.frickeGL`: rescaled Atkin–Lehner matrices and $W_N$.
- `ModularForm.moonshineGroup`, `ModularForm.mem_moonshineGroup_iff`: $\Gamma_0(N)^+$ and
  its exact-divisor membership characterization.
- `ModularForm.moonshineExactDivisorHom`, `ModularForm.index_gamma0_in_moonshineGroup`:
  surjective homomorphism $\Gamma_0(N)^+ \to \mathrm{ExactDivisor}(N)$ with kernel $\Gamma_0(N)$.
- `ModularForm.moonshineGroup_eq_normSL`, `ModularForm.gamma0_le_moonshineGroup`,
  `ModularForm.isBetweenGamma0AndNormalizer_moonshineGroup`,
  `ModularForm.isCofiniteOneCuspGroup_moonshineGroup`: squarefree normalizer & one-cusp structure.
- `ModularForm.index_moonshineGroup_inf_SL2Z_in_moonshineGroup`,
  `ModularForm.moonshineGroup_covolume_eq`: exact index $2^{\omega(N)}$ and hyperbolic covolume.
- `ModularForm.moonshineGroup_one`, `ModularForm.frickeGL_five_mem_moonshineGroup_and_not_mem_SL2Z`,
  `ModularForm.moonshineGroup_four_ne_normSL`: concrete non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Matrix Matrix.SpecialLinearGroup OnePoint Real Subgroup
open PaperLib.AutomorphicForm
open scoped MatrixGroups TauCeti.ExactDivisor

section AtkinLehnerGL

private def mkIntMat (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma det_mkIntMat (a b c d : ℤ) : (mkIntMat a b c d).det = a * d - b * c :=
  Matrix.det_fin_two _

private lemma det_rescaled_atkinLehner {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) :
    ((1 / Real.sqrt e) • M.map (Int.cast : ℤ → ℝ)).det = 1 := by
  have hdet : (M.map (Int.cast : ℤ → ℝ)).det = (e : ℝ) := by
    rw [Matrix.det_fin_two]; simp only [Matrix.map_apply]
    have hd := h.det_eq; rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
  rw [Matrix.det_smul, Fintype.card_fin, hdet, one_div, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg e), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr he.ne')]

/-- Determinant-one rescaling $e^{-1/2} M \in \mathrm{GL}_2(\mathbb{R})$ of an integral
Atkin–Lehner matrix $M$ with `TauCeti.IsAtkinLehnerMatrix N e M` and $0 < e$. -/
noncomputable def atkinLehnerGL (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 / Real.sqrt e) • M.map (Int.cast : ℤ → ℝ))
    (by rw [det_rescaled_atkinLehner h he]; exact one_ne_zero)

/-- Defining formula for `ModularForm.atkinLehnerGL`. -/
lemma atkinLehnerGL_def (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) :
    atkinLehnerGL N e M h he =
      Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 / Real.sqrt e) • M.map (Int.cast : ℤ → ℝ))
        (by rw [det_rescaled_atkinLehner h he]; exact one_ne_zero) := rfl

/-- Entrywise evaluation of `ModularForm.atkinLehnerGL`. -/
@[simp, grind =] theorem atkinLehnerGL_apply (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) (i j : Fin 2) :
    (atkinLehnerGL N e M h he : Matrix (Fin 2) (Fin 2) ℝ) i j = (M i j : ℝ) / Real.sqrt e := by
  simp [atkinLehnerGL_def, div_eq_inv_mul]

/-- Every rescaled Atkin–Lehner matrix has determinant $1$. -/
@[simp, grind =] theorem det_atkinLehnerGL (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) :
    (atkinLehnerGL N e M h he).det = 1 := Units.ext (det_rescaled_atkinLehner h he)

/-- Proof irrelevance in the `IsAtkinLehnerMatrix` and positivity arguments of `atkinLehnerGL`. -/
lemma atkinLehnerGL_congr {N e₁ e₂ : ℕ} {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    {h₁ : TauCeti.IsAtkinLehnerMatrix N e₁ M₁} {he₁ : 0 < e₁}
    {h₂ : TauCeti.IsAtkinLehnerMatrix N e₂ M₂} {he₂ : 0 < e₂} (he : e₁ = e₂) (hM : M₁ = M₂) :
    atkinLehnerGL N e₁ M₁ h₁ he₁ = atkinLehnerGL N e₂ M₂ h₂ he₂ := by subst he; subst hM; rfl

/-- For $e = 1$, `atkinLehnerGL` agrees with `mapGL ℝ` on $\Gamma_0(N)$. -/
theorem atkinLehnerGL_one_eq_mapGL {N : ℕ} (γ : SL(2, ℤ))
    (h : TauCeti.IsAtkinLehnerMatrix N 1 (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    atkinLehnerGL N 1 (γ : Matrix (Fin 2) (Fin 2) ℤ) h Nat.one_pos = mapGL ℝ γ := by
  ext i j; simp [mapGL_coe_matrix]

/-- The determinant-one Fricke involution
$W_N = N^{-1/2} \begin{pmatrix} 0 & -1 \\ N & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{R})$
for $N > 0$. -/
noncomputable def frickeGL (N : ℕ) (hN : 0 < N) : GL (Fin 2) ℝ :=
  atkinLehnerGL N N (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then (N : ℤ) else 0)
    ⟨by simp, by simp, by simp, by rw [Matrix.det_fin_two]; simp⟩ hN

/-- Defining formula for `ModularForm.frickeGL`. -/
lemma frickeGL_def (N : ℕ) (hN : 0 < N) :
    frickeGL N hN = atkinLehnerGL N N (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then (N : ℤ) else 0)
      ⟨by simp, by simp, by simp, by rw [Matrix.det_fin_two]; simp⟩ hN := rfl

@[simp, grind =] theorem frickeGL_apply_zero_zero (N : ℕ) (hN : 0 < N) :
    (frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by simp [frickeGL_def]

@[simp, grind =] theorem frickeGL_apply_zero_one (N : ℕ) (hN : 0 < N) :
    (frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(1 / Real.sqrt N) := by
  simp [frickeGL_def, neg_div]

@[simp, grind =] theorem frickeGL_apply_one_zero (N : ℕ) (hN : 0 < N) :
    (frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sqrt N := by
  have hsq : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  simp only [frickeGL_def, atkinLehnerGL_apply, Matrix.of_apply, one_ne_zero, false_and, ↓reduceIte,
    and_self, Int.cast_natCast]
  rw [div_eq_iff hsq, Real.mul_self_sqrt (Nat.cast_nonneg N)]

@[simp, grind =] theorem frickeGL_apply_one_one (N : ℕ) (hN : 0 < N) :
    (frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by simp [frickeGL_def]

@[simp, grind =] theorem det_frickeGL (N : ℕ) (hN : 0 < N) : (frickeGL N hN).det = 1 :=
  det_atkinLehnerGL _ _ _ _ _

/-- The Fricke matrix squares to $-I_2$ in $\mathrm{GL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem frickeGL_mul_self (N : ℕ) (hN : 0 < N) :
    frickeGL N hN * frickeGL N hN = -1 := by
  have hsq : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext i j
  change ((frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) *
    (frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]

end AtkinLehnerGL

section MoonshineGroupDefinition

private lemma eq_one_of_isAtkinLehner_m10_zero {N e : ℕ} (he : 0 < e)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N e M) (h10 : M 1 0 = 0) :
    e = 1 := by
  have hd := hM.det_eq; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  obtain ⟨a, ha⟩ := hM.dvd_apply_zero_zero; obtain ⟨d, hd'⟩ := hM.dvd_apply_one_one
  have he2 : (e : ℤ) ^ 2 ∣ (e : ℤ) :=
    ⟨a * d, by linear_combination -hd + M 1 1 * ha + (e : ℤ) * a * hd'⟩
  have hle : e ^ 2 ≤ e := Nat.le_of_dvd he (Int.natCast_dvd_natCast.mp (by exact_mod_cast he2))
  nlinarith

private lemma isAtkinLehnerMatrix_adjugate {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : TauCeti.IsAtkinLehnerMatrix N e M) : TauCeti.IsAtkinLehnerMatrix N e M.adjugate := by
  refine ⟨by simpa [Matrix.adjugate_fin_two] using h.dvd_apply_one_one,
    by simpa [Matrix.adjugate_fin_two] using h.dvd_apply_one_zero.neg_right,
    by simpa [Matrix.adjugate_fin_two] using h.dvd_apply_zero_zero, ?_⟩
  have hdet := h.det_eq; rw [Matrix.det_fin_two] at hdet ⊢
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, mul_neg, neg_neg]; linarith

private lemma atkinLehnerGL_inv {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : TauCeti.IsAtkinLehnerMatrix N e M) (he : 0 < e) :
    (atkinLehnerGL N e M h he)⁻¹ =
      atkinLehnerGL N e M.adjugate (isAtkinLehnerMatrix_adjugate h) he := by
  apply inv_eq_of_mul_eq_one_right
  have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hsq : Real.sqrt e ^ 2 = (e : ℝ) := Real.sq_sqrt (Nat.cast_nonneg e)
  have hdet : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = (e : ℝ) := by
    have hd := h.det_eq; rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
  ext i j
  change ((atkinLehnerGL N e M h he : Matrix (Fin 2) (Fin 2) ℝ) *
    (atkinLehnerGL N e M.adjugate (isAtkinLehnerMatrix_adjugate h) he :
      Matrix (Fin 2) (Fin 2) ℝ)) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, atkinLehnerGL_apply,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [div_mul_div_comm, ← sq, hsq, div_mul_div_comm, ← sq, hsq, ← add_div,
      div_eq_one_iff_eq heR]; linarith
  · ring
  · ring
  · rw [div_mul_div_comm, ← sq, hsq, div_mul_div_comm, ← sq, hsq, ← add_div,
      div_eq_one_iff_eq heR]; linarith

private lemma atkinLehnerGL_mul_exists {N e₁ e₂ : ℕ} (he₁ : e₁ ∥ N) (he₂ : e₂ ∥ N)
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h₁ : TauCeti.IsAtkinLehnerMatrix N e₁ M₁)
    (h₂ : TauCeti.IsAtkinLehnerMatrix N e₂ M₂) :
    ∃ (M₃ : Matrix (Fin 2) (Fin 2) ℤ)
      (h₃ : TauCeti.IsAtkinLehnerMatrix N (e₁ * e₂ / Nat.gcd e₁ e₂ ^ 2) M₃),
      atkinLehnerGL N e₁ M₁ h₁ he₁.pos * atkinLehnerGL N e₂ M₂ h₂ he₂.pos =
        atkinLehnerGL N (e₁ * e₂ / Nat.gcd e₁ e₂ ^ 2) M₃ h₃ (he₁.mul_div_gcd_sq he₂).pos := by
  set d := Nat.gcd e₁ e₂; set e₃ := e₁ * e₂ / d ^ 2
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left e₂ he₁.pos
  have hd_neZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  have hd1 : d ∣ e₁ := Nat.gcd_dvd_left e₁ e₂; have hd2 : d ∣ e₂ := Nat.gcd_dvd_right e₁ e₂
  have hmul_eq : d ^ 2 * e₃ = e₁ * e₂ :=
    Nat.mul_div_cancel' (by rw [sq]; exact mul_dvd_mul hd1 hd2)
  have hde3_N : (d : ℤ) * (e₃ : ℤ) ∣ (N : ℤ) := by
    have hlcm : d * e₃ = Nat.lcm e₁ e₂ :=
      Nat.eq_of_mul_eq_mul_left hd_pos (by rw [← mul_assoc, ← sq, hmul_eq, Nat.gcd_mul_lcm])
    exact_mod_cast (hlcm ▸ (he₁.lcm he₂).dvd : d * e₃ ∣ N)
  have hde3_e12 : (d : ℤ) * (e₃ : ℤ) ∣ (e₁ : ℤ) * (e₂ : ℤ) :=
    ⟨d, by have h : (d : ℤ) ^ 2 * e₃ = e₁ * e₂ := by exact_mod_cast hmul_eq
           linarith⟩
  have hd_e1 : (d : ℤ) ∣ e₁ := Int.natCast_dvd_natCast.mpr hd1
  have hd_e2 : (d : ℤ) ∣ e₂ := Int.natCast_dvd_natCast.mpr hd2
  have h00_dvd : (d : ℤ) * e₃ ∣ (M₁ * M₂) 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (hde3_e12.trans (mul_dvd_mul h₁.dvd_apply_zero_zero h₂.dvd_apply_zero_zero))
      (dvd_mul_of_dvd_right (hde3_N.trans h₂.dvd_apply_one_zero) _)
  have h01_dvd : (d : ℤ) ∣ (M₁ * M₂) 0 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hd_e1.trans h₁.dvd_apply_zero_zero) _)
      (dvd_mul_of_dvd_right (hd_e2.trans h₂.dvd_apply_one_one) _)
  have h10_dvd : (d : ℤ) * N ∣ (M₁ * M₂) 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (mul_comm (d : ℤ) N ▸
        mul_dvd_mul h₁.dvd_apply_one_zero (hd_e2.trans h₂.dvd_apply_zero_zero))
      (mul_dvd_mul (hd_e1.trans h₁.dvd_apply_one_one) h₂.dvd_apply_one_zero)
  have h11_dvd : (d : ℤ) * e₃ ∣ (M₁ * M₂) 1 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hde3_N.trans h₁.dvd_apply_one_zero) _)
      (hde3_e12.trans (mul_dvd_mul h₁.dvd_apply_one_one h₂.dvd_apply_one_one))
  let M₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ (M₁ * M₂) i j / (d : ℤ)
  have hM₃_mul : ∀ i j : Fin 2, (d : ℤ) * M₃ i j = (M₁ * M₂) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> apply Int.mul_ediv_cancel'
    exacts [(dvd_mul_right (d : ℤ) e₃).trans h00_dvd, h01_dvd,
      (dvd_mul_right (d : ℤ) N).trans h10_dvd, (dvd_mul_right (d : ℤ) e₃).trans h11_dvd]
  have h₃ : TauCeti.IsAtkinLehnerMatrix N e₃ M₃ := by
    refine ⟨?_, ?_, ?_, mul_left_cancel₀ (pow_ne_zero 2 hd_neZ) ?_⟩
    · obtain ⟨k, hk⟩ := h00_dvd; exact ⟨k, mul_left_cancel₀ hd_neZ (by rw [hM₃_mul 0 0, hk]; ring)⟩
    · obtain ⟨k, hk⟩ := h10_dvd; exact ⟨k, mul_left_cancel₀ hd_neZ (by rw [hM₃_mul 1 0, hk]; ring)⟩
    · obtain ⟨k, hk⟩ := h11_dvd; exact ⟨k, mul_left_cancel₀ hd_neZ (by rw [hM₃_mul 1 1, hk]; ring)⟩
    · have hd_eq : (d : ℤ) ^ 2 * M₃.det = (M₁ * M₂).det := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        linear_combination (d : ℤ) * M₃ 1 1 * hM₃_mul 0 0 + (M₁ * M₂) 0 0 * hM₃_mul 1 1 -
          (d : ℤ) * M₃ 1 0 * hM₃_mul 0 1 - (M₁ * M₂) 0 1 * hM₃_mul 1 0
      rw [hd_eq, Matrix.det_mul, h₁.det_eq, h₂.det_eq]; exact_mod_cast hmul_eq.symm
  refine ⟨M₃, h₃, ?_⟩
  have hsq_eq : Real.sqrt e₁ * Real.sqrt e₂ = (d : ℝ) * Real.sqrt e₃ := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg e₁), ← Nat.cast_mul, ← hmul_eq, Nat.cast_mul,
      Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg d)]
  ext i j
  change ((atkinLehnerGL N e₁ M₁ h₁ he₁.pos : Matrix (Fin 2) (Fin 2) ℝ) *
    (atkinLehnerGL N e₂ M₂ h₂ he₂.pos : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (atkinLehnerGL N e₃ M₃ h₃ (he₁.mul_div_gcd_sq he₂).pos : Matrix (Fin 2) (Fin 2) ℝ) i j
  have hent : (d : ℝ) * (M₃ i j : ℝ) =
      (M₁ i 0 : ℝ) * (M₂ 0 j : ℝ) + (M₁ i 1 : ℝ) * (M₂ 1 j : ℝ) := by
    have hZ := hM₃_mul i j; rw [Matrix.mul_apply, Fin.sum_univ_two] at hZ; exact_mod_cast hZ
  rw [Matrix.mul_apply, Fin.sum_univ_two, atkinLehnerGL_apply, atkinLehnerGL_apply,
    atkinLehnerGL_apply, atkinLehnerGL_apply, atkinLehnerGL_apply, div_mul_div_comm,
    div_mul_div_comm, ← add_div, hsq_eq, ← hent,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd_pos.ne')]

/-- The moonshine (Fricke–Atkin–Lehner) group $\Gamma_0(N)^+ \le \mathrm{GL}_2(\mathbb{R})$ of
level $N \in \mathbb{N}$, consisting of all determinant-one rescalings $e^{-1/2} M$ of
Atkin–Lehner matrices $M$ for exact divisors $e \parallel N$. -/
def moonshineGroup (N : ℕ) : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ |
    ∃ (e : ℕ) (he : e ∥ N) (M : Matrix (Fin 2) (Fin 2) ℤ) (h : TauCeti.IsAtkinLehnerMatrix N e M),
      g = atkinLehnerGL N e M h he.pos}
  one_mem' := ⟨1, TauCeti.Nat.isExactDivisor_one, 1, ⟨by simp, by simp, by simp, by simp⟩, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨e₁, he₁, M₁, h₁, rfl⟩ ⟨e₂, he₂, M₂, h₂, rfl⟩
    obtain ⟨M₃, h₃, hmul⟩ := atkinLehnerGL_mul_exists he₁ he₂ h₁ h₂
    exact ⟨e₁ * e₂ / Nat.gcd e₁ e₂ ^ 2, he₁.mul_div_gcd_sq he₂, M₃, h₃, hmul⟩
  inv_mem' := by
    rintro g ⟨e, he, M, h, rfl⟩
    exact ⟨e, he, M.adjugate, isAtkinLehnerMatrix_adjugate h, atkinLehnerGL_inv h he.pos⟩

/-- Defining formula for membership in `ModularForm.moonshineGroup`. -/
lemma mem_moonshineGroup_def {N : ℕ} {g : GL (Fin 2) ℝ} :
    (g ∈ moonshineGroup N) =
      (∃ (e : ℕ) (he : e ∥ N) (M : Matrix (Fin 2) (Fin 2) ℤ)
        (h : TauCeti.IsAtkinLehnerMatrix N e M), g = atkinLehnerGL N e M h he.pos) := rfl

/-- Characterization of membership in `ModularForm.moonshineGroup` in terms of
`TauCeti.IsAtkinLehnerMatrix` for exact divisors `e ∥ N`. -/
@[simp, grind =] theorem mem_moonshineGroup_iff {N : ℕ} {g : GL (Fin 2) ℝ} :
    g ∈ moonshineGroup N ↔
      ∃ (e : ℕ) (he : e ∥ N) (M : Matrix (Fin 2) (Fin 2) ℤ)
        (h : TauCeti.IsAtkinLehnerMatrix N e M), g = atkinLehnerGL N e M h he.pos := Iff.rfl

/-- Every element of `moonshineGroup N` has determinant $1$. -/
theorem det_eq_one_of_mem_moonshineGroup {N : ℕ} {g : GL (Fin 2) ℝ} (hg : g ∈ moonshineGroup N) :
    g.det = 1 := let ⟨e, he, M, h, hEq⟩ := hg; hEq ▸ det_atkinLehnerGL N e M h he.pos

/-- `moonshineGroup N` has determinant-one property `Subgroup.HasDetOne`. -/
instance hasDetOne_moonshineGroup (N : ℕ) : (moonshineGroup N).HasDetOne where
  det_eq hg := det_eq_one_of_mem_moonshineGroup hg

/-- Every rescaled Atkin–Lehner matrix for an exact divisor $e \parallel N$ belongs to
`moonshineGroup N`. -/
theorem atkinLehnerGL_mem_moonshineGroup {N e : ℕ} (he : e ∥ N) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N e M) :
    atkinLehnerGL N e M h he.pos ∈ moonshineGroup N := ⟨e, he, M, h, rfl⟩

/-- For every $N > 0$, the Fricke involution $W_N$ belongs to `moonshineGroup N`. -/
theorem frickeGL_mem_moonshineGroup {N : ℕ} (hN : 0 < N) : frickeGL N hN ∈ moonshineGroup N :=
  ⟨N, TauCeti.Nat.isExactDivisor_self hN.ne', _, _, rfl⟩

/-- $\Gamma_0(N)$ is contained in $\Gamma_0(N)^+$ for every level $N \in \mathbb{N}$. -/
theorem gamma0_le_moonshineGroup (N : ℕ) :
    (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) ≤ moonshineGroup N := fun _ hg ↦
  let ⟨γ, hγ, h⟩ := Subgroup.mem_map.mp hg
  let hAL := (TauCeti.isAtkinLehnerMatrix_one_iff_mem_Gamma0 γ).mpr hγ
  h ▸ ⟨1, TauCeti.Nat.isExactDivisor_one, γ, hAL, (atkinLehnerGL_one_eq_mapGL γ hAL).symm⟩

private lemma exactDivisor_eq_one_of_atkinLehnerGL_eq_one {N e : ℕ} (he : e ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (h : TauCeti.IsAtkinLehnerMatrix N e M)
    (h1 : atkinLehnerGL N e M h he.pos = 1) : e = 1 :=
  eq_one_of_isAtkinLehner_m10_zero he.pos h <| by
    have h10 : (M 1 0 : ℝ) / Real.sqrt e = 0 := by
      simpa using congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h1
    exact_mod_cast (div_eq_zero_iff.mp h10).resolve_right
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.pos)).ne'

private lemma exactDivisor_unique_of_atkinLehnerGL_eq {N e₁ e₂ : ℕ}
    (he₁ : e₁ ∥ N) (he₂ : e₂ ∥ N) {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : TauCeti.IsAtkinLehnerMatrix N e₁ M₁) (h₂ : TauCeti.IsAtkinLehnerMatrix N e₂ M₂)
    (heq : atkinLehnerGL N e₁ M₁ h₁ he₁.pos = atkinLehnerGL N e₂ M₂ h₂ he₂.pos) :
    e₁ = e₂ := by
  obtain ⟨M₃, h₃, hmul⟩ := atkinLehnerGL_mul_exists he₁ he₂ (isAtkinLehnerMatrix_adjugate h₁) h₂
  rw [← atkinLehnerGL_inv h₁ he₁.pos, heq, inv_mul_cancel] at hmul
  let q₁ : TauCeti.Nat.ExactDivisor N := ⟨e₁, he₁⟩
  let q₂ : TauCeti.Nat.ExactDivisor N := ⟨e₂, he₂⟩
  have hq : q₁ * q₂ = 1 := TauCeti.Nat.ExactDivisor.ext
    (exactDivisor_eq_one_of_atkinLehnerGL_eq_one (he₁.mul_div_gcd_sq he₂) h₃ hmul.symm)
  exact congrArg TauCeti.Nat.ExactDivisor.val (show q₁ = q₂ by
    calc q₁ = (q₁ * q₂) * q₂ := by
          rw [mul_assoc, show q₂ * q₂ = 1 by simpa using inv_mul_cancel q₂, mul_one]
      _ = q₂ := by rw [hq, one_mul])

/-- Canonical group homomorphism $\Gamma_0(N)^+ \to \mathrm{ExactDivisor}(N)$ sending each
rescaled Atkin–Lehner matrix $e^{-1/2} M$ to its exact divisor $e \parallel N$. -/
noncomputable def moonshineExactDivisorHom (N : ℕ) :
    moonshineGroup N →* TauCeti.Nat.ExactDivisor N where
  toFun g := ⟨g.property.choose, g.property.choose_spec.choose⟩
  map_one' := by
    apply TauCeti.Nat.ExactDivisor.ext
    obtain ⟨he, M, hM, h1⟩ := (1 : moonshineGroup N).property.choose_spec
    exact exactDivisor_eq_one_of_atkinLehnerGL_eq_one he hM h1.symm
  map_mul' g₁ g₂ := by
    apply TauCeti.Nat.ExactDivisor.ext
    obtain ⟨he₁, M₁, hM₁, hg₁⟩ := g₁.property.choose_spec
    obtain ⟨he₂, M₂, hM₂, hg₂⟩ := g₂.property.choose_spec
    obtain ⟨he₁₂, M₁₂, hM₁₂, hg₁₂⟩ := (g₁ * g₂).property.choose_spec
    obtain ⟨M₃, h₃, hmul⟩ := atkinLehnerGL_mul_exists he₁ he₂ hM₁ hM₂
    have heq : atkinLehnerGL N _ M₁₂ hM₁₂ he₁₂.pos =
        atkinLehnerGL N _ M₃ h₃ (he₁.mul_div_gcd_sq he₂).pos := by
      rw [← hmul, ← hg₁, ← hg₂]; exact hg₁₂.symm
    exact exactDivisor_unique_of_atkinLehnerGL_eq he₁₂ (he₁.mul_div_gcd_sq he₂) hM₁₂ h₃ heq

/-- Value of `moonshineExactDivisorHom` on a rescaled Atkin–Lehner matrix. -/
@[grind =]
theorem moonshineExactDivisorHom_atkinLehnerGL {N e : ℕ} (he : e ∥ N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (h : TauCeti.IsAtkinLehnerMatrix N e M) :
    moonshineExactDivisorHom N
      ⟨atkinLehnerGL N e M h he.pos, atkinLehnerGL_mem_moonshineGroup he M h⟩ = ⟨e, he⟩ := by
  apply TauCeti.Nat.ExactDivisor.ext
  obtain ⟨he', _, hM', heq⟩ := (atkinLehnerGL_mem_moonshineGroup he M h).choose_spec
  exact exactDivisor_unique_of_atkinLehnerGL_eq he' he hM' h heq.symm

/-- `moonshineExactDivisorHom N` is surjective onto `TauCeti.Nat.ExactDivisor N`. -/
theorem surjective_moonshineExactDivisorHom (N : ℕ) :
    Function.Surjective (moonshineExactDivisorHom N) := fun ⟨e, he⟩ ↦
  let hM := TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he
  ⟨⟨atkinLehnerGL N e (TauCeti.atkinLehnerMatrix N e) hM he.pos,
    atkinLehnerGL_mem_moonshineGroup he _ hM⟩, moonshineExactDivisorHom_atkinLehnerGL he _ hM⟩

/-- The kernel of `moonshineExactDivisorHom N` is precisely $\Gamma_0(N)$ inside
$\Gamma_0(N)^+$. -/
theorem ker_moonshineExactDivisorHom (N : ℕ) :
    (moonshineExactDivisorHom N).ker =
      ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
        (moonshineGroup N) := by
  ext ⟨g, hg⟩; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hker
    obtain ⟨_, M, hM, hg_eq⟩ := hg.choose_spec
    have he1 : hg.choose = 1 := congrArg TauCeti.Nat.ExactDivisor.val hker
    have hM1 : TauCeti.IsAtkinLehnerMatrix N 1 M := he1 ▸ hM
    let γ : SL(2, ℤ) := ⟨M, by simpa using hM1.det_eq⟩
    exact Subgroup.mem_map.mpr ⟨γ, (TauCeti.isAtkinLehnerMatrix_one_iff_mem_Gamma0 γ).mp hM1,
      by rw [← atkinLehnerGL_one_eq_mapGL γ hM1, hg_eq]; exact atkinLehnerGL_congr he1.symm rfl⟩
  · intro hmem
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hmem
    have hAL := (TauCeti.isAtkinLehnerMatrix_one_iff_mem_Gamma0 γ).mpr hγ
    have hsub : (⟨mapGL ℝ γ, hg⟩ : moonshineGroup N) =
        ⟨atkinLehnerGL N 1 γ hAL Nat.one_pos,
          atkinLehnerGL_mem_moonshineGroup TauCeti.Nat.isExactDivisor_one γ hAL⟩ :=
      Subtype.ext (atkinLehnerGL_one_eq_mapGL γ hAL).symm
    rw [hsub, moonshineExactDivisorHom_atkinLehnerGL]; rfl

/-- Exact index $[\Gamma_0(N)^+ : \Gamma_0(N)] = 2^{\omega(N)}$ for every level
$N \in \mathbb{N}$. -/
theorem index_gamma0_in_moonshineGroup (N : ℕ) :
    (((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
      (moonshineGroup N)).index = 2 ^ N.primeFactors.card := by
  rw [← ker_moonshineExactDivisorHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_moonshineExactDivisorHom N),
    Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_congr (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

/-- The strict translation periods of `moonshineGroup N` at $\infty$ are precisely $\mathbb{Z}$
for every level $N \in \mathbb{N}$. -/
theorem strictPeriods_moonshineGroup (N : ℕ) :
    (moonshineGroup N).strictPeriods = AddSubgroup.zmultiples (1 : ℝ) := by
  ext t; rw [Subgroup.mem_strictPeriods_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨e, he, M, hM, hEq⟩
    have h10 : (M 1 0 : ℝ) / Real.sqrt e = 0 := by
      simpa using (congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hEq).symm
    have he1 : e = 1 := eq_one_of_isAtkinLehner_m10_zero he.pos hM <| by
      exact_mod_cast (div_eq_zero_iff.mp h10).resolve_right
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.pos)).ne'
    have h01 : t = (M 0 1 : ℝ) := by
      simpa [he1] using congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hEq
    exact ⟨M 0 1, by simpa using h01.symm⟩
  · rintro ⟨k, rfl⟩
    simp only [zsmul_eq_mul, mul_one]
    refine gamma0_le_moonshineGroup N (Subgroup.mem_map.mpr
      ⟨ModularGroup.T ^ k, by simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow], ?_⟩)
    ext i j
    simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
      Matrix.map_apply, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- `moonshineGroup N` carries the discrete topology for every $N > 0$. -/
theorem discreteTopology_moonshineGroup {N : ℕ} (hN : 0 < N) :
    DiscreteTopology (moonshineGroup N) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let ε : ℝ := 1 / (2 * Real.sqrt N)
  have hε : 0 < ε := by positivity
  let U : Set (GL (Fin 2) ℝ) :=
    ⋂ (i : Fin 2) (j : Fin 2), (fun g : GL (Fin 2) ℝ ↦
      |(g : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j|) ⁻¹' Set.Iio ε
  have hU_open : IsOpen U :=
    have hval : Continuous (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
      Units.continuous_val
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_Iio.preimage (((continuous_apply_apply i j).comp hval |>.sub continuous_const).abs)
  have int_zero : ∀ k : ℤ, |(k : ℝ)| < 1 → k = 0 := fun k hk ↦ by
    have ⟨_, _⟩ := abs_lt.mp (show |k| < 1 by exact_mod_cast (show ((|k| : ℤ) : ℝ) < (1 : ℤ) by
      push_cast; exact hk))
    omega
  have hsub : ((↑) : moonshineGroup N → GL (Fin 2) ℝ) ⁻¹' U = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one, U,
      Set.mem_iInter]
    refine ⟨fun hU ↦ ?_, fun hg1 i j ↦ hg1 ▸ by simpa using hε⟩
    obtain ⟨e, he, M, hM, rfl⟩ := hg
    have hsq_le : Real.sqrt e ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_of_dvd hN he.dvd))
    have hsqe_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.pos)
    have hM10_zero : M 1 0 = 0 := int_zero (M 1 0) <| by
      have h10 := hU 1 0
      simp only [Set.mem_Iio, atkinLehnerGL_apply,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, abs_div,
        abs_of_pos hsqe_pos] at h10
      have h2 : ε * Real.sqrt e ≤ 1 / 2 := by
        dsimp [ε]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [(div_lt_iff₀ hsqe_pos).mp h10]
    have he1 : e = 1 := eq_one_of_isAtkinLehner_m10_zero he.pos hM hM10_zero
    have hε_le : ε ≤ 1 / 2 := by
      have h1N : (1 : ℝ) ≤ Real.sqrt N := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hN)
      dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    ext i j
    have hij := hU i j
    simp only [Set.mem_Iio, atkinLehnerGL_apply, he1, Nat.cast_one, Real.sqrt_one, div_one] at hij
    have hMeq : M i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := sub_eq_zero.mp <| int_zero _ <| by
      push_cast; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    rw [atkinLehnerGL_apply, he1, Nat.cast_one, Real.sqrt_one, div_one, hMeq]
    fin_cases i <;> fin_cases j <;> simp
  rw [← hsub]; exact hU_open.preimage continuous_subtypeVal

end MoonshineGroupDefinition

section SquarefreeStructure

/-- For every squarefree $N > 0$, $\Gamma_0(N)^+$ equals the determinant-one normalizer
`AutomorphicForm.normSL N` of $\Gamma_0(N)$. -/
theorem moonshineGroup_eq_normSL {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineGroup N = AutomorphicForm.normSL N := by
  ext g
  have hmem := AutomorphicForm.mem_normSL_iff_explicit Nat.one_pos (one_dvd 24) hN hsq g
  simp only [one_pow, one_mul, Nat.cast_one] at hmem
  rw [mem_moonshineGroup_iff, hmem]
  constructor
  · rintro ⟨e, he, M, hM, rfl⟩
    obtain ⟨α, β, γ, δ, rfl, hred⟩ :=
      hM.exists_entries he.ne_zero (Nat.mul_div_cancel' he.dvd).symm
    have hsq_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.pos)).ne'
    have hN_eq : (e : ℝ) * ((N / e : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' he.dvd
    refine ⟨e, he.dvd, he.pos, α, β, γ, δ, by linear_combination hred, ?_, by simp, ?_, ?_⟩ <;>
      simp only [atkinLehnerGL_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast, hN_eq]
    · rw [div_eq_iff hsq_ne, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg e)]
    · rw [div_eq_iff hsq_ne, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg e)]
  · rintro ⟨e, he_dvd, he_pos, α, β, γ, δ, hred, hg00, hg01, hg10, hg11⟩
    have hm : N = e * (N / e) := (Nat.mul_div_cancel' he_dvd).symm
    have he : e ∥ N := ⟨he_dvd, Nat.coprime_of_squarefree_mul (hm ▸ hsq)⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ := mkIntMat ((e : ℤ) * α) β ((N : ℤ) * γ) ((e : ℤ) * δ)
    have hM : TauCeti.IsAtkinLehnerMatrix N e M := by
      have hN_Z : (N : ℤ) = (e : ℤ) * ((N / e : ℕ) : ℤ) := by exact_mod_cast hm
      exact ⟨⟨α, rfl⟩, ⟨γ, rfl⟩, ⟨δ, rfl⟩,
        by rw [det_mkIntMat, hN_Z]; linear_combination (e : ℤ) * hred⟩
    have hsq_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)).ne'
    refine ⟨e, he, M, hM, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, atkinLehnerGL_apply, M, mkIntMat, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, Int.cast_mul, Int.cast_natCast, hg00, hg01, hg10, hg11]
    · rw [eq_div_iff hsq_ne, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg e)]
    · rw [eq_div_iff hsq_ne, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg e)]

/-- For every squarefree $N > 0$, `moonshineGroup N` lies between $\Gamma_0(N)$ and its
normalizer in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem isBetweenGamma0AndNormalizer_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    PaperLib.AutomorphicForm.IsBetweenGamma0AndNormalizer N (moonshineGroup N) :=
  (PaperLib.AutomorphicForm.isBetweenGamma0AndNormalizer_iff N (moonshineGroup N)).mpr
    ⟨hN, gamma0_le_moonshineGroup N, fun g hg ↦ by
      have h := moonshineGroup_eq_normSL hN hsq ▸ hg
      exact ⟨⟨⟨(g : Matrix (Fin 2) (Fin 2) ℝ), by simpa using congrArg Units.val h.1⟩,
        Units.ext rfl⟩, h.2⟩⟩

/-- For every squarefree $N$, the intersection $\Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}$ is
precisely $\Gamma_0(N)$. -/
theorem moonshineGroup_inf_SL2Z_eq_gamma0 {N : ℕ} (hsq : Squarefree N) :
    moonshineGroup N ⊓ 𝒮ℒ = (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) := by
  apply le_antisymm
  · rintro g ⟨⟨e, he, M, hM, hEq⟩, ⟨γ, rfl⟩⟩
    have he_sq : Squarefree e := hsq.squarefree_of_dvd he.dvd
    have hsq_ent : ∀ i j : Fin 2, (e : ℤ) * (γ i j) ^ 2 = (M i j) ^ 2 := fun i j ↦ by
      have hent : (γ i j : ℝ) = (M i j : ℝ) / Real.sqrt e := by
        simpa [mapGL_coe_matrix] using
          congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) i j) hEq
      exact_mod_cast (show (e : ℝ) * (γ i j : ℝ) ^ 2 = (M i j : ℝ) ^ 2 by
        rw [hent, div_pow, Real.sq_sqrt (Nat.cast_nonneg e),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne_zero)])
    have hdvd_sq : ∀ (k m : ℤ), (e : ℤ) * k ^ 2 = m ^ 2 → (e : ℤ) ∣ m := fun k m hkm ↦ by
      have hnat : e * Int.natAbs k ^ 2 = Int.natAbs m ^ 2 := by
        exact_mod_cast (show ((e * Int.natAbs k ^ 2 : ℕ) : ℤ) = ((Int.natAbs m ^ 2 : ℕ) : ℤ) by
          push_cast; rw [sq_abs, sq_abs]; exact hkm)
      refine Int.natCast_dvd.mpr (by
        by_cases hm0 : Int.natAbs m = 0
        · simp [hm0]
        rw [← Nat.factorization_le_iff_dvd he.ne_zero hm0]; intro p
        have hle := (Nat.factorization_le_iff_dvd he.ne_zero (pow_ne_zero 2 hm0)).mpr
          ⟨Int.natAbs k ^ 2, hnat.symm⟩ p
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
        have := (Nat.squarefree_iff_factorization_le_one he.ne_zero).mp he_sq p; omega)
    have he_dvd_01 : (e : ℤ) ∣ γ 0 1 := by
      obtain ⟨r, hr⟩ := hdvd_sq (γ 0 1) (M 0 1) (hsq_ent 0 1)
      exact hdvd_sq r (γ 0 1) (mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne_zero)
        (by rw [hsq_ent 0 1, hr]; ring)).symm
    have he_dvd_00 : (e : ℤ) ∣ γ 0 0 := by
      obtain ⟨a, ha⟩ := hM.dvd_apply_zero_zero
      exact hdvd_sq a (γ 0 0) (mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne_zero)
        (by rw [hsq_ent 0 0, ha]; ring)).symm
    have he1 : e = 1 := by
      have hdet := γ.det_coe; rw [Matrix.det_fin_two] at hdet
      have : (e : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
        (hdet ▸ dvd_sub (dvd_mul_of_dvd_left he_dvd_00 _) (dvd_mul_of_dvd_left he_dvd_01 _))
      have := he.pos; omega
    have hγM : (γ : Matrix (Fin 2) (Fin 2) ℤ) = M := by
      ext i j
      have := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) i j) hEq
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply, atkinLehnerGL_apply, he1, Nat.cast_one, Real.sqrt_one, div_one] at this
      exact_mod_cast this
    exact Subgroup.mem_map.mpr
      ⟨γ, by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, hγM]; exact hM.dvd_apply_one_zero, rfl⟩
  · exact le_inf (gamma0_le_moonshineGroup N) fun g hg ↦
      let ⟨γ, _, h⟩ := Subgroup.mem_map.mp hg; ⟨γ, h⟩

/-- Exact index $[\Gamma_0(N)^+ : \Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}] = 2^{\omega(N)}$ for
every squarefree $N$. -/
theorem index_moonshineGroup_inf_SL2Z_in_moonshineGroup {N : ℕ} (hsq : Squarefree N) :
    ((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index = 2 ^ N.primeFactors.card := by
  rw [moonshineGroup_inf_SL2Z_eq_gamma0 hsq]; exact index_gamma0_in_moonshineGroup N

private lemma isSingleCuspAtInfty_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    PaperLib.AutomorphicForm.IsSingleCuspAtInfty (moonshineGroup N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hrel_ne : ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))).relIndex
      (moonshineGroup N) ≠ 0 := by
    rw [Subgroup.relIndex, index_gamma0_in_moonshineGroup]; positivity
  have hcusp_iff : ∀ c : OnePoint ℝ, IsCusp c (moonshineGroup N) ↔ IsCusp c 𝒮ℒ := fun c ↦ by
    rw [← isCusp_iff_of_relIndex_ne_zero (gamma0_le_moonshineGroup N) hrel_ne c]
    exact ⟨fun ⟨_, hg, hpar, hfix⟩ ↦ let ⟨γ, _, h⟩ := Subgroup.mem_map.mp hg
      ⟨_, ⟨γ, h⟩, hpar, hfix⟩, AutomorphicForm.isCusp_of_rat_gamma0GL hN c⟩
  rw [PaperLib.AutomorphicForm.isSingleCuspAtInfty_iff]
  refine ⟨(hcusp_iff ∞).mpr PaperLib.AutomorphicForm.isSingleCuspAtInfty_SL2Z.isCusp_infty,
    fun c hc ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp ((hcusp_iff c).mp hc)
  set v : ℕ := Int.gcd (γ 1 0) N; set w : ℕ := N / v
  have hv_dvd : v ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd hN
  have hvw : v * w = N := Nat.mul_div_cancel' hv_dvd
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
  have hcop_vw : Nat.Coprime v w := Nat.coprime_of_squarefree_mul (hvw.symm ▸ hsq)
  have hw_exact : w ∥ N := ⟨⟨v, by rw [mul_comm, hvw]⟩,
    by rw [Nat.div_eq_of_eq_mul_left hw_pos hvw.symm]; exact hcop_vw.symm⟩
  let x : ℤ := Nat.gcdA w v; let y : ℤ := Nat.gcdB w v
  have hbez : (w : ℤ) * x + (v : ℤ) * y = 1 := by
    have := Nat.gcd_eq_gcd_ab w v; rw [hcop_vw.symm, Nat.cast_one] at this; linarith
  let γ₀ : SL(2, ℤ) :=
    ⟨mkIntMat x (-y) (v : ℤ) (w : ℤ), by rw [det_mkIntMat]; linear_combination hbez⟩
  have hlbl_eq : TauCeti.gamma0CuspLabel N γ = TauCeti.gamma0CuspLabel N γ₀ := by
    rw [TauCeti.gamma0CuspLabel_eq_iff_gcd_eq_of_squarefree hsq]
    change Int.gcd (γ 1 0) N = Int.gcd (v : ℤ) N
    rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hv_dvd]
  obtain ⟨δ, hδ, hδ10⟩ := ((CongruenceSubgroup.Gamma0 N).cuspOrbitOfSL2Z_eq_iff γ γ₀).mp
    ((TauCeti.gamma0CuspLabel_eq_iff γ γ₀).mp hlbl_eq)
  have hδ_smul : mapGL ℝ δ • (mapGL ℝ γ₀ • (∞ : OnePoint ℝ)) = mapGL ℝ γ • (∞ : OnePoint ℝ) := by
    have hfix : mapGL ℝ (γ⁻¹ * δ * γ₀) • (∞ : OnePoint ℝ) = ∞ := by
      rw [smul_infty_eq_self_iff]
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply]
      change (((γ⁻¹ * δ * γ₀) 1 0 : ℤ) : ℝ) = 0; rw [hδ10, Int.cast_zero]
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul] at hfix
    simpa [smul_inv_smul] using congrArg (mapGL ℝ γ • ·) hfix
  let Wmat : Matrix (Fin 2) (Fin 2) ℤ := mkIntMat ((w : ℤ) * x) (-y) (N : ℤ) (w : ℤ)
  have hWmat : TauCeti.IsAtkinLehnerMatrix N w Wmat := by
    have hNZ : (N : ℤ) = (v : ℤ) * (w : ℤ) := by exact_mod_cast hvw.symm
    exact ⟨⟨x, rfl⟩, ⟨1, by simp [Wmat, mkIntMat]⟩, ⟨1, by simp [Wmat, mkIntMat]⟩,
      by rw [det_mkIntMat, hNZ]; linear_combination (w : ℤ) * hbez⟩
  let W : GL (Fin 2) ℝ := atkinLehnerGL N w Wmat hWmat hw_exact.pos
  have hW_smul : W • (∞ : OnePoint ℝ) = mapGL ℝ γ₀ • (∞ : OnePoint ℝ) := by
    have hγ₀_ent (i j : Fin 2) : (mapGL ℝ γ₀ : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ₀ i j : ℝ) := by
      simp [mapGL_coe_matrix]
    rw [smul_infty_eq_ite, smul_infty_eq_ite, hγ₀_ent, hγ₀_ent]
    have hsqw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw_exact.pos)).ne'
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hwR : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_exact.ne_zero
    have hvwR : (v : ℝ) * (w : ℝ) = (N : ℝ) := by exact_mod_cast hvw
    simp only [W, atkinLehnerGL_apply, γ₀, Wmat, mkIntMat, Matrix.of_apply,
      one_ne_zero, ↓reduceIte, Int.cast_natCast, Int.cast_mul, div_ne_zero hNR hsqw, hvR]
    congr 1; field_simp [hsqw, hNR, hvR, hwR]; rw [← hvwR]; ring
  exact ⟨W⁻¹ * (mapGL ℝ δ)⁻¹, (moonshineGroup N).mul_mem
      ((moonshineGroup N).inv_mem (atkinLehnerGL_mem_moonshineGroup hw_exact Wmat hWmat))
      ((moonshineGroup N).inv_mem (gamma0_le_moonshineGroup N (Subgroup.mem_map.mpr ⟨δ, hδ, rfl⟩))),
    by rw [mul_smul, ← hδ_smul, inv_smul_smul, ← hW_smul, inv_smul_smul]⟩

/-- For every squarefree $N > 0$, $\Gamma_0(N)^+$ is a cofinite one-cusp Fuchsian group in the
sense of `PaperLib.AutomorphicForm.IsCofiniteOneCuspGroup`. -/
theorem isCofiniteOneCuspGroup_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    PaperLib.AutomorphicForm.IsCofiniteOneCuspGroup (moonshineGroup N) := by
  have hper := strictPeriods_moonshineGroup N
  have hdisc : DiscreteTopology (moonshineGroup N).strictPeriods := by rw [hper]; infer_instance
  have hmul : AddSubgroup.zmultiples (moonshineGroup N).strictWidthInfty =
      AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← @Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (moonshineGroup N) hdisc, hper]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul ▸ AddSubgroup.mem_zmultiples _)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul.symm ▸ AddSubgroup.mem_zmultiples _)
  simp only [zsmul_eq_mul, mul_one] at hk hm
  have hsw : (moonshineGroup N).strictWidthInfty = 1 := by
    have hnn := (moonshineGroup N).strictWidthInfty_nonneg
    rcases Int.eq_one_or_neg_one_of_mul_eq_one'
        (by exact_mod_cast (show (m : ℝ) * (k : ℝ) = 1 by rw [hk, hm]) : m * k = 1) with
      ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simpa using hk.symm
    · linarith [show (moonshineGroup N).strictWidthInfty = -1 by simpa using hk.symm]
  have hneg : (-1 : GL (Fin 2) ℝ) ∈ moonshineGroup N := gamma0_le_moonshineGroup N
    (Subgroup.mem_map.mpr ⟨-1, by simp [CongruenceSubgroup.Gamma0_mem],
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩)
  have : NeZero N := ⟨hN.ne'⟩
  let Γ₀ : Subgroup (GL (Fin 2) ℝ) := (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))
  have hfin₁ : (moonshineGroup N).IsFiniteRelIndex Γ₀ :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex_eq_one.mpr (gamma0_le_moonshineGroup N)]; exact one_ne_zero)
  have hfin₂ : Γ₀.IsFiniteRelIndex (moonshineGroup N) :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex, index_gamma0_in_moonshineGroup N]; positivity)
  let hArith : (moonshineGroup N).IsArithmetic :=
    ⟨Subgroup.Commensurable.trans ⟨hfin₁, hfin₂⟩ Subgroup.IsArithmetic.is_commensurable⟩
  have hcof : @Subgroup.IsCofinite (@Subgroup.detOnePSLImage (moonshineGroup N)
      (hasDetOne_moonshineGroup N)) :=
    @Subgroup.isCofinite_detOnePSLImage (moonshineGroup N) (hasDetOne_moonshineGroup N) hArith
  exact (PaperLib.AutomorphicForm.isCofiniteOneCuspGroup_iff (moonshineGroup N)).mpr
    ⟨discreteTopology_moonshineGroup hN, ⟨hasDetOne_moonshineGroup N, hcof⟩,
      isSingleCuspAtInfty_moonshineGroup hN hsq, hsw,
      by rw [Subgroup.widthInfty, Subgroup.adjoinNegOne_eq_self_iff.mpr hneg, hsw]⟩

/-- Exact Gauss–Bonnet hyperbolic covolume formula for $\Gamma_0(N)^+$ at squarefree level
$N > 0$:
$$\frac{\pi}{3} \cdot \frac{[\mathcal{S}\mathcal{L} : \Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}]}
{[\Gamma_0(N)^+ : \Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}]}
= \frac{\pi}{3} \prod_{p \mid N} \frac{p + 1}{2}.$$ -/
theorem moonshineGroup_covolume_eq {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    (Real.pi / 3) * (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
      (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index : ℝ) =
      (Real.pi / 3) * ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / 2) := by
  have hidx := AutomorphicForm.index_ratio_congruence_oneCusp
    (isCofiniteOneCuspGroup_moonshineGroup hN hsq)
    (isBetweenGamma0AndNormalizer_moonshineGroup hN hsq)
    Nat.one_pos (one_dvd 24) hN hsq (by simp)
  rw [mul_div_assoc, hidx, Nat.cast_one, one_mul]

end SquarefreeStructure

section Witnesses

/-- At level $N = 1$, $\Gamma_0(1)^+$ coincides with the modular group $\mathcal{S}\mathcal{L}$. -/
theorem moonshineGroup_one : moonshineGroup 1 = 𝒮ℒ := by
  apply le_antisymm
  · rintro g ⟨e, he, M, hM, rfl⟩
    have he1 : e = 1 := Nat.eq_one_of_dvd_one he.dvd
    have hM1 : TauCeti.IsAtkinLehnerMatrix 1 1 M := he1 ▸ hM
    let γ : SL(2, ℤ) := ⟨M, by simpa using hM1.det_eq⟩
    exact ⟨γ, by rw [← atkinLehnerGL_one_eq_mapGL γ hM1]; exact atkinLehnerGL_congr he1.symm rfl⟩
  · rintro g ⟨γ, rfl⟩; exact gamma0_le_moonshineGroup 1 (Subgroup.mem_map.mpr ⟨γ, by simp, rfl⟩)

/-- Concrete positive witness: at level $N = 5$, the Fricke involution $W_5$ belongs to
$\Gamma_0(5)^+$ and does not belong to $\mathcal{S}\mathcal{L}$. -/
theorem frickeGL_five_mem_moonshineGroup_and_not_mem_SL2Z :
    frickeGL 5 (by norm_num) ∈ moonshineGroup 5 ∧ frickeGL 5 (by norm_num) ∉ 𝒮ℒ := by
  refine ⟨frickeGL_mem_moonshineGroup (by norm_num), fun ⟨γ, hγ⟩ ↦ ?_⟩
  have h10 : (γ 1 0 : ℝ) = Real.sqrt 5 := by
    simpa [mapGL_coe_matrix] using
      congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hγ
  have hsq : (γ 1 0 : ℤ) ^ 2 = 5 := by
    exact_mod_cast (show ((γ 1 0 : ℤ) : ℝ) ^ 2 = 5 by rw [h10, Real.sq_sqrt (by norm_num)])
  have habs : Int.natAbs (γ 1 0) ^ 2 = 5 := by
    exact_mod_cast (show ((Int.natAbs (γ 1 0) ^ 2 : ℕ) : ℤ) = 5 by
      push_cast; rw [sq_abs]; exact hsq)
  have hle : Int.natAbs (γ 1 0) ≤ 2 := by nlinarith
  interval_cases Int.natAbs (γ 1 0) <;> norm_num at habs

/-- Sharpness witness for squarefreeness: at the non-squarefree level $N = 4 = 2^2 \cdot 1$,
$\Gamma_0(4)^+$ is strictly smaller than `AutomorphicForm.normSL 4` because the half-translation
$\begin{pmatrix} 1 & 1/2 \\ 0 & 1 \end{pmatrix}$ normalizes $\Gamma_0(4)$ without belonging to
$\Gamma_0(4)^+$. -/
theorem moonshineGroup_four_ne_normSL : moonshineGroup 4 ≠ AutomorphicForm.normSL 4 := by
  intro heq
  let u : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℝ)
  have hu_norm : u ∈ AutomorphicForm.normSL 4 := by
    simpa using (AutomorphicForm.mem_normSL_iff_explicit (h := 2) (Q := 1)
      (by norm_num) (by norm_num) Nat.one_pos squarefree_one u).mpr
      ⟨1, dvd_rfl, Nat.one_pos, 1, 1, 0, 1, by norm_num,
        by simp [u], by simp [u], by simp [u], by simp [u]⟩
  have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← strictPeriods_moonshineGroup 4, Subgroup.mem_strictPeriods_iff]; exact heq ▸ hu_norm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have h2k : (2 : ℤ) * k = 1 := by
    exact_mod_cast (show ((2 * k : ℤ) : ℝ) = 1 by
      simp only [zsmul_eq_mul, mul_one] at hk; push_cast; linarith)
  omega

end Witnesses

end ModularForm

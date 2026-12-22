module

public import PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection

/-!
# Clifford–Zauner and Icosahedral Reflection Gates in Rank Two

Rank-$2$ eigenbasis criteria over an arbitrary field $K$, explicit Clifford–Zauner reflection
gates ($F, R, Z$ and their conjugates) and $24$-th root of unity $\zeta_{24}$, hidden-reflection
word identities in $G_{12}$, and golden-ratio icosahedral reflection gates ($A, M$ and their
conjugates) inside $\mathrm{GL}_2(\mathbb{C})$.

## Main declarations

- `ComplexReflectionGroup.eq_of_apply_eigenbasis_fin2`, `det2_of_apply_eigenbasis`,
  `fixedSubmodule_eq_span_of_eigenbasis`, `isReflection_of_eigenbasis_fin2`: rank-$2$ eigenbasis
  determinant, fixed-hyperplane, and reflection criteria over any field.
- `ComplexReflectionGroup.cSqrt2`, `cSqrt3`, `fourierMatrix`, `phaseMatrix`, `zeta24`,
  `zeta24Unit`, `zaunerMatrix`, `fourierConjZ`, `fourierConjZSq`, `phaseConjF`, `zaunerConjR`,
  `phaseSqConjZ`, `phaseSqConjZSq`, `shiftConjR`, `zaunerConjS`, `zaunerConjRS`,
  `omegaZaunerMatrix`: Clifford–Zauner gates and conjugate reflections.
- `ComplexReflectionGroup.cSqrt5`, `goldenRatio`, `icosahedralSin`, `icosahedralHalfScale`,
  `icosahedralScale`, `icosahedralScaleUnit`, `icosahedralCore`, `icosahedralMatrix`,
  `phaseSqConjM`, `phaseSqConjMinv`, `zaunerConjM`, `icosahedralConjR2`: golden-ratio scalars and
  order-$5$ icosahedral reflection gates.
-/

@[expose] public section
namespace ComplexReflectionGroup
local notation "GL2C" => (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)
local notation "scal" => scalarLinearEquiv ℂ (Fin 2 → ℂ)
local notation "S₀" => shiftReflection ℂ
local notation "Ω₀" => modReflection ℂ

private lemma cramer_fin2 {R : Type*} [CommRing R] (w u v : Fin 2 → R) :
    (w 0 * u 1 - w 1 * u 0) • v = (v 0 * u 1 - v 1 * u 0) • w + (w 0 * v 1 - w 1 * v 0) • u := by
  refine fin2_ext ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Automorphisms of $K^2$ agreeing on $w, u$ with $w_0 u_1 - w_1 u_0 \neq 0$ coincide. -/
theorem eq_of_apply_eigenbasis_fin2 {K : Type*} [Field K] {g₁ g₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)}
    {w u : Fin 2 → K} (hdet : w 0 * u 1 - w 1 * u 0 ≠ 0) (hw : g₁ w = g₂ w) (hu : g₁ u = g₂ u) :
    g₁ = g₂ := by
  ext v i; have h12 : g₁ ((w 0 * u 1 - w 1 * u 0) • v) = g₂ ((w 0 * u 1 - w 1 * u 0) • v) := by
    rw [cramer_fin2 w u v, map_add, map_smul, map_smul, hw, hu, ← map_smul, ← map_smul, ← map_add]
  rw [map_smul, map_smul] at h12
  exact mul_left_cancel₀ hdet (by simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun h12 i)

/-- Coordinate $2 \times 2$ determinant of $g \in \mathrm{GL}_2(K)$ fixing $w$ and scaling $u$. -/
theorem det2_of_apply_eigenbasis {K : Type*} [Field K] {g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)}
    {w u : Fin 2 → K} {c : K} (hdet : w 0 * u 1 - w 1 * u 0 ≠ 0) (hw : g w = w) (hu : g u = c • u) :
    g ![1, 0] 0 * g ![0, 1] 1 - g ![1, 0] 1 * g ![0, 1] 0 = c := by
  have hstd : ∀ v : Fin 2 → K, g v = v 0 • g ![1, 0] + v 1 • g ![0, 1] := fun v ↦ by
    rw [← map_smul, ← map_smul, ← map_add,
      (fin2_ext (by simp) (by simp) : v 0 • (![1, 0] : Fin 2 → K) + v 1 • ![0, 1] = v)]
  have hpoly : (g ![1, 0] 0 * g ![0, 1] 1 - g ![1, 0] 1 * g ![0, 1] 0) *
      (w 0 * u 1 - w 1 * u 0) = g w 0 * g u 1 - g w 1 * g u 0 := by
    rw [hstd w, hstd u]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hw, hu] at hpoly; simp only [Pi.smul_apply, smul_eq_mul] at hpoly
  exact mul_right_cancel₀ hdet (by linear_combination hpoly)

/-- Fixed hyperplane $(K^2)^g = K \cdot w$ for $g$ fixing $w$ and scaling $u$ by $c \neq 1$. -/
theorem fixedSubmodule_eq_span_of_eigenbasis {K : Type*} [Field K]
    {g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)} {w u : Fin 2 → K} {c : K}
    (hdet : w 0 * u 1 - w 1 * u 0 ≠ 0) (hw : g w = w) (hu : g u = c • u) (hc : c ≠ 1) :
    (g : (Fin 2 → K) →ₗ[K] (Fin 2 → K)).fixedSubmodule = K ∙ w := by
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hdet
  refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem w _).mpr hw)
  rw [LinearMap.mem_fixedSubmodule_iff, LinearEquiv.coe_toLinearMap] at hv
  have hdecomp := cramer_fin2 w u v
  have hgv : g ((w 0 * u 1 - w 1 * u 0) • v) =
      (v 0 * u 1 - v 1 * u 0) • w + ((w 0 * v 1 - w 1 * v 0) * c) • u := by
    rw [hdecomp, map_add, map_smul, map_smul, hw, hu, smul_smul]
  rw [map_smul, hv, hdecomp] at hgv
  have hbu : ((w 0 * v 1 - w 1 * v 0) * (c - 1)) • u = 0 := by
    ext i; have hi := congr_fun hgv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi
  rw [(mul_eq_zero.mp ((smul_eq_zero.mp hbu).resolve_right hu_ne)).resolve_right
    (sub_ne_zero.mpr hc), zero_smul, add_zero] at hdecomp
  exact (show v = ((w 0 * u 1 - w 1 * u 0)⁻¹ * (v 0 * u 1 - v 1 * u 0)) • w by
    rw [← smul_smul, ← hdecomp, smul_smul, inv_mul_cancel₀ hdet, one_smul]) ▸
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

/-- Rank-$2$ reflection criterion for $g \in \mathrm{GL}_2(K)$ fixing $w$ and scaling $u$. -/
theorem isReflection_of_eigenbasis_fin2 {K : Type*} [Field K] {g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)}
    {w u : Fin 2 → K} {c : K} (hdet : w 0 * u 1 - w 1 * u 0 ≠ 0) (hw : g w = w) (hu : g u = c • u)
    (hc : c ≠ 1) : g.IsReflection := by
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hdet
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hdet
  have hg_ne : g ≠ 1 := by
    rintro rfl; have hcu : (c - 1) • u = 0 := by rw [sub_smul, one_smul, ← hu]; exact sub_self u
    exact sub_ne_zero.mpr hc ((smul_eq_zero.mp hcu).resolve_right hu_ne)
  rw [LinearEquiv.isReflection_iff_finrank_fixedSubmodule_add_one,
    fixedSubmodule_eq_span_of_eigenbasis hdet hw hu hc, finrank_span_singleton hw_ne,
    Module.finrank_fin_fun]; exact ⟨hg_ne, rfl⟩

/-- The complex square root $\sqrt{2} \in \mathbb{C}$. -/
noncomputable def cSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem cSqrt2_def : cSqrt2 = ((Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- The complex square root $\sqrt{3} \in \mathbb{C}$. -/
noncomputable def cSqrt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem cSqrt3_def : cSqrt3 = ((Real.sqrt 3 : ℝ) : ℂ) := rfl

@[simp] theorem cSqrt2_sq : cSqrt2 ^ 2 = 2 := by
  rw [cSqrt2_def]; exact_mod_cast Real.sq_sqrt (by positivity)

@[simp] theorem cSqrt3_sq : cSqrt3 ^ 2 = 3 := by
  rw [cSqrt3_def]; exact_mod_cast Real.sq_sqrt (by positivity)

@[simp] theorem cSqrt2_ne_zero : cSqrt2 ≠ 0 := fun h ↦ by simpa [h] using cSqrt2_sq.symm

@[simp] theorem cSqrt3_ne_zero : cSqrt3 ≠ 0 := fun h ↦ by simpa [h] using cSqrt3_sq.symm

@[simp] theorem conj_cSqrt2 : starRingEnd ℂ cSqrt2 = cSqrt2 := Complex.conj_ofReal _

@[simp] theorem conj_cSqrt3 : starRingEnd ℂ cSqrt3 = cSqrt3 := Complex.conj_ofReal _

private lemma cSqrt2_pow_three : cSqrt2 ^ 3 = 2 * cSqrt2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, cSqrt2_sq]

private lemma cSqrt2_inv_pow_three : cSqrt2⁻¹ ^ 3 = (2 : ℂ)⁻¹ * cSqrt2⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, inv_pow, cSqrt2_sq]

private lemma cSqrt2_inv_pow_four : cSqrt2⁻¹ ^ 4 = 4⁻¹ :=
  (by ring : cSqrt2⁻¹ ^ 4 = (cSqrt2 ^ 2)⁻¹ ^ 2).trans (by rw [cSqrt2_sq]; norm_num)

private lemma cSqrt2_inv_pow_six : cSqrt2⁻¹ ^ 6 = 8⁻¹ :=
  (by ring : cSqrt2⁻¹ ^ 6 = (cSqrt2 ^ 2)⁻¹ ^ 3).trans (by rw [cSqrt2_sq]; norm_num)

/-- Cube identity $(\sqrt{3})^3 = 3\sqrt{3}$ in $\mathbb{C}$. -/
theorem cSqrt3_cubed : cSqrt3 ^ 3 = 3 * cSqrt3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, cSqrt3_sq]
local macro "rad3" : tactic => `(tactic| (
  ring_nf
  repeat' first
    | rw [Complex.I_sq] | rw [Complex.I_pow_three] | rw [Complex.I_pow_four]
    | rw [cSqrt2_inv_pow_six] | rw [cSqrt2_inv_pow_four] | rw [cSqrt2_inv_pow_three]
    | rw [inv_pow] | rw [mul_inv_rev] | rw [cSqrt2_sq] | rw [cSqrt2_pow_three]
    | rw [cSqrt3_sq] | rw [cSqrt3_cubed]
  try ring))
/-- The discrete Fourier reflection $F(v_0, v_1) = 2^{-1/2}(v_0 + v_1, v_0 - v_1)$. -/
noncomputable def fourierMatrix : GL2C where
  toFun v i := if i = 0 then cSqrt2⁻¹ * (v 0 + v 1) else cSqrt2⁻¹ * (v 0 - v 1)
  invFun v i := if i = 0 then cSqrt2⁻¹ * (v 0 + v 1) else cSqrt2⁻¹ * (v 0 - v 1)
  map_add' _ _ := by ext i; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> ring
  left_inv _ := fin2_ext (by dsimp; rad3) (by dsimp; rad3)
  right_inv _ := fin2_ext (by dsimp; rad3) (by dsimp; rad3)
local notation "F₀" => fourierMatrix
@[simp, grind =] theorem fourierMatrix_apply_zero (v : Fin 2 → ℂ) :
    F₀ v 0 = cSqrt2⁻¹ * (v 0 + v 1) := rfl

@[simp, grind =] theorem fourierMatrix_apply_one (v : Fin 2 → ℂ) :
    F₀ v 1 = cSqrt2⁻¹ * (v 0 - v 1) := rfl

@[simp] theorem fourierMatrix_mul_self : F₀ * F₀ = 1 := LinearEquiv.ext fourierMatrix.left_inv

@[simp] theorem fourierMatrix_sq : F₀ ^ 2 = 1 := by rw [sq, fourierMatrix_mul_self]

@[simp] theorem fourierMatrix_inv : F₀⁻¹ = F₀ := inv_eq_of_mul_eq_one_right fourierMatrix_mul_self

/-- The discrete Fourier automorphism `fourierMatrix` ($F$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_fourierMatrix : fourierMatrix.IsUnitary := fun _ _ ↦ by
  simp only [inner_fin_apply, Fin.sum_univ_two, fourierMatrix_apply_zero, fourierMatrix_apply_one,
    Complex.star_def, map_mul, map_inv₀, map_add, map_sub, conj_cSqrt2]; rad3

/-- The discrete Fourier automorphism `fourierMatrix` ($F$) is a linear reflection. -/
theorem isReflection_fourierMatrix : fourierMatrix.IsReflection := by
  have h2 : cSqrt2⁻¹ * cSqrt2 = 1 := inv_mul_cancel₀ cSqrt2_ne_zero
  have hd : (1 + cSqrt2) * 1 - 1 * (1 - cSqrt2) ≠ 0 := by
    rw [show (1 + cSqrt2) * 1 - 1 * (1 - cSqrt2) = 2 * cSqrt2 by ring]
    exact mul_ne_zero two_ne_zero cSqrt2_ne_zero
  refine isReflection_of_eigenbasis_fin2 (w := ![1 + cSqrt2, 1]) (u := ![1 - cSqrt2, 1]) (c := -1)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact hd)
    (fin2_ext (by rw [fourierMatrix_apply_zero]
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                  linear_combination (1 + cSqrt2) * h2 - cSqrt2⁻¹ * cSqrt2_sq)
      (by rw [fourierMatrix_apply_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination h2))
    (fin2_ext (by rw [fourierMatrix_apply_zero]; simp only [Matrix.cons_val_zero,
                    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
                  linear_combination (cSqrt2 - 1) * h2 - cSqrt2⁻¹ * cSqrt2_sq)
      (by rw [fourierMatrix_apply_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; linear_combination -h2)) (by norm_num)

/-- The discrete Fourier reflection $F$ has multiplicative order $2$. -/
@[simp] theorem orderOf_fourierMatrix : orderOf F₀ = 2 :=
  orderOf_eq_prime fourierMatrix_sq isReflection_fourierMatrix.ne_one

/-- The quadratic phase reflection $R(v_0, v_1) = (v_0, -i v_1)$ on $\mathbb{C}^2$. -/
noncomputable def phaseMatrix : GL2C where
  toFun v i := if i = 0 then v 0 else -Complex.I * v 1
  invFun v i := if i = 0 then v 0 else Complex.I * v 1
  map_add' _ _ := by ext i; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> ring
  left_inv _ := fin2_ext rfl (by dsimp; rad3)
  right_inv _ := fin2_ext rfl (by dsimp; rad3)
local notation "R₀" => phaseMatrix
@[simp, grind =] theorem phaseMatrix_apply_zero (v : Fin 2 → ℂ) : R₀ v 0 = v 0 := rfl

@[simp, grind =] theorem phaseMatrix_apply_one (v : Fin 2 → ℂ) : R₀ v 1 = -Complex.I * v 1 := rfl

@[simp, grind =] theorem phaseMatrix_symm_apply_zero (v : Fin 2 → ℂ) :
    phaseMatrix.symm v 0 = v 0 := rfl

@[simp, grind =] theorem phaseMatrix_symm_apply_one (v : Fin 2 → ℂ) :
    phaseMatrix.symm v 1 = Complex.I * v 1 := rfl

/-- Zeroth coordinate of $R^{-1}(v)$ equals $v_0$. -/
@[grind =] theorem phaseMatrix_inv_apply_zero (v : Fin 2 → ℂ) : R₀⁻¹ v 0 = v 0 := rfl

/-- First coordinate of $R^{-1}(v)$ equals $i v_1$. -/
@[grind =] theorem phaseMatrix_inv_apply_one (v : Fin 2 → ℂ) :
    R₀⁻¹ v 1 = Complex.I * v 1 := rfl
local macro "oct_coord" : tactic => `(tactic| (
  (repeat' first
    | rw [mul_apply_eq_comp] | rw [scalarLinearEquiv_apply] | rw [Pi.smul_apply] | rw [smul_eq_mul]
    | rw [Units.val_neg] | rw [Units.val_one]
    | rw [fourierMatrix_apply_zero] | rw [fourierMatrix_apply_one]
    | rw [phaseMatrix_apply_zero] | rw [phaseMatrix_apply_one]
    | rw [phaseMatrix_inv_apply_zero] | rw [phaseMatrix_inv_apply_one]
    | rw [modReflection_apply_zero] | rw [modReflection_apply_one]
    | rw [shiftReflection_apply_zero] | rw [shiftReflection_apply_one]) <;> rad3))
/-- Squaring `phaseMatrix` yields the sign-modulation reflection ($R^2 = \Omega$). -/
@[simp] theorem phaseMatrix_sq_eq_modReflection : R₀ ^ 2 = Ω₀ := by
  rw [sq]; exact LinearEquiv.ext fun _ ↦ fin2_ext rfl (by oct_coord)

/-- Conjugating `modReflection` ($\Omega$) by `fourierMatrix` ($F$) yields $S$. -/
theorem fourierMatrix_conj_modReflection :
    fourierMatrix * modReflection ℂ * fourierMatrix⁻¹ = shiftReflection ℂ := by
  rw [fourierMatrix_inv]
  exact LinearEquiv.ext fun _ ↦ fin2_ext (by oct_coord) (by oct_coord)

/-- Conjugating $R^2$ by `fourierMatrix` ($F$) yields the coordinate-shift reflection $S$. -/
theorem fourierMatrix_conj_phaseMatrix_sq :
    fourierMatrix * phaseMatrix ^ 2 * fourierMatrix⁻¹ = shiftReflection ℂ := by
  rw [phaseMatrix_sq_eq_modReflection, fourierMatrix_conj_modReflection]

@[simp] theorem phaseMatrix_pow_four : R₀ ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, phaseMatrix_sq_eq_modReflection, sq,
    modReflection_mul_self]

private lemma phaseMatrix_pow_three : R₀ ^ 3 = R₀⁻¹ :=
  mul_left_cancel (a := R₀) (by rw [← pow_succ', phaseMatrix_pow_four, mul_inv_cancel])

/-- The phase automorphism `phaseMatrix` ($R$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_phaseMatrix : phaseMatrix.IsUnitary := fun _ _ ↦ by
  simp only [inner_fin_apply, Fin.sum_univ_two, phaseMatrix_apply_zero, phaseMatrix_apply_one,
    Complex.star_def, map_mul, map_neg, Complex.conj_I]; rad3

/-- The phase automorphism `phaseMatrix` ($R$) is a linear reflection on $\mathbb{C}^2$. -/
theorem isReflection_phaseMatrix : phaseMatrix.IsReflection :=
  isReflection_of_eigenbasis_fin2 (w := ![1, 0]) (u := ![0, 1]) (c := -Complex.I) (by simp)
    (fin2_ext (by simp) (by simp)) (fin2_ext (by simp) (by simp)) fun h ↦ by
      have h2 := congr_arg (· ^ 2) h; norm_num at h2

/-- The squared phase automorphism $R^2$ is a linear reflection on $\mathbb{C}^2$. -/
theorem isReflection_phaseMatrix_sq : (R₀ ^ 2).IsReflection :=
  phaseMatrix_sq_eq_modReflection ▸ isReflection_modReflection_complex

/-- The phase reflection $R$ has multiplicative order $4$. -/
@[simp] theorem orderOf_phaseMatrix : orderOf R₀ = 4 := by
  refine (orderOf_eq_iff (by omega)).mpr ⟨phaseMatrix_pow_four, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m
  · exact isReflection_phaseMatrix.ne_one (pow_one R₀ ▸ hpow)
  · exact isReflection_phaseMatrix_sq.ne_one hpow
  · rw [phaseMatrix_pow_three, inv_eq_one] at hpow; exact isReflection_phaseMatrix.ne_one hpow

/-- Primitive $24$-th root of unity $\zeta_{24} = ((\sqrt{3}+1)+(\sqrt{3}-1)i)/(2\sqrt{2})$. -/
noncomputable def zeta24 : ℂ := ((cSqrt3 + 1) + (cSqrt3 - 1) * Complex.I) / (2 * cSqrt2)

theorem zeta24_def : zeta24 = ((cSqrt3 + 1) + (cSqrt3 - 1) * Complex.I) / (2 * cSqrt2) := rfl

private lemma zeta24_sq : zeta24 ^ 2 = (cSqrt3 + Complex.I) / 2 := by
  rw [zeta24_def, div_eq_mul_inv, mul_inv]; rad3

/-- Cube identity $\zeta_{24}^3 = (1 + i) / \sqrt{2}$. -/
theorem zeta24_cubed : zeta24 ^ 3 = (1 + Complex.I) * cSqrt2⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, zeta24_sq, zeta24_def, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]; rad3

/-- Sixth-power identity $\zeta_{24}^6 = i$. -/
theorem zeta24_pow_six : zeta24 ^ 6 = Complex.I := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, zeta24_cubed]; rad3

private lemma zeta24_pow_eight : zeta24 ^ 8 = (-1 + cSqrt3 * Complex.I) / 2 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, zeta24_pow_six, zeta24_sq]; rad3

/-- Twelfth-power identity $\zeta_{24}^{12} = -1$. -/
theorem zeta24_pow_twelve : zeta24 ^ 12 = -1 := by
  rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, zeta24_pow_six, Complex.I_sq]

@[simp] theorem zeta24_pow_twentyFour : zeta24 ^ 24 = 1 := by
  rw [show (24 : ℕ) = 12 * 2 from rfl, pow_mul, zeta24_pow_twelve]; ring

@[simp] theorem zeta24_ne_zero : zeta24 ≠ 0 :=
  fun h ↦ one_ne_zero (by rw [← zeta24_pow_twentyFour, h, zero_pow (by omega)])

private lemma cube_root_ne_one : (-1 + cSqrt3 * Complex.I) / 2 ≠ (1 : ℂ) := fun h ↦ by
  have h1 : (cSqrt3 * Complex.I) ^ 2 = (3 : ℂ) ^ 2 :=
    congr_arg (· ^ 2) (by linear_combination 2 * h)
  ring_nf at h1; simp only [cSqrt3_sq, Complex.I_sq] at h1; norm_num at h1

/-- The cube root of unity $\zeta_{24}^8$ is distinct from $1$. -/
theorem zeta24_pow_eight_ne_one : zeta24 ^ 8 ≠ 1 := zeta24_pow_eight ▸ cube_root_ne_one

/-- The scalar $\zeta_{24}$ lies in `unitary ℂ`. -/
theorem zeta24_mem_unitary : zeta24 ∈ unitary ℂ := by
  have hs : star zeta24 = ((cSqrt3 + 1) - (cSqrt3 - 1) * Complex.I) / (2 * cSqrt2) := by
    change starRingEnd ℂ (((cSqrt3 + 1) + (cSqrt3 - 1) * Complex.I) / (2 * cSqrt2)) = _
    rw [map_div₀, map_add, map_add, map_mul, map_sub, map_mul, conj_cSqrt3, conj_cSqrt2,
      Complex.conj_I, map_one, map_ofNat]; ring
  rw [Unitary.mem_iff, hs, zeta24_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  exact ⟨by rad3, by rad3⟩

/-- `zeta24` packaged as a unit in $\mathbb{C}^\times$. -/
noncomputable def zeta24Unit : ℂˣ := Units.mk0 zeta24 zeta24_ne_zero
local notation "ζ24" => zeta24Unit
theorem zeta24Unit_def : ζ24 = Units.mk0 zeta24 zeta24_ne_zero := rfl

@[simp, grind =] theorem val_zeta24Unit : (ζ24 : ℂ) = zeta24 := rfl

/-- Square identity $(\zeta_{24})^2 = (\sqrt{3} + i) / 2$ on coerced `zeta24Unit`. -/
theorem zeta24Unit_pow_two : ((ζ24 ^ 2 : ℂˣ) : ℂ) = (cSqrt3 + Complex.I) / 2 := by
  rw [Units.val_pow_eq_pow_val, val_zeta24Unit, zeta24_sq]

/-- Cube identity $(\zeta_{24})^3 = (1 + i) / \sqrt{2}$ on coerced `zeta24Unit`. -/
theorem zeta24Unit_pow_three : ((ζ24 ^ 3 : ℂˣ) : ℂ) = (1 + Complex.I) * cSqrt2⁻¹ := by
  rw [Units.val_pow_eq_pow_val, val_zeta24Unit, zeta24_cubed]

/-- Sixth-power identity $\zeta_{24}^6 = i$ in $\mathbb{C}^\times$. -/
theorem zeta24Unit_pow_six : zeta24Unit ^ 6 = Units.mk0 Complex.I Complex.I_ne_zero :=
  Units.ext zeta24_pow_six

/-- Eighth-power identity $(\zeta_{24})^8 = (-1 + i\sqrt{3}) / 2$ on coerced `zeta24Unit`. -/
theorem zeta24Unit_pow_eight : ((ζ24 ^ 8 : ℂˣ) : ℂ) = (-1 + cSqrt3 * Complex.I) / 2 := by
  rw [Units.val_pow_eq_pow_val, val_zeta24Unit, zeta24_pow_eight]

@[simp] theorem zeta24Unit_pow_twelve : ζ24 ^ 12 = -1 := Units.ext zeta24_pow_twelve

@[simp] theorem zeta24Unit_pow_twentyFour : ζ24 ^ 24 = 1 := Units.ext zeta24_pow_twentyFour

@[simp] theorem zeta24Unit_pow_eight_ne_one : (ζ24 ^ 8 : ℂˣ) ≠ 1 :=
  fun h ↦ zeta24_pow_eight_ne_one (by simpa using congr_arg Units.val h)

/-- `zeta24Unit` has multiplicative order $24$ in $\mathbb{C}^\times$. -/
@[simp] theorem orderOf_zeta24Unit : orderOf ζ24 = 24 := by
  have hdvd : orderOf ζ24 ∣ 24 := orderOf_dvd_iff_pow_eq_one.mpr zeta24Unit_pow_twentyFour
  have hpos : 0 < orderOf ζ24 := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hndvd8 := mt orderOf_dvd_iff_pow_eq_one.mp zeta24Unit_pow_eight_ne_one
  have hndvd12 := mt orderOf_dvd_iff_pow_eq_one.mp fun h ↦ by
    have hv := congr_arg Units.val (zeta24Unit_pow_twelve.symm.trans h); norm_num at hv
  have hle : orderOf ζ24 ≤ 24 := Nat.le_of_dvd (by omega) hdvd
  set d := orderOf ζ24; interval_cases d <;> omega

/-- `zeta24Unit` is a primitive $24$-th root of unity in $\mathbb{C}^\times$. -/
theorem isPrimitiveRoot_zeta24Unit : IsPrimitiveRoot zeta24Unit 24 :=
  IsPrimitiveRoot.iff_orderOf.mpr orderOf_zeta24Unit

/-- The cube root of unity $\omega = \zeta_{24}^8 \in \mathbb{C}^\times$ has order $3$. -/
@[simp] theorem orderOf_zeta24Unit_pow_eight : orderOf (ζ24 ^ 8 : ℂˣ) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by rw [← pow_mul]; exact zeta24Unit_pow_twentyFour)
    zeta24Unit_pow_eight_ne_one

/-- Every natural power of `zeta24Unit` coerces to an element of `unitary ℂ`. -/
theorem zeta24Unit_pow_mem_unitary (k : ℕ) : ((zeta24Unit ^ k : ℂˣ) : ℂ) ∈ unitary ℂ := by
  simpa using Submonoid.pow_mem (unitary ℂ) zeta24_mem_unitary k

/-- The Zauner reflection $Z = \mathrm{scal}_{\mathbb{C}, \mathbb{C}^2}(\zeta_{24}) \cdot R F$. -/
noncomputable def zaunerMatrix : GL2C := scal ζ24 * (R₀ * F₀)
local notation "Z₀" => zaunerMatrix
theorem zaunerMatrix_def :
    zaunerMatrix = scalarLinearEquiv ℂ (Fin 2 → ℂ) zeta24Unit * (phaseMatrix * fourierMatrix) :=
  rfl

@[simp, grind =] theorem zaunerMatrix_apply_zero (v : Fin 2 → ℂ) :
    Z₀ v 0 = 4⁻¹ * ((1 + cSqrt3 + (cSqrt3 - 1) * Complex.I) * v 0 +
      (1 + cSqrt3 + (cSqrt3 - 1) * Complex.I) * v 1) := by
  rw [zaunerMatrix_def, scalarLinearEquiv_mul_apply, mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul,
    val_zeta24Unit, zeta24_def, div_eq_mul_inv, mul_inv]; oct_coord

@[simp, grind =] theorem zaunerMatrix_apply_one (v : Fin 2 → ℂ) :
    Z₀ v 1 = 4⁻¹ * ((cSqrt3 - 1 - (cSqrt3 + 1) * Complex.I) * v 0 +
      (1 - cSqrt3 + (cSqrt3 + 1) * Complex.I) * v 1) := by
  rw [zaunerMatrix_def, scalarLinearEquiv_mul_apply, mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul,
    val_zeta24Unit, zeta24_def, div_eq_mul_inv, mul_inv]; oct_coord

private lemma val_z24_inv3 : (((ζ24 ^ 3)⁻¹ : ℂˣ) : ℂ) = (1 - Complex.I) * cSqrt2⁻¹ := by
  rw [Units.val_inv_eq_inv_val, zeta24Unit_pow_three]; exact inv_eq_of_mul_eq_one_right (by rad3)

@[simp] theorem zaunerMatrix_cubed : Z₀ ^ 3 = 1 := by
  have hrf : (R₀ * F₀) ^ 3 = scal (ζ24 ^ 3)⁻¹ := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
    refine LinearEquiv.ext fun _ ↦ fin2_ext ?_ ?_ <;>
      { rw [scalarLinearEquiv_apply, Pi.smul_apply, smul_eq_mul, val_z24_inv3]; oct_coord }
  rw [zaunerMatrix_def, (commute_scalarLinearEquiv ζ24 (R₀ * F₀)).mul_pow, ← map_pow, hrf,
    ← map_mul, mul_inv_cancel, map_one]

private lemma zaunerMatrix_sq_eq_inv : Z₀ ^ 2 = Z₀⁻¹ :=
  mul_left_cancel (a := Z₀) (by rw [← pow_succ', zaunerMatrix_cubed, mul_inv_cancel])

/-- The Zauner automorphism `zaunerMatrix` ($Z$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_zaunerMatrix : zaunerMatrix.IsUnitary := by
  rw [zaunerMatrix_def, show ζ24 = Unitary.toUnits ⟨zeta24, zeta24_mem_unitary⟩ from Units.ext rfl]
  exact (isUnitary_scalarLinearEquiv_unitary (V := Fin 2 → ℂ) ⟨zeta24, zeta24_mem_unitary⟩).mul
    (isUnitary_phaseMatrix.mul isUnitary_fourierMatrix)

private lemma zauner_eigen :
    Z₀ ![1 + Complex.I, cSqrt3 - 1] = ![1 + Complex.I, cSqrt3 - 1] ∧
      Z₀ ![1 - cSqrt3, 1 - Complex.I] =
        ((-1 + cSqrt3 * Complex.I) / 2 : ℂ) • ![1 - cSqrt3, 1 - Complex.I] ∧
      (1 + Complex.I) * (1 - Complex.I) - (cSqrt3 - 1) * (1 - cSqrt3) ≠ 0 := by
  have hw : Z₀ ![1 + Complex.I, cSqrt3 - 1] = ![1 + Complex.I, cSqrt3 - 1] :=
    fin2_ext (by simp only [zaunerMatrix_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
                 rad3)
      (by simp only [zaunerMatrix_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]; rad3)
  have hu : Z₀ ![1 - cSqrt3, 1 - Complex.I] =
      ((-1 + cSqrt3 * Complex.I) / 2 : ℂ) • ![1 - cSqrt3, 1 - Complex.I] :=
    fin2_ext (by simp only [zaunerMatrix_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                   Pi.smul_apply, smul_eq_mul]; rad3)
      (by simp only [zaunerMatrix_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; rad3)
  refine ⟨hw, hu, ?_⟩
  rw [show (1 + Complex.I) * (1 - Complex.I) - (cSqrt3 - 1) * (1 - cSqrt3) = 6 - 2 * cSqrt3 by rad3,
    sub_ne_zero]; intro heq
  have h2 := congr_arg (· ^ 2) heq.symm; rw [mul_pow, cSqrt3_sq] at h2; norm_num at h2

/-- The Zauner automorphism `zaunerMatrix` ($Z$) is a linear reflection on $\mathbb{C}^2$. -/
theorem isReflection_zaunerMatrix : zaunerMatrix.IsReflection :=
  isReflection_of_eigenbasis_fin2 (w := ![1 + Complex.I, cSqrt3 - 1])
    (u := ![1 - cSqrt3, 1 - Complex.I]) (c := (-1 + cSqrt3 * Complex.I) / 2)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact zauner_eigen.2.2)
    zauner_eigen.1 zauner_eigen.2.1 cube_root_ne_one

/-- The Zauner reflection $Z$ has multiplicative order $3$. -/
@[simp] theorem orderOf_zaunerMatrix : orderOf Z₀ = 3 :=
  orderOf_eq_prime zaunerMatrix_cubed isReflection_zaunerMatrix.ne_one

/-- Factorization $\mathrm{scal}_{\mathbb{C}, \mathbb{C}^2}(\zeta_{24}) = Z F^{-1} R^{-1}$. -/
theorem scalarLinearEquiv_zeta24Unit_eq : scal ζ24 = Z₀ * F₀⁻¹ * R₀⁻¹ := by
  rw [zaunerMatrix_def]; group

/-- Conjugation in $\mathrm{GL}_2(\mathbb{C})$ absorbs central scalar factors `scal c`. -/
theorem scalarLinearEquiv_mul_conj (c : ℂˣ) (g r : GL2C) :
    (scal c * g) * r * (scal c * g)⁻¹ = g * r * g⁻¹ := by
  calc (scal c * g) * r * (scal c * g)⁻¹ = scal c * (g * r * g⁻¹) * (scal c)⁻¹ := by group
    _ = (scal c * (scal c)⁻¹) * (g * r * g⁻¹) := by
          rw [mul_assoc, (commute_scalarLinearEquiv c (g * r * g⁻¹)).inv_left.symm.eq, ← mul_assoc]
    _ = g * r * g⁻¹ := by rw [mul_inv_cancel, one_mul]

private lemma conj_refl {g h : GL2C} (hh : h.IsReflection) : (g * h * g⁻¹).IsReflection :=
  (LinearEquiv.isReflection_conj_iff g h).mpr hh

private lemma conj_zauner_eq (x : GL2C) : Z₀ * x * Z₀⁻¹ = (R₀ * F₀) * x * (R₀ * F₀)⁻¹ :=
  zaunerMatrix_def ▸ scalarLinearEquiv_mul_conj ζ24 (R₀ * F₀) x

private lemma conj_zauner_sq_eq (x : GL2C) :
    Z₀ ^ 2 * x * (Z₀ ^ 2)⁻¹ = (F₀ * R₀⁻¹) * x * (F₀ * R₀⁻¹)⁻¹ := by
  rw [zaunerMatrix_sq_eq_inv, show Z₀⁻¹ = scal ζ24⁻¹ * (F₀ * R₀⁻¹) by
    rw [zaunerMatrix_def, mul_inv_rev, mul_inv_rev, fourierMatrix_inv, ← map_inv,
      (commute_scalarLinearEquiv ζ24⁻¹ (F₀ * R₀⁻¹)).eq]]
  exact scalarLinearEquiv_mul_conj ζ24⁻¹ (F₀ * R₀⁻¹) x

/-- Inner conjugation by $F$ agrees with inner conjugation by $R^{-1} Z$. -/
theorem conj_fourierMatrix_eq : MulAut.conj F₀ = MulAut.conj (R₀⁻¹ * Z₀) := by
  have hf : F₀ = scal ζ24⁻¹ * (R₀⁻¹ * Z₀) := by
    rw [zaunerMatrix_def, ← mul_assoc R₀⁻¹, ← (commute_scalarLinearEquiv ζ24 R₀⁻¹).eq,
      mul_assoc (scal ζ24), ← mul_assoc (scal ζ24⁻¹), ← map_mul, inv_mul_cancel,
      map_one, one_mul, inv_mul_cancel_left]
  ext x : 1; simpa only [MulAut.conj_apply, hf] using scalarLinearEquiv_mul_conj ζ24⁻¹ (R₀⁻¹ * Z₀) x

/-- Conjugate reflection $F^Z = Z F Z^{-1}$. -/
noncomputable def fourierConjZ : GL2C := Z₀ * F₀ * Z₀⁻¹
local notation "fZ" => fourierConjZ
theorem fourierConjZ_def : fourierConjZ = zaunerMatrix * fourierMatrix * zaunerMatrix⁻¹ := rfl

/-- Conjugate reflection $F^{Z^2} = Z^2 F (Z^2)^{-1}$. -/
noncomputable def fourierConjZSq : GL2C := Z₀ ^ 2 * F₀ * (Z₀ ^ 2)⁻¹
local notation "fZ2" => fourierConjZSq
theorem fourierConjZSq_def :
    fourierConjZSq = zaunerMatrix ^ 2 * fourierMatrix * (zaunerMatrix ^ 2)⁻¹ := rfl

/-- Conjugate reflection $R^F = F R F^{-1}$. -/
noncomputable def phaseConjF : GL2C := F₀ * R₀ * F₀⁻¹
local notation "pF" => phaseConjF
theorem phaseConjF_def : phaseConjF = fourierMatrix * phaseMatrix * fourierMatrix⁻¹ := rfl

/-- Conjugate reflection $Z^R = R Z R^{-1}$. -/
noncomputable def zaunerConjR : GL2C := R₀ * Z₀ * R₀⁻¹
local notation "zR" => zaunerConjR
theorem zaunerConjR_def : zaunerConjR = phaseMatrix * zaunerMatrix * phaseMatrix⁻¹ := rfl

/-- Conjugate reflection $(R^2)^Z = Z R^2 Z^{-1}$. -/
noncomputable def phaseSqConjZ : GL2C := Z₀ * R₀ ^ 2 * Z₀⁻¹
local notation "pZ" => phaseSqConjZ
theorem phaseSqConjZ_def : phaseSqConjZ = zaunerMatrix * phaseMatrix ^ 2 * zaunerMatrix⁻¹ := rfl

/-- Conjugate reflection $(R^2)^{Z^2} = Z^2 R^2 (Z^2)^{-1}$. -/
noncomputable def phaseSqConjZSq : GL2C := Z₀ ^ 2 * R₀ ^ 2 * (Z₀ ^ 2)⁻¹
local notation "pZ2" => phaseSqConjZSq
theorem phaseSqConjZSq_def :
    phaseSqConjZSq = zaunerMatrix ^ 2 * phaseMatrix ^ 2 * (zaunerMatrix ^ 2)⁻¹ := rfl

/-- Conjugate reflection $S^R = R S R^{-1}$. -/
noncomputable def shiftConjR : GL2C := R₀ * S₀ * R₀⁻¹
local notation "sR" => shiftConjR
theorem shiftConjR_def :
    shiftConjR = phaseMatrix * shiftReflection ℂ * phaseMatrix⁻¹ := rfl

/-- Conjugate reflection $Z^S = S Z S^{-1}$. -/
noncomputable def zaunerConjS : GL2C := S₀ * Z₀ * S₀⁻¹

theorem zaunerConjS_def :
    zaunerConjS = shiftReflection ℂ * zaunerMatrix * (shiftReflection ℂ)⁻¹ := rfl

/-- Conjugate reflection $(Z^R)^S = S Z^R S^{-1}$. -/
noncomputable def zaunerConjRS : GL2C := S₀ * zR * S₀⁻¹

theorem zaunerConjRS_def :
    zaunerConjRS = shiftReflection ℂ * zaunerConjR * (shiftReflection ℂ)⁻¹ := rfl

/-- Phase-shifted Zauner operator $\omega Z = \zeta_{24}^8 Z$. -/
noncomputable def omegaZaunerMatrix : GL2C := scal (ζ24 ^ 8) * Z₀
local notation "ωZ" => omegaZaunerMatrix
theorem omegaZaunerMatrix_def :
    omegaZaunerMatrix = scalarLinearEquiv ℂ (Fin 2 → ℂ) (zeta24Unit ^ 8) * zaunerMatrix := rfl
section CoordSimp
variable (v : Fin 2 → ℂ)
@[simp, grind =] theorem omegaZaunerMatrix_apply : ωZ v = (zeta24 ^ 8) • Z₀ v := by
  rw [omegaZaunerMatrix_def, scalarLinearEquiv_mul_apply, Units.val_pow_eq_pow_val, val_zeta24Unit]

@[simp, grind =] theorem shiftConjR_apply_zero : sR v 0 = Complex.I * v 1 := by
  rw [shiftConjR_def]; oct_coord

@[simp, grind =] theorem shiftConjR_apply_one : sR v 1 = -Complex.I * v 0 := by
  rw [shiftConjR_def]; oct_coord

/-- The conjugate reflection $F^Z$ equals $R F R^{-1}$. -/
theorem fourierConjZ_eq_phase_conj_fourier : fZ = R₀ * F₀ * R₀⁻¹ := by
  rw [fourierConjZ_def, conj_zauner_eq,
    show (R₀ * F₀) * F₀ * (R₀ * F₀)⁻¹ = R₀ * (F₀ * F₀) * F₀⁻¹ * R₀⁻¹ by group,
    fourierMatrix_mul_self, mul_one, fourierMatrix_inv]

@[simp, grind =] theorem fourierConjZ_apply_zero : fZ v 0 = cSqrt2⁻¹ * (v 0 + Complex.I * v 1) := by
  rw [fourierConjZ_eq_phase_conj_fourier]; oct_coord

@[simp, grind =] theorem fourierConjZ_apply_one :
    fZ v 1 = -Complex.I * cSqrt2⁻¹ * (v 0 - Complex.I * v 1) := by
  rw [fourierConjZ_eq_phase_conj_fourier]; oct_coord

private lemma fZSq_eq : fZ2 = F₀ * R₀⁻¹ * F₀ * R₀ * F₀⁻¹ := by
  rw [fourierConjZSq_def, conj_zauner_sq_eq]; group

@[simp, grind =] theorem fourierConjZSq_apply_zero :
    fZ2 v 0 = cSqrt2⁻¹ * (1 + Complex.I) * v 1 := by
  rw [fZSq_eq, fourierMatrix_inv]; oct_coord

@[simp, grind =] theorem fourierConjZSq_apply_one :
    fZ2 v 1 = cSqrt2⁻¹ * (1 - Complex.I) * v 0 := by
  rw [fZSq_eq, fourierMatrix_inv]; oct_coord

/-- Conjugating $R^2$ by $Z$ yields $S^R$ ($(R^2)^Z = S^R$). -/
theorem phaseSqConjZ_eq_shiftConjR : pZ = sR := by
  rw [phaseSqConjZ_def, shiftConjR_def, conj_zauner_eq,
    show (R₀ * F₀) * R₀ ^ 2 * (R₀ * F₀)⁻¹ = R₀ * (F₀ * R₀ ^ 2 * F₀⁻¹) * R₀⁻¹ by group,
    fourierMatrix_conj_phaseMatrix_sq]

@[simp, grind =] theorem phaseSqConjZ_apply_zero : pZ v 0 = Complex.I * v 1 := by
  rw [phaseSqConjZ_eq_shiftConjR, shiftConjR_apply_zero]

@[simp, grind =] theorem phaseSqConjZ_apply_one : pZ v 1 = -Complex.I * v 0 := by
  rw [phaseSqConjZ_eq_shiftConjR, shiftConjR_apply_one]

/-- Conjugating $R^2$ by $Z^2$ yields `shiftReflection` ($(R^2)^{Z^2} = S$). -/
theorem phaseSqConjZSq_eq_shiftReflection : pZ2 = S₀ := by
  rw [phaseSqConjZSq_def, conj_zauner_sq_eq,
    show (F₀ * R₀⁻¹) * R₀ ^ 2 * (F₀ * R₀⁻¹)⁻¹ = F₀ * R₀ ^ 2 * F₀⁻¹ by group,
    fourierMatrix_conj_phaseMatrix_sq]

@[simp, grind =] theorem phaseSqConjZSq_apply_zero : pZ2 v 0 = v 1 := by
  rw [phaseSqConjZSq_eq_shiftReflection, shiftReflection_apply_zero]

@[simp, grind =] theorem phaseSqConjZSq_apply_one : pZ2 v 1 = v 0 := by
  rw [phaseSqConjZSq_eq_shiftReflection, shiftReflection_apply_one]
end CoordSimp
@[simp] theorem phaseConjF_sq_eq_shiftReflection : pF ^ 2 = S₀ := by
  rw [phaseConjF_def, conj_pow, fourierMatrix_conj_phaseMatrix_sq]

/-- The conjugate Fourier operator `fourierConjZ` ($F^Z$) is a linear reflection. -/
theorem isReflection_fourierConjZ : fourierConjZ.IsReflection :=
  conj_refl isReflection_fourierMatrix

/-- The conjugate Fourier operator `fourierConjZSq` ($F^{Z^2}$) is a linear reflection. -/
theorem isReflection_fourierConjZSq : fourierConjZSq.IsReflection :=
  conj_refl isReflection_fourierMatrix

/-- The conjugate phase operator `phaseConjF` ($R^F$) is a linear reflection. -/
theorem isReflection_phaseConjF : phaseConjF.IsReflection := conj_refl isReflection_phaseMatrix

/-- The conjugate Zauner operator `zaunerConjR` ($Z^R$) is a linear reflection. -/
theorem isReflection_zaunerConjR : zaunerConjR.IsReflection := conj_refl isReflection_zaunerMatrix

/-- The conjugate shift operator `shiftConjR` ($S^R$) is a linear reflection. -/
theorem isReflection_shiftConjR : shiftConjR.IsReflection :=
  conj_refl isReflection_shiftReflection_complex

/-- The conjugate operator `phaseSqConjZ` ($(R^2)^Z$) is a linear reflection. -/
theorem isReflection_phaseSqConjZ : phaseSqConjZ.IsReflection :=
  phaseSqConjZ_eq_shiftConjR ▸ isReflection_shiftConjR

/-- The conjugate operator `phaseSqConjZSq` ($(R^2)^{Z^2}$) is a linear reflection. -/
theorem isReflection_phaseSqConjZSq : phaseSqConjZSq.IsReflection :=
  phaseSqConjZSq_eq_shiftReflection ▸ isReflection_shiftReflection_complex

/-- The conjugate Zauner operator `zaunerConjS` ($Z^S$) is a linear reflection. -/
theorem isReflection_zaunerConjS : zaunerConjS.IsReflection := conj_refl isReflection_zaunerMatrix

/-- The doubly conjugated Zauner operator `zaunerConjRS` ($(Z^R)^S$) is a linear reflection. -/
theorem isReflection_zaunerConjRS : zaunerConjRS.IsReflection := conj_refl isReflection_zaunerConjR

/-- The product $(\omega Z) Z$ is a linear reflection on $\mathbb{C}^2$. -/
theorem isReflection_omegaZaunerMatrix_mul_zaunerMatrix : (ωZ * Z₀).IsReflection :=
  isReflection_of_eigenbasis_fin2 (w := ![1 - cSqrt3, 1 - Complex.I])
    (u := ![1 + Complex.I, cSqrt3 - 1]) (c := (-1 + cSqrt3 * Complex.I) / 2)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact fun h ↦ zauner_eigen.2.2 (by linear_combination -h))
    (by rw [mul_apply_eq_comp, zauner_eigen.2.1, ← zeta24_pow_eight, map_smul,
          omegaZaunerMatrix_apply, zauner_eigen.2.1, ← zeta24_pow_eight, smul_smul, smul_smul,
          ← pow_add, ← pow_add, zeta24_pow_twentyFour, one_smul])
    (by rw [mul_apply_eq_comp, zauner_eigen.1, omegaZaunerMatrix_apply, zauner_eigen.1,
          zeta24_pow_eight]) cube_root_ne_one

/-- Scalar-free conjugation identity $Z^R = (Z F^{-1}) Z (Z F^{-1})^{-1}$. -/
theorem zaunerConjR_eq_conj : zR = (Z₀ * F₀⁻¹) * Z₀ * (Z₀ * F₀⁻¹)⁻¹ := by
  have hR : R₀ = scal ζ24⁻¹ * (Z₀ * F₀⁻¹) := by
    rw [zaunerMatrix_def]
    exact (by rw [← map_mul, inv_mul_cancel, map_one, one_mul, mul_inv_cancel, mul_one] :
      R₀ = (scal ζ24⁻¹ * scal ζ24) * (R₀ * (F₀ * F₀⁻¹))).trans (by group)
  exact zaunerConjR_def.trans (hR ▸ scalarLinearEquiv_mul_conj ζ24⁻¹ (Z₀ * F₀⁻¹) Z₀)

/-- Product identity $Z^R Z = \mathrm{scal}_{\mathbb{C}, \mathbb{C}^2}(\zeta_{24}^2) \cdot R^2$. -/
theorem zaunerConjR_mul_zaunerMatrix : zR * Z₀ = scal (ζ24 ^ 2) * R₀ ^ 2 := by
  have hZF : Z₀ * F₀⁻¹ = scal ζ24 * R₀ := by rw [zaunerMatrix_def]; group
  have hprod : zR * Z₀ = (Z₀ * F₀⁻¹) * (Z₀ * F₀⁻¹) :=
    (by rw [zaunerConjR_eq_conj]; group : zR * Z₀ = (Z₀ * F₀⁻¹) * (Z₀ * F₀)).trans
      (congr_arg (fun x ↦ (Z₀ * F₀⁻¹) * (Z₀ * x)) fourierMatrix_inv.symm)
  rw [hprod, hZF, ← sq, (commute_scalarLinearEquiv ζ24 R₀).mul_pow, ← map_pow]

/-- Conjugation identity $F^{Z^2} = (F R^2) F^Z (F R^2)^{-1}$. -/
theorem fourierConjZSq_eq_conj : fZ2 = (F₀ * R₀ ^ 2) * fZ * (F₀ * R₀ ^ 2)⁻¹ := by
  rw [fZSq_eq, fourierConjZ_eq_phase_conj_fourier]
  have h3 : R₀ ^ 2 * R₀ = R₀⁻¹ := by rw [← pow_succ, phaseMatrix_pow_three]
  have h3' : R₀⁻¹ * (R₀ ^ 2)⁻¹ = R₀ := inv_injective (by rw [mul_inv_rev, inv_inv, inv_inv, h3])
  exact (by rw [h3, h3'] : _ = F₀ * (R₀ ^ 2 * R₀) * F₀ * (R₀⁻¹ * (R₀ ^ 2)⁻¹) * F₀⁻¹).trans
    (by group)
local macro "oct_word" : tactic => `(tactic| (
  (repeat' first
    | rw [mul_apply_eq_comp] | rw [fourierConjZ_apply_zero] | rw [fourierConjZ_apply_one]
    | rw [fourierConjZSq_apply_zero] | rw [fourierConjZSq_apply_one]
    | rw [fourierMatrix_apply_zero] | rw [fourierMatrix_apply_one]) <;> oct_coord))
/-- Word identity $(F F^{Z^2})^3 = -\mathrm{id}_{\mathbb{C}^2}$ in $\mathrm{GL}_2(\mathbb{C})$. -/
theorem fourier_mul_fourierConjZSq_pow_three :
    (fourierMatrix * fourierConjZSq) ^ 3 = scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1) := by
  rw [pow_succ, sq]; exact LinearEquiv.ext fun _ ↦ fin2_ext (by oct_word) (by oct_word)

/-- Hidden-reflection word identity $F F^{Z^2} F^Z = \zeta_{24}^{-3} R$. -/
theorem fourier_mul_fourierConjZSq_mul_fourierConjZ : F₀ * fZ2 * fZ = scal (ζ24 ^ 3)⁻¹ * R₀ :=
  LinearEquiv.ext fun _ ↦ fin2_ext
    (by rw [scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, val_z24_inv3]; oct_word)
    (by rw [scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, val_z24_inv3]; oct_word)

/-- Word identity $F F^{Z^2} F^Z F = \zeta_{24}^{-4} Z$. -/
theorem fourier_mul_fourierConjZSq_mul_fourierConjZ_mul_fourier :
    F₀ * fZ2 * fZ * F₀ = scal (ζ24 ^ 4)⁻¹ * Z₀ := by
  rw [fourier_mul_fourierConjZSq_mul_fourierConjZ, zaunerMatrix_def, mul_assoc,
    ← mul_assoc (scal (ζ24 ^ 4)⁻¹), ← map_mul, show (ζ24 ^ 4)⁻¹ * ζ24 = (ζ24 ^ 3)⁻¹ by group]

/-- Four-letter word identity $F F^Z F F^{Z^2} = \zeta_{24}^{-6} R^2$. -/
theorem fourier_mul_fourierConjZ_mul_fourier_mul_fourierConjZSq :
    F₀ * fZ * F₀ * fZ2 = scal (ζ24 ^ 6)⁻¹ * R₀ ^ 2 := by
  have h6 : (((ζ24 ^ 6)⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, val_zeta24Unit, zeta24_pow_six,
      Complex.inv_I]
  rw [sq]; exact LinearEquiv.ext fun _ ↦ fin2_ext
    (by rw [scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, h6]; oct_word)
    (by rw [scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, h6]; oct_word)

/-- The complex square root $\sqrt{5} \in \mathbb{C}$. -/
noncomputable def cSqrt5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)

theorem cSqrt5_def : cSqrt5 = ((Real.sqrt 5 : ℝ) : ℂ) := rfl

@[simp] theorem cSqrt5_sq : cSqrt5 ^ 2 = 5 := by
  rw [cSqrt5_def]; exact_mod_cast Real.sq_sqrt (by positivity)

@[simp] theorem conj_cSqrt5 : starRingEnd ℂ cSqrt5 = cSqrt5 := Complex.conj_ofReal _

/-- The golden ratio $\tau = (1 + \sqrt{5}) / 2 \in \mathbb{C}$. -/
noncomputable def goldenRatio : ℂ := (1 + cSqrt5) / 2
local notation "τ" => goldenRatio
theorem goldenRatio_def : τ = (1 + cSqrt5) / 2 := rfl

@[simp] theorem goldenRatio_sq : τ ^ 2 = τ + 1 := by
  rw [goldenRatio_def]; ring_nf; simp only [cSqrt5_sq]; ring

/-- Cube identity $\tau^3 = 2\tau + 1$ for the golden ratio. -/
theorem goldenRatio_pow_three : τ ^ 3 = 2 * τ + 1 := by
  linear_combination (τ + 1) * goldenRatio_sq

/-- Fourth-power identity $\tau^4 = 3\tau + 2$ for the golden ratio. -/
theorem goldenRatio_pow_four : τ ^ 4 = 3 * τ + 2 := by
  linear_combination (τ ^ 2 + τ + 2) * goldenRatio_sq

/-- The golden ratio $\tau$ is distinct from $1$. -/
theorem goldenRatio_ne_one : τ ≠ 1 := fun h ↦ by have hsq := goldenRatio_sq; norm_num [h] at hsq

@[simp] theorem conj_goldenRatio : starRingEnd ℂ τ = τ := by
  rw [goldenRatio_def, map_div₀, map_add, map_one, conj_cSqrt5, map_ofNat]

/-- The icosahedral radical $s_{\mathrm{icos}} = \sqrt{3 - \tau} \in \mathbb{C}$. -/
noncomputable def icosahedralSin : ℂ := ((Real.sqrt (3 - (1 + Real.sqrt 5) / 2) : ℝ) : ℂ)
local notation "sIcos" => icosahedralSin
theorem icosahedralSin_def :
    icosahedralSin = ((Real.sqrt (3 - (1 + Real.sqrt 5) / 2) : ℝ) : ℂ) := rfl

@[simp] theorem icosahedralSin_sq : sIcos ^ 2 = 3 - τ := by
  have h5 : Real.sqrt 5 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [icosahedralSin_def, goldenRatio_def, cSqrt5_def]; exact_mod_cast Real.sq_sqrt (by linarith)

/-- The icosahedral radical $s_{\mathrm{icos}} = \sqrt{3 - \tau}$ is nonzero. -/
theorem icosahedralSin_ne_zero : sIcos ≠ 0 := fun h ↦ by
  have hsq : sIcos ^ 2 = 0 := by rw [h, zero_pow (by decide)]
  rw [icosahedralSin_sq] at hsq; have hτ : τ = 3 := by linear_combination -hsq
  have hτ2 : τ ^ 2 = 9 := by rw [hτ]; norm_num
  rw [goldenRatio_sq, hτ] at hτ2; norm_num at hτ2

@[simp] theorem conj_icosahedralSin : starRingEnd ℂ sIcos = sIcos := Complex.conj_ofReal _
local macro "rad5" : tactic => `(tactic| (
  ring_nf
  repeat' first
    | rw [Complex.I_sq] | rw [Complex.I_pow_three] | rw [Complex.I_pow_four]
    | rw [cSqrt3_sq] | rw [cSqrt3_cubed] | rw [cSqrt5_sq]
    | rw [goldenRatio_sq] | rw [goldenRatio_pow_three] | rw [goldenRatio_pow_four]
    | rw [icosahedralSin_sq]
  try (ring_nf; repeat' rw [goldenRatio_sq])
  try ring))
/-- Primitive fifth root of unity $\omega_{\mathrm{icos}} = (-\tau + i s_{\mathrm{icos}}) / 2$. -/
noncomputable def icosahedralHalfScale : ℂ := (-τ + sIcos * Complex.I) / 2
local notation "ωIcos" => icosahedralHalfScale
theorem icosahedralHalfScale_def :
    icosahedralHalfScale = (-goldenRatio + icosahedralSin * Complex.I) / 2 := rfl

/-- Square formula $\omega_{\mathrm{icos}}^2 = (\tau - 1 - i \tau s_{\mathrm{icos}}) / 2$. -/
theorem icosahedralHalfScale_sq :
    icosahedralHalfScale ^ 2 =
      (goldenRatio - 1 - goldenRatio * icosahedralSin * Complex.I) / 2 := by
  rw [icosahedralHalfScale_def]; rad5

@[simp] theorem icosahedralHalfScale_pow_five : ωIcos ^ 5 = 1 := by
  have h3 : ωIcos ^ 3 = (τ - 1 + τ * sIcos * Complex.I) / 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, icosahedralHalfScale_sq,
      icosahedralHalfScale_def]; rad5
  rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, icosahedralHalfScale_sq, h3]; rad5

/-- The squared fifth root $\omega_{\mathrm{icos}}^2$ is distinct from $1$. -/
theorem icosahedralHalfScale_sq_ne_one : ωIcos ^ 2 ≠ 1 := by
  rw [icosahedralHalfScale_sq]; intro h
  have h2 : (τ - 3) ^ 2 = (τ * sIcos * Complex.I) ^ 2 :=
    congr_arg (· ^ 2) (by linear_combination 2 * h)
  have h3 : (τ - 3) ^ 2 - (τ * sIcos * Complex.I) ^ 2 = 4 * (3 - τ) := by rad5
  have hτ : τ = 3 := by linear_combination -h2 / 4 + h3 / 4
  have hτ2 : τ ^ 2 = 9 := by rw [hτ]; norm_num
  rw [goldenRatio_sq, hτ] at hτ2; norm_num at hτ2

/-- `icosahedralHalfScale` ($\omega_{\mathrm{icos}}$) is a primitive $5$-th root of unity. -/
theorem isPrimitiveRoot_icosahedralHalfScale : IsPrimitiveRoot ωIcos 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr <| orderOf_eq_prime icosahedralHalfScale_pow_five
    fun h ↦ icosahedralHalfScale_sq_ne_one (by rw [h, one_pow])

/-- The icosahedral scalar prefactor $\lambda_{\mathrm{icos}} = \omega_{\mathrm{icos}} / 2$. -/
noncomputable def icosahedralScale : ℂ := ωIcos / 2
local notation "λIcos" => icosahedralScale
theorem icosahedralScale_def : icosahedralScale = icosahedralHalfScale / 2 := rfl

/-- The icosahedral scalar prefactor $\lambda_{\mathrm{icos}}$ is nonzero. -/
theorem icosahedralScale_ne_zero : λIcos ≠ 0 :=
  div_ne_zero (isPrimitiveRoot_icosahedralHalfScale.ne_zero (by decide)) two_ne_zero

/-- `icosahedralScale` packaged as a unit in $\mathbb{C}^\times$. -/
noncomputable def icosahedralScaleUnit : ℂˣ := Units.mk0 λIcos icosahedralScale_ne_zero
local notation "uIcos" => icosahedralScaleUnit
theorem icosahedralScaleUnit_def :
    icosahedralScaleUnit = Units.mk0 icosahedralScale icosahedralScale_ne_zero := rfl

@[simp, grind =] theorem val_icosahedralScaleUnit : (uIcos : ℂ) = λIcos := rfl

/-- The icosahedral core operator
$A = \begin{pmatrix} -\tau + i & 1 - \tau \\ \tau - 1 & -\tau - i \end{pmatrix}$. -/
noncomputable def icosahedralCore : GL2C where
  toFun v i := if i = 0 then (-τ + Complex.I) * v 0 + (1 - τ) * v 1
    else (τ - 1) * v 0 + (-τ - Complex.I) * v 1
  invFun v i := if i = 0 then 4⁻¹ * ((-τ - Complex.I) * v 0 + (τ - 1) * v 1)
    else 4⁻¹ * ((1 - τ) * v 0 + (-τ + Complex.I) * v 1)
  map_add' _ _ := by ext i; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> ring
  left_inv _ := fin2_ext (by dsimp; rad5) (by dsimp; rad5)
  right_inv _ := fin2_ext (by dsimp; rad5) (by dsimp; rad5)
local notation "A₀" => icosahedralCore
/-- The order-$5$ icosahedral reflection
$M = \mathrm{scal}_{\mathbb{C}, \mathbb{C}^2}(\lambda_{\mathrm{icos}}) \cdot A$. -/
noncomputable def icosahedralMatrix : GL2C := scal uIcos * A₀
local notation "M₀" => icosahedralMatrix
theorem icosahedralMatrix_def :
    icosahedralMatrix = scalarLinearEquiv ℂ (Fin 2 → ℂ) icosahedralScaleUnit * icosahedralCore :=
  rfl
section IcosCoord
variable (v : Fin 2 → ℂ)
@[simp, grind =] theorem icosahedralCore_apply_zero :
    A₀ v 0 = (-τ + Complex.I) * v 0 + (1 - τ) * v 1 := rfl

@[simp, grind =] theorem icosahedralCore_apply_one :
    A₀ v 1 = (τ - 1) * v 0 + (-τ - Complex.I) * v 1 := rfl

@[simp, grind =] theorem icosahedralCore_symm_apply_zero :
    icosahedralCore.symm v 0 = 4⁻¹ * ((-τ - Complex.I) * v 0 + (τ - 1) * v 1) := rfl

@[simp, grind =] theorem icosahedralCore_symm_apply_one :
    icosahedralCore.symm v 1 = 4⁻¹ * ((1 - τ) * v 0 + (-τ + Complex.I) * v 1) := rfl

/-- Zeroth coordinate of $A^{-1}(v)$ on $\mathbb{C}^2$. -/
@[grind =] theorem icosahedralCore_inv_apply_zero :
    A₀⁻¹ v 0 = 4⁻¹ * ((-τ - Complex.I) * v 0 + (τ - 1) * v 1) := rfl

/-- First coordinate of $A^{-1}(v)$ on $\mathbb{C}^2$. -/
@[grind =] theorem icosahedralCore_inv_apply_one :
    A₀⁻¹ v 1 = 4⁻¹ * ((1 - τ) * v 0 + (-τ + Complex.I) * v 1) := rfl

@[simp, grind =] theorem icosahedralMatrix_apply_zero :
    M₀ v 0 = λIcos * ((-τ + Complex.I) * v 0 + (1 - τ) * v 1) := by simp [icosahedralMatrix_def]

@[simp, grind =] theorem icosahedralMatrix_apply_one :
    M₀ v 1 = λIcos * ((τ - 1) * v 0 + (-τ - Complex.I) * v 1) := by simp [icosahedralMatrix_def]
end IcosCoord
private lemma icosahedral_eigenvecs :
    let w : Fin 2 → ℂ := ![(1 - sIcos) * Complex.I, τ - 1]
    let u : Fin 2 → ℂ := ![(1 + sIcos) * Complex.I, τ - 1]
    (w 0 * u 1 - w 1 * u 0 ≠ 0) ∧ M₀ w = w ∧ M₀ u = (ωIcos ^ 2) • u := by
  refine ⟨?_, fin2_ext ?_ ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 - sIcos) * Complex.I * (τ - 1) - (τ - 1) * ((1 + sIcos) * Complex.I) =
        (-2 : ℂ) * sIcos * (τ - 1) * Complex.I by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) icosahedralSin_ne_zero)
      (sub_ne_zero.mpr goldenRatio_ne_one)) Complex.I_ne_zero
  · simp only [icosahedralMatrix_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      icosahedralScale_def, icosahedralHalfScale_def]; rad5
  · simp only [icosahedralMatrix_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      icosahedralScale_def, icosahedralHalfScale_def]; rad5
  · rw [icosahedralHalfScale_sq]; refine fin2_ext ?_ ?_ <;>
      { simp only [icosahedralMatrix_apply_zero, icosahedralMatrix_apply_one, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, icosahedralScale_def,
          icosahedralHalfScale_def]; rad5 }

/-- The icosahedral automorphism `icosahedralMatrix` ($M$) is a linear reflection. -/
theorem isReflection_icosahedralMatrix : icosahedralMatrix.IsReflection :=
  isReflection_of_eigenbasis_fin2 icosahedral_eigenvecs.1 icosahedral_eigenvecs.2.1
    icosahedral_eigenvecs.2.2 icosahedralHalfScale_sq_ne_one

@[simp] theorem icosahedralMatrix_pow_five : M₀ ^ 5 = 1 := by
  obtain ⟨hdet, hw, hu⟩ := icosahedral_eigenvecs
  have hpow : ∀ k : ℕ, (M₀ ^ k) ![(1 - sIcos) * Complex.I, τ - 1] =
      ![(1 - sIcos) * Complex.I, τ - 1] ∧ (M₀ ^ k) ![(1 + sIcos) * Complex.I, τ - 1] =
      ((ωIcos ^ 2) ^ k) • ![(1 + sIcos) * Complex.I, τ - 1] := fun k ↦
    Nat.rec ⟨rfl, (one_smul ℂ _).symm⟩ (fun _ ih ↦
      ⟨by rw [pow_succ', mul_apply_eq_comp, ih.1, hw],
       by rw [pow_succ', mul_apply_eq_comp, ih.2, map_smul, hu, smul_smul, ← pow_succ]⟩) k
  refine eq_of_apply_eigenbasis_fin2 hdet (hpow 5).1 ?_
  rw [(hpow 5).2, ← pow_mul, mul_comm 2 5, pow_mul, icosahedralHalfScale_pow_five, one_pow,
    one_smul]; rfl

/-- The icosahedral reflection $M$ has multiplicative order $5$. -/
@[simp] theorem orderOf_icosahedralMatrix : orderOf M₀ = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime icosahedralMatrix_pow_five isReflection_icosahedralMatrix.ne_one

/-- The icosahedral reflection `icosahedralMatrix` ($M$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_icosahedralMatrix : icosahedralMatrix.IsUnitary := fun _ _ ↦ by
  simp only [inner_fin_apply, Fin.sum_univ_two, icosahedralMatrix_apply_zero,
    icosahedralMatrix_apply_one, icosahedralScale_def, icosahedralHalfScale_def, Complex.star_def,
    map_mul, map_div₀, map_add, map_sub, map_neg, map_one, map_ofNat, conj_goldenRatio,
    conj_icosahedralSin, Complex.conj_I]; rad5

/-- Conjugation by $M$ agrees with conjugation by the scalar-free core $A$. -/
theorem icosahedralMatrix_conj_eq (x : GL2C) : M₀ * x * M₀⁻¹ = A₀ * x * A₀⁻¹ :=
  icosahedralMatrix_def ▸ scalarLinearEquiv_mul_conj uIcos A₀ x

/-- Conjugation by $M^{-1}$ agrees with conjugation by $A^{-1}$. -/
theorem icosahedralMatrix_inv_conj_eq (x : GL2C) : M₀⁻¹ * x * M₀ = A₀⁻¹ * x * A₀ := by
  have hinv : M₀⁻¹ = scal uIcos⁻¹ * A₀⁻¹ := by
    rw [icosahedralMatrix_def, mul_inv_rev, ← map_inv, (commute_scalarLinearEquiv uIcos⁻¹ A₀⁻¹).eq]
  simpa only [← hinv, inv_inv] using scalarLinearEquiv_mul_conj uIcos⁻¹ A₀⁻¹ x

/-- Conjugate reflection $(R^2)^M = M R^2 M^{-1}$. -/
noncomputable def phaseSqConjM : GL2C := M₀ * R₀ ^ 2 * M₀⁻¹

theorem phaseSqConjM_def :
    phaseSqConjM = icosahedralMatrix * phaseMatrix ^ 2 * icosahedralMatrix⁻¹ := rfl

/-- Conjugate reflection $(R^2)^{M^{-1}} = M^{-1} R^2 M$. -/
noncomputable def phaseSqConjMinv : GL2C := M₀⁻¹ * R₀ ^ 2 * M₀
local notation "pMinv" => phaseSqConjMinv
theorem phaseSqConjMinv_def :
    phaseSqConjMinv = icosahedralMatrix⁻¹ * phaseMatrix ^ 2 * icosahedralMatrix := rfl

/-- Conjugate reflection $Z^M = M Z M^{-1}$. -/
noncomputable def zaunerConjM : GL2C := M₀ * Z₀ * M₀⁻¹

theorem zaunerConjM_def :
    zaunerConjM = icosahedralMatrix * zaunerMatrix * icosahedralMatrix⁻¹ := rfl

/-- Conjugate reflection $M^{R^2} = R^2 M (R^2)^{-1}$. -/
noncomputable def icosahedralConjR2 : GL2C := R₀ ^ 2 * M₀ * (R₀ ^ 2)⁻¹
local notation "mR2" => icosahedralConjR2
theorem icosahedralConjR2_def :
    icosahedralConjR2 = phaseMatrix ^ 2 * icosahedralMatrix * (phaseMatrix ^ 2)⁻¹ := rfl

/-- The conjugate operator `phaseSqConjM` ($(R^2)^M$) is a linear reflection. -/
theorem isReflection_phaseSqConjM : phaseSqConjM.IsReflection :=
  conj_refl isReflection_phaseMatrix_sq

/-- The conjugate Zauner operator `zaunerConjM` ($Z^M$) is a linear reflection. -/
theorem isReflection_zaunerConjM : zaunerConjM.IsReflection := conj_refl isReflection_zaunerMatrix

/-- The conjugate icosahedral operator `icosahedralConjR2` ($M^{R^2}$) is a linear reflection. -/
theorem isReflection_icosahedralConjR2 : icosahedralConjR2.IsReflection :=
  conj_refl isReflection_icosahedralMatrix
section IcosConjCoord
variable (v : Fin 2 → ℂ)
@[simp, grind =] theorem icosahedralConjR2_apply_zero :
    mR2 v 0 = λIcos * ((-τ + Complex.I) * v 0 - (1 - τ) * v 1) := by
  rw [icosahedralConjR2_def, phaseMatrix_sq_eq_modReflection, modReflection_inv]
  simp only [mul_apply_eq_comp, modReflection_apply_zero, modReflection_apply_one,
    icosahedralMatrix_apply_zero]; ring

@[simp, grind =] theorem icosahedralConjR2_apply_one :
    mR2 v 1 = λIcos * ((1 - τ) * v 0 + (-τ - Complex.I) * v 1) := by
  rw [icosahedralConjR2_def, phaseMatrix_sq_eq_modReflection, modReflection_inv]
  simp only [mul_apply_eq_comp, modReflection_apply_zero, modReflection_apply_one,
    icosahedralMatrix_apply_one]; ring

@[simp, grind =] theorem phaseSqConjMinv_apply_zero :
    pMinv v 0 = 2⁻¹ * (τ * v 0 + (1 + (τ - 1) * Complex.I) * v 1) := by
  rw [phaseSqConjMinv_def, icosahedralMatrix_inv_conj_eq, phaseMatrix_sq_eq_modReflection]
  simp only [mul_apply_eq_comp, icosahedralCore_inv_apply_zero, modReflection_apply_zero,
    modReflection_apply_one, icosahedralCore_apply_zero, icosahedralCore_apply_one]; rad5

@[simp, grind =] theorem phaseSqConjMinv_apply_one :
    pMinv v 1 = 2⁻¹ * ((1 - (τ - 1) * Complex.I) * v 0 - τ * v 1) := by
  rw [phaseSqConjMinv_def, icosahedralMatrix_inv_conj_eq, phaseMatrix_sq_eq_modReflection]
  simp only [mul_apply_eq_comp, icosahedralCore_inv_apply_one, modReflection_apply_zero,
    modReflection_apply_one, icosahedralCore_apply_zero, icosahedralCore_apply_one]; rad5
end IcosConjCoord
end ComplexReflectionGroup
end

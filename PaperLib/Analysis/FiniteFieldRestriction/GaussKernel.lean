module

public import PaperLib.Analysis.FiniteFieldRestriction.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Quadratic Gauss Sums, Paraboloid Kernel, and Six-Dimensional Additive Energy

Quadratic Gauss sums over finite fields of odd characteristic, the explicit evaluation and uniform
decay of the off-origin paraboloid surface kernel $K = (d\sigma)^\vee - \delta_0$, the
Stein--Tomas $L^2$--$L^1$ restriction inequality, the horizontal slice $L^4$ kernel convolution
estimate, the fourth-moment additive energy bound for the paraboloid extension operator, and the
six-dimensional paraboloid additive energy bound.

## Main declarations

* `FiniteFieldRestriction.quadGaussSum`, `FiniteFieldRestriction.quadGaussSum_eq_gaussSum`,
  `FiniteFieldRestriction.quadGaussSum_eq_quadraticChar_mul`,
  `FiniteFieldRestriction.quadGaussSum_mul_neg`, `FiniteFieldRestriction.norm_quadGaussSum_sq`,
  `FiniteFieldRestriction.norm_quadGaussSum_eq_sqrt_card`, `FiniteFieldRestriction.quadGaussSum_sq`,
  `FiniteFieldRestriction.quadGaussSum_pow_four`: quadratic Gauss sums, comparison with Mathlib's
  `gaussSum` for `quadraticChar`, scaling, modulus $|F|^{1/2}$, and square/fourth-power laws.
* `FiniteFieldRestriction.paraboloidKernel`, `FiniteFieldRestriction.paraboloidExt_one_zero`,
  `FiniteFieldRestriction.paraboloidExt_one_eq_add_paraboloidKernel`,
  `FiniteFieldRestriction.paraboloidKernel_of_snd_eq_zero`,
  `FiniteFieldRestriction.paraboloidKernel_of_snd_ne_zero`,
  `FiniteFieldRestriction.norm_paraboloidKernel_le`: the off-origin surface kernel
  $K = (d\sigma)^\vee - \delta_0$, its evaluation by completing the square, and its uniform
  $q^{-m/2}$ decay bound.
* `FiniteFieldRestriction.ofReal_paraboloidLpNorm_two_sq_eq`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_sq_eq_add_conv_paraboloidKernel`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one`: the $TT^*$
  convolution identity and the Stein--Tomas $L^2$--$L^1$ restriction inequality.
* `FiniteFieldRestriction.ffConv_sliceEmbed_eq_zero_of_snd_eq`,
  `FiniteFieldRestriction.ffConv_sliceEmbed_eq_of_snd_ne`,
  `FiniteFieldRestriction.ffLpNorm_four_ffConv_sliceEmbed_le`,
  `FiniteFieldRestriction.ffLpNorm_four_ffConv_paraboloidKernel_le`: exact slice kernel evaluation
  and the horizontal slice $L^4$ convolution inequalities.
* `FiniteFieldRestriction.ffLpNorm_four_paraboloidExt_le_addEnergy`: fourth-moment extension bound
  in terms of `Finset.addEnergy`.
* `FiniteFieldRestriction.addEnergy_paraboloid_six_le`: the six-dimensional paraboloid additive
  energy bound over any finite field of odd characteristic.

## References

* Mark Lewko, *A bilinear approach to the finite field restriction problem, II*,
  arXiv:2606.22882 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace FiniteFieldRestriction

private lemma addChar_map_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (e : AddChar A M) (s : Finset ι) (f : ι → A) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, Finset.prod_insert hat, e.map_add_eq_mul, ih]

private lemma four_ne_zero {F : Type*} [Field F] (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma le_of_pow_four_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith [hb]

private lemma exists_primitive_addChar_complex (F : Type*) [Field F] [Finite F] :
    ∃ e : AddChar F ℂ, e.IsPrimitive := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ : AddChar F ℂ :=
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
    rw [one_mul] at ha
    exact AddChar.ne_one_iff.mpr ⟨a, fun h ↦
      ha (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p _).mp h)⟩
  exact ⟨ψ, AddChar.IsPrimitive.of_ne_one hψ_ne⟩

/-! ### 1. Quadratic Gauss Sums -/

section QuadGaussSumDef

variable {F : Type*} [CommRing F] [Fintype F]

/-- The one-dimensional quadratic Gauss sum $G(a) = \sum_{t \in F} e(a t^2)$ associated to an
additive character $e : F \to \mathbb{C}^\times$ and scalar $a \in F$. -/
def quadGaussSum (e : AddChar F ℂ) (a : F) : ℂ :=
  ∑ t : F, e (a * t ^ 2)

theorem quadGaussSum_def (e : AddChar F ℂ) (a : F) :
    quadGaussSum e a = ∑ t : F, e (a * t ^ 2) := rfl

@[simp] theorem quadGaussSum_zero (e : AddChar F ℂ) :
    quadGaussSum e (0 : F) = (Fintype.card F : ℂ) := by
  simp [quadGaussSum]

/-- Complex conjugation negates the argument of a quadratic Gauss sum:
$\overline{G(a)} = G(-a)$. -/
theorem star_quadGaussSum (e : AddChar F ℂ) (a : F) :
    star (quadGaussSum e a) = quadGaussSum e (-a) := by
  simp only [quadGaussSum, star_sum, star_addChar_eq_neg, neg_mul]

end QuadGaussSumDef

section QuadGaussSumChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Identification of the quadratic Gauss sum $G(a) = \sum_{t \in F} e(a t^2)$ with Mathlib's
`gaussSum` for the quadratic character `quadraticChar F` and the shifted character
`e.mulShift a` over a finite field of odd characteristic. -/
theorem quadGaussSum_eq_gaussSum (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    quadGaussSum e a =
      gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (e.mulShift a) := by
  have hfib : ∑ t : F, e (a * t ^ 2) =
      ∑ y : F, ∑ _t ∈ Finset.univ.filter (fun t : F ↦ t ^ 2 = y), e (a * y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : F ↦ t ^ 2) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t ht ↦ by
      rw [(Finset.mem_filter.mp ht).2]
  have hcard : ∀ y : F,
      ((Finset.univ.filter (fun t : F ↦ t ^ 2 = y)).card : ℂ) = (quadraticChar F y : ℂ) + 1 := by
    intro y
    have hset : {t : F | t ^ 2 = y}.toFinset = Finset.univ.filter (fun t : F ↦ t ^ 2 = y) := by
      ext t; simp
    have hz := quadraticChar_card_sqrts hF y
    rw [hset] at hz
    exact_mod_cast hz
  have hsum_zero : ∑ y : F, e (a * y) = 0 := by
    have hmul : (∑ y : F, e (a * y)) = ∑ y : F, (e.mulShift a) y :=
      Finset.sum_congr rfl fun y _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
    rw [hmul]
    exact AddChar.sum_eq_zero_of_ne_one (he ha)
  rw [quadGaussSum, hfib]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, add_mul, one_mul, Finset.sum_add_distrib,
    hsum_zero, add_zero]
  rw [gaussSum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [MulChar.ringHomComp_apply, eq_intCast, AddChar.mulShift_apply, mul_comm]

/-- Scaling law for quadratic Gauss sums over a finite field of odd characteristic:
$G(a) = \chi(a)\,G(1)$ for every nonzero $a \in F$. -/
theorem quadGaussSum_eq_quadraticChar_mul (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) :
    quadGaussSum e a = (quadraticChar F a : ℂ) * quadGaussSum e 1 := by
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  rw [quadGaussSum_eq_gaussSum hF he ha, quadGaussSum_eq_gaussSum hF he one_ne_zero,
    AddChar.mulShift_one]
  change gaussSum χ (e.mulShift (Units.mk0 a ha : Fˣ)) = _
  rw [gaussSum_mulShift_eq χ e (Units.mk0 a ha), hχ_quad.inv]
  simp [χ]

/-- Square evaluation $G(a)^2 = \chi(-1)\,|F|$ for nonzero $a$ in a finite field of odd
characteristic. -/
theorem quadGaussSum_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    quadGaussSum e a ^ 2 = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  rw [quadGaussSum_eq_gaussSum hF he ha]
  simpa [χ] using gaussSum_sq hχ_ne hχ_quad (AddChar.IsPrimitive.of_ne_one (he ha))

end QuadGaussSumChar

section QuadGaussSumField

variable {F : Type*} [Field F] [Fintype F]

/-- Product identity $G(a)\,G(-a) = |F|$ for nonzero $a$ in a finite field of odd characteristic.
-/
theorem quadGaussSum_mul_neg (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    quadGaussSum e a * quadGaussSum e (-a) = (Fintype.card F : ℂ) := by
  classical
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  have hneg : e.mulShift (-a) = (e.mulShift a)⁻¹ := by
    ext x; simp [AddChar.mulShift_apply, AddChar.inv_apply, mul_neg]
  rw [quadGaussSum_eq_gaussSum hF he ha, quadGaussSum_eq_gaussSum hF he (neg_ne_zero.mpr ha), hneg]
  change gaussSum χ (e.mulShift a) * gaussSum χ (e.mulShift a)⁻¹ = _
  conv_lhs => rhs; rw [← hχ_quad.inv]
  exact gaussSum_mul_gaussSum_eq_card hχ_ne (AddChar.IsPrimitive.of_ne_one (he ha))

/-- Squared modulus $|G(a)|^2 = |F|$ for nonzero $a$ in a finite field of odd characteristic. -/
theorem norm_quadGaussSum_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    ‖quadGaussSum e a‖ ^ 2 = (Fintype.card F : ℝ) := by
  have hC : ((‖quadGaussSum e a‖ ^ 2 : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
    rw [ofReal_norm_sq, star_quadGaussSum]
    exact quadGaussSum_mul_neg hF he ha
  exact_mod_cast hC

/-- Exact modulus $|G(a)| = \sqrt{|F|}$ for nonzero $a$ in a finite field of odd characteristic. -/
theorem norm_quadGaussSum_eq_sqrt_card (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ‖quadGaussSum e a‖ = Real.sqrt (Fintype.card F : ℝ) := by
  rw [← norm_quadGaussSum_sq hF he ha, Real.sqrt_sq (norm_nonneg _)]

/-- Fourth-power identity $G(a)^4 = |F|^2$ for nonzero $a$ in a finite field of odd characteristic.
-/
theorem quadGaussSum_pow_four (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    quadGaussSum e a ^ 4 = (Fintype.card F : ℂ) ^ 2 := by
  classical
  have hsq : ((quadraticChar F (-1) : ℂ)) ^ 2 = 1 := by
    have hz : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
    exact_mod_cast hz
  calc
    quadGaussSum e a ^ 4 = (quadGaussSum e a ^ 2) ^ 2 := by ring
    _ = ((quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ)) ^ 2 := by rw [quadGaussSum_sq hF he ha]
    _ = ((quadraticChar F (-1) : ℂ)) ^ 2 * (Fintype.card F : ℂ) ^ 2 := mul_pow _ _ 2
    _ = (Fintype.card F : ℂ) ^ 2 := by rw [hsq, one_mul]

end QuadGaussSumField

/-! ### 2. Paraboloid Surface Kernel `K = (dσ)^∨ - δ_0` and Stein--Tomas -/

section ParaboloidKernelBasic

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The off-origin paraboloid surface kernel $K = (d\sigma)^\vee - \delta_0$, vanishing at $0$ and
agreeing with `(1 dσ)∨` away from the origin. -/
noncomputable def paraboloidKernel (e : AddChar F ℂ) (x : (Fin m → F) × F) : ℂ :=
  if x = 0 then 0 else paraboloidExt e 1 x

theorem paraboloidKernel_def (e : AddChar F ℂ) (x : (Fin m → F) × F) :
    paraboloidKernel e x = if x = 0 then 0 else paraboloidExt e 1 x := rfl

@[simp] theorem paraboloidKernel_zero (e : AddChar F ℂ) :
    paraboloidKernel e (0 : (Fin m → F) × F) = 0 := by
  simp [paraboloidKernel]

theorem paraboloidKernel_of_ne_zero (e : AddChar F ℂ) {x : (Fin m → F) × F} (hx : x ≠ 0) :
    paraboloidKernel e x = paraboloidExt e 1 x := by
  simp [paraboloidKernel, hx]

/-- The inverse Fourier transform of the normalized paraboloid surface measure equals $1$ at the
origin. -/
theorem paraboloidExt_one_zero (e : AddChar F ℂ) :
    paraboloidExt e (1 : (Fin m → F) × F → ℂ) 0 = 1 := by
  rw [paraboloidExt_def]
  simp only [Pi.one_apply, dotProdExt_zero_left, AddChar.map_zero_eq_one, mul_one,
    Finset.sum_const, card_paraboloid, nsmul_eq_mul, Nat.cast_pow]
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hcard)]

/-- Decomposition $(d\sigma)^\vee = \delta_0 + K$ of the paraboloid surface kernel. -/
theorem paraboloidExt_one_eq_add_paraboloidKernel (e : AddChar F ℂ) (x : (Fin m → F) × F) :
    paraboloidExt e 1 x = (if x = 0 then (1 : ℂ) else 0) + paraboloidKernel e x := by
  by_cases hx : x = 0
  · subst hx; simp [paraboloidExt_one_zero]
  · simp [paraboloidKernel_of_ne_zero e hx, hx]

/-- The off-origin paraboloid kernel vanishes everywhere on the horizontal hyperplane
$\{(u, 0) : u \in F^m\}$ whenever $e$ is primitive. -/
theorem paraboloidKernel_of_snd_eq_zero {e : AddChar F ℂ} (he : e.IsPrimitive) (u : Fin m → F) :
    paraboloidKernel e (u, 0) = 0 := by
  by_cases hu : u = 0
  · subst hu; exact paraboloidKernel_zero e
  · have hne : (u, (0 : F)) ≠ 0 := fun h ↦ hu (congrArg Prod.fst h)
    rw [paraboloidKernel_of_ne_zero e hne, paraboloidExt_eq_sum_univ]
    have hsum :
        ∑ ξ : Fin m → F, (1 : (Fin m → F) × F → ℂ) (paraboloidLift ξ) *
            e (dotProdExt (u, 0) (paraboloidLift ξ)) =
          ∑ ξ : Fin m → F, e (dotProd ξ u) :=
      Finset.sum_congr rfl fun ξ _ ↦ by simp [paraboloidLift_def, dotProd_comm]
    rw [hsum, sum_addChar_dotProd_eq_ite he u, ite_eq_right_iff.mpr fun h ↦ absurd h hu, mul_zero]

end ParaboloidKernelBasic

section ParaboloidKernelField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Explicit evaluation of the paraboloid surface kernel at nonzero height $t \ne 0$ over a finite
field of odd characteristic by completing the square in each coordinate:
$K(u, t) = |F|^{-m}\,G(t)^m\,e(-(u \cdot u)/(4 t))$. -/
theorem paraboloidKernel_of_snd_ne_zero (hF : ringChar F ≠ 2) (e : AddChar F ℂ)
    (u : Fin m → F) {t : F} (ht : t ≠ 0) :
    paraboloidKernel e (u, t) =
      (Fintype.card F : ℂ) ^ (-(m : ℤ)) * quadGaussSum e t ^ m *
        e (-(dotProd u u) / (4 * t)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have hne : (u, t) ≠ 0 := fun h ↦ ht (congrArg Prod.snd h)
  rw [paraboloidKernel_of_ne_zero e hne, paraboloidExt_eq_sum_univ]
  have hsq_coord : ∀ (ξ : Fin m → F) (i : Fin m),
      u i * ξ i + t * (ξ i * ξ i) =
        t * (ξ i + u i / (2 * t)) ^ 2 + (-(u i * u i) / (4 * t)) := by
    intro ξ i
    field_simp [h2, h4, ht]
    ring
  have hphase : ∀ ξ : Fin m → F,
      e (dotProdExt (u, t) (paraboloidLift ξ)) =
        (∏ i : Fin m, e (t * (ξ i + u i / (2 * t)) ^ 2)) * e (-(dotProd u u) / (4 * t)) := by
    intro ξ
    have harg :
        dotProdExt (u, t) (paraboloidLift ξ) =
          (∑ i : Fin m, t * (ξ i + u i / (2 * t)) ^ 2) + -(dotProd u u) / (4 * t) := by
      rw [paraboloidLift_def, dotProdExt_mk, dotProd_def, dotProd_def, dotProd_def,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsq_coord ξ i
    rw [harg, e.map_add_eq_mul, addChar_map_sum_eq_prod]
  have hsum :
      ∑ ξ : Fin m → F, (1 : (Fin m → F) × F → ℂ) (paraboloidLift ξ) *
          e (dotProdExt (u, t) (paraboloidLift ξ)) =
        quadGaussSum e t ^ m * e (-(dotProd u u) / (4 * t)) := by
    simp_rw [Pi.one_apply, one_mul, hphase, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun i s ↦ e (t * (s + u i / (2 * t)) ^ 2))]
    have hshift : ∀ i : Fin m,
        ∑ s : F, e (t * (s + u i / (2 * t)) ^ 2) = quadGaussSum e t := fun i ↦ by
      rw [quadGaussSum_def]
      exact Fintype.sum_equiv (Equiv.addRight (u i / (2 * t))) _ _ fun _ ↦ rfl
    simp [hshift]
  rw [hsum]; ring

/-- Exact modulus $|K(u, t)| = |F|^{-m/2}$ at nonzero height $t \ne 0$ over a finite field of odd
characteristic. -/
theorem norm_paraboloidKernel_of_snd_ne_zero (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (u : Fin m → F) {t : F} (ht : t ≠ 0) :
    ‖paraboloidKernel e (u, t)‖ = (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [paraboloidKernel_of_snd_ne_zero hF e u ht, norm_mul, norm_mul, norm_zpow, norm_pow,
    Complex.norm_natCast, norm_quadGaussSum_eq_sqrt_card hF he ht, norm_addChar_eq_one, mul_one,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
    ← Real.rpow_mul hcard_pos.le, ← Real.rpow_add hcard_pos]
  congr 1; simp only [Int.cast_neg, Int.cast_natCast]; ring

/-- Uniform decay bound $|K(x)| \le |F|^{-m/2}$ for the off-origin paraboloid surface kernel over
a finite field of odd characteristic. -/
theorem norm_paraboloidKernel_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (x : (Fin m → F) × F) :
    ‖paraboloidKernel e x‖ ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) := by
  rcases x with ⟨u, t⟩
  by_cases ht : t = 0
  · subst ht
    rw [paraboloidKernel_of_snd_eq_zero he u, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact (norm_paraboloidKernel_of_snd_ne_zero hF he u ht).le

end ParaboloidKernelField

section SteinTomas

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}

private lemma star_paraboloidExt_one (e : AddChar F ℂ) (x : (Fin m → F) × F) :
    star (paraboloidExt e 1 x) = paraboloidExt e 1 (-x) := by
  rw [paraboloidExt_def, paraboloidExt_def]
  simp only [Pi.one_apply, one_mul, star_mul', star_zpow₀, star_sum, star_addChar_eq_neg,
    dotProdExt_neg_left]
  rw [Complex.star_def, map_natCast, mul_comm]

/-- Complex $TT^*$ identity decomposing $\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)}^2$ into the
diagonal mass $\sum_x |g(x)|^2$ plus the off-origin kernel pairing
$\sum_x g(x)\,\overline{(g * K)(x)}$. -/
theorem ofReal_paraboloidLpNorm_two_sq_eq (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) :
    ((paraboloidLpNorm 2 (ffFourier e g) ^ 2 : ℝ) : ℂ) =
      (∑ x : (Fin m → F) × F, g x * star (g x)) +
        ∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x) := by
  have hscale :
      (((Fintype.card F : ℝ) ^ (-(m : ℝ)) : ℝ) : ℂ) = (Fintype.card F : ℂ) ^ (-(m : ℤ)) := by
    rw [show (-(m : ℝ)) = ((-(m : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast,
      Complex.ofReal_zpow, Complex.ofReal_natCast]
  have hlhs :
      ((paraboloidLpNorm 2 (ffFourier e g) ^ 2 : ℝ) : ℂ) =
        ∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidExt e 1) x) := by
    rw [paraboloidLpNorm_two_sq, Complex.ofReal_mul, hscale, Complex.ofReal_sum]
    simp_rw [ofReal_norm_sq, ffFourier_def, star_sum, star_mul', star_addChar_eq_neg, neg_neg]
    have hinner :
        ∀ ξ ∈ paraboloid F m,
          (∑ x : (Fin m → F) × F, g x * e (-(dotProdExt x ξ))) *
              (∑ y : (Fin m → F) × F, star (g y) * e (dotProdExt y ξ)) =
            ∑ x : (Fin m → F) × F, ∑ y : (Fin m → F) × F,
              g x * star (g y) * e (dotProdExt (y - x) ξ) := fun ξ _ ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dotProdExt_sub_left, sub_eq_add_neg, e.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, ffConv_def, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', star_paraboloidExt_one, neg_sub, paraboloidExt_def, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [Pi.one_apply, one_mul]; ring
  have hconv : ∀ x : (Fin m → F) × F,
      ffConv g (paraboloidExt e 1) x = g x + ffConv g (paraboloidKernel e) x := fun x ↦ by
    rw [ffConv_def, ffConv_def]
    simp_rw [paraboloidExt_one_eq_add_paraboloidKernel, mul_add, Finset.sum_add_distrib]
    congr 1
    have hdelta : ∀ y : (Fin m → F) × F,
        g y * (if x - y = 0 then (1 : ℂ) else 0) = if y = x then g y else 0 := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, sub_ne_zero.mpr (Ne.symm hyx)]
    simp_rw [hdelta]; simp
  rw [hlhs]
  simp_rw [hconv, star_add, mul_add, Finset.sum_add_distrib]

/-- Real $TT^*$ convolution identity:
$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)}^2 = \sum_x |g(x)|^2 +
\mathrm{Re} \sum_x g(x)\,\overline{(g * K)(x)}$. -/
theorem paraboloidLpNorm_two_sq_eq_add_conv_paraboloidKernel (e : AddChar F ℂ)
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ^ 2 =
      (∑ x : (Fin m → F) × F, ‖g x‖ ^ 2) +
        (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re := by
  have hC := congrArg Complex.re (ofReal_paraboloidLpNorm_two_sq_eq e g)
  rw [Complex.ofReal_re, Complex.add_re] at hC
  have hdiag : (∑ x : (Fin m → F) × F, g x * star (g x)).re = ∑ x : (Fin m → F) × F, ‖g x‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← ofReal_norm_sq, Complex.ofReal_re]
  rw [hdiag] at hC
  exact hC

end SteinTomas

section SteinTomasField

/-- Stein--Tomas $L^2$--$L^1$ restriction inequality on the paraboloid $P_{m + 1}$ over a finite
field of odd characteristic:
$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le \|g\|_{L^2(F^m \times F)} +
|F|^{-m/4}\,\|g\|_{L^1(F^m \times F)}$. -/
theorem paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      ffLpNorm 2 g + (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ffLpNorm 1 g := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hconv_bound : ∀ x : (Fin m → F) × F,
      ‖ffConv g (paraboloidKernel e) x‖ ≤
        (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * ffLpNorm 1 g := fun x ↦ by
    rw [ffConv_def, ffLpNorm_one]
    calc
      ‖∑ y : (Fin m → F) × F, g y * paraboloidKernel e (x - y)‖
        ≤ ∑ y : (Fin m → F) × F, ‖g y * paraboloidKernel e (x - y)‖ := norm_sum_le _ _
      _ ≤ ∑ y : (Fin m → F) × F, ‖g y‖ * (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_paraboloidKernel_le hF he _) (norm_nonneg _)
      _ = (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * ∑ y : (Fin m → F) × F, ‖g y‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hoff :
      (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re ≤
        ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ffLpNorm 1 g) ^ 2 := by
    have hpow :
        ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4)) ^ 2 = (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hcard_pos.le]; congr 1; ring
    calc
      (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re
        ≤ ‖∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ x : (Fin m → F) × F, ‖g x * star (ffConv g (paraboloidKernel e) x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x : (Fin m → F) × F,
            ‖g x‖ * ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * ffLpNorm 1 g) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hconv_bound x) (norm_nonneg _)
      _ = ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ffLpNorm 1 g) ^ 2 := by
          rw [← Finset.sum_mul, ← ffLpNorm_one, mul_pow, hpow]; ring
  have h1nn : 0 ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ffLpNorm 1 g :=
    mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (ffLpNorm_nonneg 1 g)
  have hsq :
      paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
        (ffLpNorm 2 g + (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ffLpNorm 1 g) ^ 2 := by
    rw [paraboloidLpNorm_two_sq_eq_add_conv_paraboloidKernel, ← ffLpNorm_two_sq]
    nlinarith [ffLpNorm_nonneg 2 g]
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g), ffLpNorm_nonneg 2 g]

end SteinTomasField

/-! ### 3. Horizontal Slice `L^4` Kernel Convolution Lemma -/

section HorizontalSliceL4

variable {F : Type*} {m : ℕ}

/-- Convolving a slice-embedded function supported at height $z$ with the paraboloid kernel
vanishes identically on the same horizontal hyperplane $x_2 = z$. -/
theorem ffConv_sliceEmbed_eq_zero_of_snd_eq [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (z : F) (g : (Fin m → F) → ℂ)
    {x : (Fin m → F) × F} (hx : x.2 = z) :
    ffConv (sliceEmbed z g) (paraboloidKernel e) x = 0 := by
  rw [ffConv_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [sliceEmbed_apply]
  by_cases hy : y.2 = z
  · have hpair : x - y = ((x - y).1, 0) := Prod.ext rfl (by simp [hx, hy])
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hpair, paraboloidKernel_of_snd_eq_zero he,
      mul_zero]
  · simp [hy]

/-- Exact evaluation of the convolution of a horizontal slice at height $z$ with the paraboloid
kernel at any point $x$ with $x_2 \ne z$, expressing it as a Gauss-sum factor times a unimodular
phase times the paraboloid extension of the lifted slice function evaluated at an invertible
change of variables. -/
theorem ffConv_sliceEmbed_eq_of_snd_ne [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (e : AddChar F ℂ) (z : F) (g : (Fin m → F) → ℂ)
    {x : (Fin m → F) × F} (hx : x.2 ≠ z) :
    ffConv (sliceEmbed z g) (paraboloidKernel e) x =
      quadGaussSum e (x.2 - z) ^ m * e (-(dotProd x.1 x.1) / (4 * (x.2 - z))) *
        paraboloidExt e (paraboloidSliceLift g)
          ((2 * (x.2 - z))⁻¹ • x.1, -(4 * (x.2 - z))⁻¹) := by
  rcases x with ⟨u, s⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have ht : s - z ≠ 0 := sub_ne_zero.mpr hx
  rw [ffConv_def, Fintype.sum_prod_type]
  have hcollapse :
      ∑ v : Fin m → F, ∑ w : F,
          sliceEmbed z g (v, w) * paraboloidKernel e ((u, s) - (v, w)) =
        ∑ v : Fin m → F, g v * paraboloidKernel e (u - v, s - z) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner : ∀ w : F,
        sliceEmbed z g (v, w) * paraboloidKernel e ((u, s) - (v, w)) =
          if w = z then g v * paraboloidKernel e (u - v, s - z) else 0 := fun w ↦ by
      by_cases hw : w = z
      · subst hw; simp [sliceEmbed_apply]
      · simp [sliceEmbed_apply, hw]
    simp_rw [hinner]; simp
  rw [hcollapse, paraboloidExt_eq_sum_univ]
  have hexpand : ∀ v : Fin m → F,
      -(dotProd (u - v) (u - v)) / (4 * (s - z)) =
        -(dotProd u u) / (4 * (s - z)) +
          dotProdExt ((2 * (s - z))⁻¹ • u, -(4 * (s - z))⁻¹) (paraboloidLift v) := fun v ↦ by
    have hdot : dotProd (u - v) (u - v) = dotProd u u - 2 * dotProd u v + dotProd v v := by
      simp only [dotProd_sub_left, dotProd_sub_right]
      rw [dotProd_comm v u]; ring
    rw [hdot, paraboloidLift_def, dotProdExt_mk, dotProd_smul_left]
    field_simp [h2, h4, ht]
    ring
  simp_rw [paraboloidKernel_of_snd_ne_zero hF e _ ht, hexpand, e.map_add_eq_mul,
    paraboloidSliceLift_paraboloidLift]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private def sliceChangeOfVarsEquiv [Field F] (hF : ringChar F ≠ 2) (m : ℕ) :
    ((Fin m → F) × {t : F // t ≠ 0}) ≃ ((Fin m → F) × {s : F // s ≠ 0}) where
  toFun p :=
    ((2 * p.2.val)⁻¹ • p.1,
      ⟨-(4 * p.2.val)⁻¹,
        neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (four_ne_zero hF) p.2.property))⟩)
  invFun q :=
    ((-(2 * q.2.val)⁻¹) • q.1,
      ⟨-(4 * q.2.val)⁻¹,
        neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (four_ne_zero hF) q.2.property))⟩)
  left_inv p := by
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    have ht : p.2.val ≠ 0 := p.2.property
    ext i
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hsc : -(2 * -(4 * p.2.val)⁻¹)⁻¹ * (2 * p.2.val)⁻¹ = 1 := by field_simp [h2, h4, ht]; ring
      rw [← mul_assoc, hsc, one_mul]
    · simp only; field_simp [h2, h4, ht]
  right_inv q := by
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    have hs : q.2.val ≠ 0 := q.2.property
    ext i
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hsc : (2 * -(4 * q.2.val)⁻¹)⁻¹ * -(2 * q.2.val)⁻¹ = 1 := by field_simp [h2, h4, hs]; ring
      rw [← mul_assoc, hsc, one_mul]
    · simp only; field_simp [h2, h4, hs]

/-- Sharp single-slice $L^4$ kernel convolution bound over a finite field of odd characteristic:
$\|(E_z g) * K\|_{L^4} \le |F|^{m/2}\,\|(\widetilde{g}\,d\sigma)^\vee\|_{L^4}$. -/
theorem ffLpNorm_four_ffConv_sliceEmbed_le [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) (z : F)
    (g : (Fin m → F) → ℂ) :
    ffLpNorm 4 (ffConv (sliceEmbed z g) (paraboloidKernel e)) ≤
      (Fintype.card F : ℝ) ^ ((m : ℝ) / 2) *
        ffLpNorm 4 (paraboloidExt e (paraboloidSliceLift g)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_pow_four_le
    (mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (ffLpNorm_nonneg 4 _)) ?_
  rw [ffLpNorm_four_pow_four, mul_pow, ffLpNorm_four_pow_four]
  have hqpow : ((Fintype.card F : ℝ) ^ ((m : ℝ) / 2)) ^ 4 = (Fintype.card F : ℝ) ^ (2 * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le]
    congr 1; push_cast; ring
  rw [hqpow]
  have hnorm_ne : ∀ (u : Fin m → F) (t : {t : F // t ≠ 0}),
      ‖ffConv (sliceEmbed z g) (paraboloidKernel e) (u, t.val + z)‖ ^ 4 =
        (Fintype.card F : ℝ) ^ (2 * m) *
          ‖paraboloidExt e (paraboloidSliceLift g)
            ((sliceChangeOfVarsEquiv hF m (u, t)).1,
             (sliceChangeOfVarsEquiv hF m (u, t)).2.val)‖ ^ 4 := fun u t ↦ by
    rw [ffConv_sliceEmbed_eq_of_snd_ne hF e z g (by simpa using t.property),
      show (u, t.val + z).2 - z = t.val by simp, norm_mul, norm_mul, norm_pow,
      norm_quadGaussSum_eq_sqrt_card hF he t.property, norm_addChar_eq_one, mul_one, mul_pow,
        ← pow_mul,
      show m * 4 = 2 * (2 * m) by ring, pow_mul, Real.sq_sqrt hcard_pos.le]; rfl
  have hshift :
      ∑ x : (Fin m → F) × F, ‖ffConv (sliceEmbed z g) (paraboloidKernel e) x‖ ^ 4 =
        ∑ p : (Fin m → F) × {t : F // t ≠ 0},
          ‖ffConv (sliceEmbed z g) (paraboloidKernel e) (p.1, p.2.val + z)‖ ^ 4 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_equiv (Equiv.addRight (-z)) _
      (fun t ↦ ‖ffConv (sliceEmbed z g) (paraboloidKernel e) (u, t + z)‖ ^ 4) (fun s ↦ by simp),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
      ffConv_sliceEmbed_eq_zero_of_snd_eq he z g (by simp), norm_zero, zero_pow (by norm_num),
      zero_add]
    exact Finset.sum_bij (fun t ht ↦ ⟨t, (Finset.mem_erase.mp ht).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hshift]
  simp_rw [hnorm_ne, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (sliceChangeOfVarsEquiv hF m) _
    (fun q ↦ ‖paraboloidExt e (paraboloidSliceLift g) (q.1, q.2.val)‖ ^ 4) (fun _ ↦ rfl)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcard_pos.le _)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hsub_sum :
      ∑ s : {s : F // s ≠ 0}, ‖paraboloidExt e (paraboloidSliceLift g) (u, s.val)‖ ^ 4 =
        ∑ s ∈ Finset.univ.erase (0 : F), ‖paraboloidExt e (paraboloidSliceLift g) (u, s)‖ ^ 4 :=
    (Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_erase.mp hs).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩,
        rfl⟩) (fun _ _ ↦ rfl)).symm
  rw [hsub_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 4

/-- Horizontal slice $L^4$ kernel convolution bound: for every function
$h : F^m \times F \to \mathbb{C}$,
$\|h * K\|_{L^4} \le |F|^{m/2} \sum_{z \in F} \|(\widetilde{h_z}\,d\sigma)^\vee\|_{L^4}$. -/
theorem ffLpNorm_four_ffConv_paraboloidKernel_le [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (h : (Fin m → F) × F → ℂ) :
    ffLpNorm 4 (ffConv h (paraboloidKernel e)) ≤
      (Fintype.card F : ℝ) ^ ((m : ℝ) / 2) *
        ∑ z : F, ffLpNorm 4 (paraboloidExt e (paraboloidSliceLift (sliceAt z h))) := by
  have hconv :
      ffConv h (paraboloidKernel e) =
        ∑ z : F, ffConv (sliceEmbed z (sliceAt z h)) (paraboloidKernel e) := by
    ext x
    rw [Finset.sum_apply, ← ffConv_sum_left]
    have hdecomp : ∑ z : F, sliceEmbed z (sliceAt z h) = h := by
      ext y; rw [Finset.sum_apply, sum_sliceEmbed_sliceAt]
    rw [hdecomp]
  rw [hconv, Finset.mul_sum]
  exact (ffLpNorm_sum_le (by norm_num) Finset.univ _).trans
    (Finset.sum_le_sum fun z _ ↦ ffLpNorm_four_ffConv_sliceEmbed_le hF he z (sliceAt z h))

end HorizontalSliceL4

/-! ### 4. Fourth-Moment Additive Energy Bound -/

section FourthMomentEnergy

/-- Fourth-moment additive energy bound for the paraboloid Fourier extension operator: if
$E \subseteq P_{m + 1}$ and $|\phi(\xi)| \le \mathbf{1}_E(\xi)$, then
$\|(\phi\,d\sigma)^\vee\|_{L^4(F^m \times F)} \le |F|^{-(3m - 1)/4}\,E[E, E]^{1/4}$. -/
theorem ffLpNorm_four_paraboloidExt_le_addEnergy {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {E : Finset ((Fin m → F) × F)} (hE : E ⊆ paraboloid F m)
    {ϕ : (Fin m → F) × F → ℂ} (hϕ : ∀ ξ, ‖ϕ ξ‖ ≤ if ξ ∈ E then 1 else 0) :
    ffLpNorm 4 (paraboloidExt e ϕ) ≤
      (Fintype.card F : ℝ) ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) *
        (Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_E : ∀ x : (Fin m → F) × F,
      ∑ ξ ∈ paraboloid F m, ϕ ξ * e (dotProdExt x ξ) =
        ∑ ξ ∈ E, ϕ ξ * e (dotProdExt x ξ) := fun x ↦
    (Finset.sum_subset hE fun ξ _ hξ ↦ by
      have h0 : ϕ ξ = 0 := norm_eq_zero.mp
        (le_antisymm (by simpa [hξ] using hϕ ξ) (norm_nonneg _))
      rw [h0, zero_mul]).symm
  let S : (Fin m → F) × F → ℂ := fun x ↦ ∑ ξ ∈ E, ϕ ξ * e (dotProdExt x ξ)
  have h4C :
      ((∑ x : (Fin m → F) × F, ‖S x‖ ^ 4 : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ (m + 1) *
          ∑ q ∈ (E ×ˢ E) ×ˢ (E ×ˢ E),
            if q.1.1 + q.1.2 = q.2.1 + q.2.2 then
              ϕ q.1.1 * ϕ q.1.2 * star (ϕ q.2.1) * star (ϕ q.2.2)
            else 0 := by
    have hnorm4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := fun z ↦ by
      calc
        ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        _ = (z * star z) * (z * star z) := by rw [ofReal_norm_sq]
        _ = z * z * star z * star z := by ring
    have hexp2 : ∀ u v : (Fin m → F) × F → ℂ,
        (∑ a ∈ E, u a) * (∑ b ∈ E, v b) = ∑ p ∈ E ×ˢ E, u p.1 * v p.2 := fun u v ↦ by
      rw [Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    have hexpand : ∀ x : (Fin m → F) × F,
        S x * S x * star (S x) * star (S x) =
          ∑ q ∈ (E ×ˢ E) ×ˢ (E ×ˢ E),
            (ϕ q.1.1 * ϕ q.1.2 * star (ϕ q.2.1) * star (ϕ q.2.2)) *
              e (dotProdExt x ((q.1.1 + q.1.2) - (q.2.1 + q.2.2))) := fun x ↦ by
      rw [mul_assoc (S x * S x)]
      simp only [S, star_sum, star_mul', star_addChar_eq_neg]
      rw [hexp2, hexp2]
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : dotProdExt x ((p.1 + p.2) - (r.1 + r.2)) =
          dotProdExt x p.1 + dotProdExt x p.2 + (-(dotProdExt x r.1) + -(dotProdExt x r.2)) := by
        simp only [dotProdExt_sub_right, dotProdExt_add_right]; ring
      rw [harg, e.map_add_eq_mul, e.map_add_eq_mul, e.map_add_eq_mul]; ring
    rw [Complex.ofReal_sum]
    simp_rw [hnorm4, hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, sum_addChar_dotProdExt_eq_ite he ((q.1.1 + q.1.2) - (q.2.1 + q.2.2))]
    by_cases hq : q.1.1 + q.1.2 = q.2.1 + q.2.2
    · simp [hq, mul_comm]
    · simp [hq, sub_ne_zero.mpr hq]
  have hS_bound :
      ∑ x : (Fin m → F) × F, ‖S x‖ ^ 4 ≤
        (Fintype.card F : ℝ) ^ (m + 1) * (Finset.addEnergy E E : ℝ) := by
    have hnorm_eq : ∑ x : (Fin m → F) × F, ‖S x‖ ^ 4 =
        ‖((∑ x : (Fin m → F) × F, ‖S x‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)]
    rw [hnorm_eq, h4C, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcard_pos.le _)
    calc
      ‖∑ q ∈ (E ×ˢ E) ×ˢ (E ×ˢ E),
          if q.1.1 + q.1.2 = q.2.1 + q.2.2 then
            ϕ q.1.1 * ϕ q.1.2 * star (ϕ q.2.1) * star (ϕ q.2.2)
          else 0‖
        ≤ ∑ q ∈ (E ×ˢ E) ×ˢ (E ×ˢ E),
            ‖if q.1.1 + q.1.2 = q.2.1 + q.2.2 then
              ϕ q.1.1 * ϕ q.1.2 * star (ϕ q.2.1) * star (ϕ q.2.2)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ (E ×ˢ E) ×ˢ (E ×ˢ E),
            if q.1.1 + q.1.2 = q.2.1 + q.2.2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
          have ha : ‖ϕ q.1.1‖ ≤ 1 := by simpa [(Finset.mem_product.mp h1).1] using hϕ q.1.1
          have hb : ‖ϕ q.1.2‖ ≤ 1 := by simpa [(Finset.mem_product.mp h1).2] using hϕ q.1.2
          have hc : ‖ϕ q.2.1‖ ≤ 1 := by simpa [(Finset.mem_product.mp h2).1] using hϕ q.2.1
          have hd : ‖ϕ q.2.2‖ ≤ 1 := by simpa [(Finset.mem_product.mp h2).2] using hϕ q.2.2
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
            have h12 : ‖ϕ q.1.1‖ * ‖ϕ q.1.2‖ ≤ 1 := by
              nlinarith [norm_nonneg (ϕ q.1.1), norm_nonneg (ϕ q.1.2)]
            have h34 : ‖ϕ q.2.1‖ * ‖ϕ q.2.2‖ ≤ 1 := by
              nlinarith [norm_nonneg (ϕ q.2.1), norm_nonneg (ϕ q.2.2)]
            nlinarith [mul_nonneg (norm_nonneg (ϕ q.1.1)) (norm_nonneg (ϕ q.1.2)),
              mul_nonneg (norm_nonneg (ϕ q.2.1)) (norm_nonneg (ϕ q.2.2))]
          · simp
      _ = (Finset.addEnergy E E : ℝ) := by
          rw [Finset.addEnergy_eq_card_filter, Finset.sum_boole]
  refine le_of_pow_four_le
    (mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  rw [ffLpNorm_four_pow_four, mul_pow]
  have hq_exp :
      ((Fintype.card F : ℝ) ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4)) ^ 4 =
        (Fintype.card F : ℝ) ^ (-(4 * (m : ℝ))) * (Fintype.card F : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le,
      ← Real.rpow_add hcard_pos]
    congr 1; push_cast; ring
  have hE_exp : ((Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (Finset.addEnergy E E : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hnorm_ext : ∀ x : (Fin m → F) × F,
      ‖paraboloidExt e ϕ x‖ ^ 4 = (Fintype.card F : ℝ) ^ (-(4 * (m : ℝ))) * ‖S x‖ ^ 4 := fun x ↦ by
    rw [paraboloidExt_def, hsum_E x, norm_mul, norm_zpow, Complex.norm_natCast, mul_pow,
      ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le]
    congr 2; push_cast; ring
  rw [hq_exp, hE_exp]
  simp_rw [hnorm_ext, ← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hS_bound (Real.rpow_nonneg hcard_pos.le _)

end FourthMomentEnergy

/-! ### 5. Six-Dimensional Paraboloid Additive Energy Bound -/

section SixDimAdditiveEnergy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma card_orthog_hyperplane {m : ℕ} (w : Fin (m + 1) → F) :
    (Finset.univ.filter (fun n : Fin (m + 1) → F ↦ dotProd n w = 0)).card =
      if w = 0 then Fintype.card F ^ (m + 1) else Fintype.card F ^ m := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex F
  set qC : ℂ := (Fintype.card F : ℂ)
  have hqC : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs : ∑ n : Fin (m + 1) → F, ∑ t : F, e (t * dotProd n w) =
      qC * ((Finset.univ.filter (fun n : Fin (m + 1) → F ↦ dotProd n w = 0)).card : ℂ) := by
    have h1 : ∀ n : Fin (m + 1) → F,
        ∑ t : F, e (t * dotProd n w) = if dotProd n w = 0 then qC else 0 := fun n ↦ by
      simpa [qC, Nat.cast_ite] using AddChar.sum_mulShift (dotProd n w) he
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, add_zero, nsmul_eq_mul,
      mul_comm]
  have hrhs : ∑ n : Fin (m + 1) → F, ∑ t : F, e (t * dotProd n w) =
      if w = 0 then qC * qC ^ (m + 1) else qC * qC ^ m := by
    rw [Finset.sum_comm]
    have h1 : ∀ t : F, ∑ n : Fin (m + 1) → F, e (t * dotProd n w) =
        if t • w = 0 then qC ^ (m + 1) else 0 := fun t ↦ by
      simp_rw [← dotProd_smul_right]; exact sum_addChar_dotProd_eq_ite he (t • w)
    simp_rw [h1]
    by_cases hw : w = 0
    · subst hw; simp [qC, nsmul_eq_mul]
    · simp_rw [smul_eq_zero, or_iff_left hw, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw, pow_succ']
  have heq : ((Finset.univ.filter (fun n : Fin (m + 1) → F ↦ dotProd n w = 0)).card : ℂ) =
      if w = 0 then qC ^ (m + 1) else qC ^ m := by
    apply mul_left_cancel₀ hqC; rw [← hlhs, hrhs]; split_ifs <;> rfl
  dsimp only [qC] at heq
  split_ifs at heq ⊢ <;> exact_mod_cast heq

private lemma isotropic_cone_five_fourier_eval (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) :
    let C₀ := Finset.univ.filter (fun w : Fin 5 → F ↦ dotProd w w = 0)
    (C₀.card : ℂ) = (Fintype.card F : ℂ) ^ 4 ∧
      ∀ ξ : Fin 5 → F, ξ ≠ 0 → ‖∑ w ∈ C₀, e (-(dotProd w ξ))‖ ≤ (Fintype.card F : ℝ) ^ 2 := by
  intro C₀
  set q : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hqC : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hchi5 : ∀ t : F, t ≠ 0 →
      quadGaussSum e t ^ 5 = (quadraticChar F t : ℂ) * quadGaussSum e 1 ^ 5 := fun t ht ↦ by
    rw [quadGaussSum_eq_quadraticChar_mul hF he ht, mul_pow]
    have hsq : ((quadraticChar F t : ℂ)) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ht
    rw [show ((quadraticChar F t : ℂ)) ^ 5 =
      (((quadraticChar F t : ℂ)) ^ 2) ^ 2 * (quadraticChar F t : ℂ) by ring, hsq]; ring
  have hsum_chi : ∑ t : F, (quadraticChar F t : ℂ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  have hfour_id : ∀ ξ : Fin 5 → F,
      qC * ∑ w ∈ C₀, e (-(dotProd w ξ)) =
        ∑ t : F, ∑ w : Fin 5 → F, e (dotProd (-ξ) w + t * dotProd w w) := fun ξ ↦ by
    rw [Finset.sum_comm]
    have h1 : ∀ w : Fin 5 → F, ∑ t : F, e (dotProd (-ξ) w + t * dotProd w w) =
        if dotProd w w = 0 then qC * e (-(dotProd w ξ)) else 0 := fun w ↦ by
      have harg : ∀ t : F,
          e (dotProd (-ξ) w + t * dotProd w w) = e (-(dotProd w ξ)) * e (t * dotProd w w) :=
        fun t ↦ by rw [e.map_add_eq_mul, dotProd_neg_left, dotProd_comm ξ w]
      simp_rw [harg, ← Finset.mul_sum, AddChar.sum_mulShift (dotProd w w) he, Nat.cast_ite,
        Nat.cast_zero]
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]; rfl
  have hsum_quad : ∀ (u : Fin 5 → F) (t : F), t ≠ 0 →
      ∑ w : Fin 5 → F, e (dotProd u w + t * dotProd w w) =
        quadGaussSum e t ^ 5 * e (-(dotProd u u) / (4 * t)) := fun u t ht ↦ by
    have hK := paraboloidKernel_of_snd_ne_zero hF e u ht
    rw [paraboloidKernel_of_ne_zero e (fun h ↦ ht (congrArg Prod.snd h)),
      paraboloidExt_eq_sum_univ] at hK
    apply mul_left_cancel₀ (zpow_ne_zero (-((5 : ℕ) : ℤ)) hqC)
    rw [← mul_assoc, ← hK]
    exact congrArg _ <| Finset.sum_congr rfl fun w _ ↦ by
      rw [Pi.one_apply, one_mul, paraboloidLift_def, dotProdExt_mk]
  constructor
  · have h0 := hfour_id 0
    simp only [dotProd_zero_right, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, dotProd_zero_left, zero_add] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h0
    have ht0 : ∑ w : Fin 5 → F, e (0 * dotProd w w) = qC ^ 5 := by simp [qC]
    have htne : ∑ t ∈ Finset.univ.erase (0 : F), ∑ w : Fin 5 → F, e (t * dotProd w w) = 0 := by
      have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
          ∑ w : Fin 5 → F, e (t * dotProd w w) =
            (quadraticChar F t : ℂ) * quadGaussSum e 1 ^ 5 := fun t ht ↦ by
        have ht' := (Finset.mem_erase.mp ht).1
        simpa [hchi5 t ht'] using hsum_quad 0 t ht'
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        show ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) = 0 by
          rw [← hsum_chi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp, zero_mul]
    apply mul_left_cancel₀ hqC; rw [h0, ht0, htne, add_zero, pow_succ']
  · intro ξ hξ
    have hxi := hfour_id ξ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at hxi
    have ht0 : ∑ w : Fin 5 → F, e (dotProd (-ξ) w + 0 * dotProd w w) = 0 := by
      simp_rw [zero_mul, add_zero, dotProd_comm (-ξ), sum_addChar_dotProd_eq_ite he (-ξ)]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hξ)
    rw [ht0, zero_add] at hxi
    let c : F := -(dotProd ξ ξ) / 4
    have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
        ∑ w : Fin 5 → F, e (dotProd (-ξ) w + t * dotProd w w) =
          quadGaussSum e 1 ^ 5 * ((quadraticChar F t : ℂ) * e (c * t⁻¹)) := fun t ht ↦ by
      have ht' := (Finset.mem_erase.mp ht).1
      rw [hsum_quad (-ξ) t ht', hchi5 t ht',
        show -(dotProd (-ξ) (-ξ)) / (4 * t) = c * t⁻¹ by
          simp only [c, dotProd_neg_left, dotProd_neg_right, neg_neg, div_eq_mul_inv, mul_inv,
            mul_assoc]]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hxi
    have hinv_sum : ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e (c * t⁻¹) =
        ∑ u : F, (quadraticChar F u : ℂ) * e (c * u) := by
      have hbij : ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e (c * t⁻¹) =
          ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) * e (c * u) := by
        refine Finset.sum_bij (fun t _ ↦ t⁻¹)
          (fun t ht ↦ Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ inv_injective h)
          (fun u hu ↦ ⟨u⁻¹, Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩, inv_inv u⟩)
          fun t ht ↦ ?_
        have ht' := (Finset.mem_erase.mp ht).1
        have hmul : quadraticChar F t * quadraticChar F t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht', map_one]
        have hchi_inv : quadraticChar F t⁻¹ = quadraticChar F t := by
          rcases quadraticChar_dichotomy ht' with h1 | h1
          · rw [h1, one_mul] at hmul; rw [hmul, h1]
          · rw [h1, neg_one_mul] at hmul; linarith
        rw [hchi_inv]
      rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp
    rw [hinv_sum] at hxi
    have hinner : ‖∑ u : F, (quadraticChar F u : ℂ) * e (c * u)‖ ≤ Real.sqrt q := by
      by_cases hc : c = 0
      · rw [hc]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, hsum_chi, norm_zero]
        exact Real.sqrt_nonneg _
      · have heq : ∑ u : F, (quadraticChar F u : ℂ) * e (c * u) = quadGaussSum e c := by
          rw [quadGaussSum_eq_gaussSum hF he hc, gaussSum]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [MulChar.ringHomComp_apply, eq_intCast, AddChar.mulShift_apply, mul_comm]
        rw [heq, norm_quadGaussSum_eq_sqrt_card hF he hc]
    have hmul : q * ‖∑ w ∈ C₀, e (-(dotProd w ξ))‖ ≤ q * q ^ 2 := by
      have hnorm := congrArg norm hxi
      rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
        norm_quadGaussSum_eq_sqrt_card hF he one_ne_zero] at hnorm
      rw [hnorm]
      calc
        Real.sqrt q ^ 5 * ‖∑ u : F, (quadraticChar F u : ℂ) * e (c * u)‖
          ≤ Real.sqrt q ^ 5 * Real.sqrt q :=
            mul_le_mul_of_nonneg_left hinner (pow_nonneg (Real.sqrt_nonneg _) 5)
        _ = (Real.sqrt q ^ 2) ^ 3 := by ring
        _ = q * q ^ 2 := by rw [Real.sq_sqrt hq_pos.le]; ring
    exact le_of_mul_le_mul_left hmul hq_pos

private lemma isotropic_pairs_five_le (hF : ringChar F ≠ 2) (A : Finset (Fin 5 → F)) :
    ((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 + (Fintype.card F : ℝ) ^ 2 * (A.card : ℝ) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex F
  set q : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let C₀ := Finset.univ.filter (fun w : Fin 5 → F ↦ dotProd w w = 0)
  obtain ⟨hC0_card, hC0_hat⟩ := isotropic_cone_five_fourier_eval hF he
  let hatA : (Fin 5 → F) → ℂ := fun ξ ↦ ∑ a ∈ A, e (-(dotProd a ξ))
  let hatC : (Fin 5 → F) → ℂ := fun ξ ↦ ∑ w ∈ C₀, e (-(dotProd w ξ))
  have hplanch : ∑ ξ : Fin 5 → F, ‖hatA ξ‖ ^ 2 = q ^ 5 * (A.card : ℝ) := by
    have hC : ∑ ξ : Fin 5 → F, hatA ξ * star (hatA ξ) = qC ^ 5 * (A.card : ℂ) := by
      have hexp : ∀ ξ : Fin 5 → F,
          hatA ξ * star (hatA ξ) = ∑ a ∈ A, ∑ c ∈ A, e (dotProd ξ (c - a)) := fun ξ ↦ by
        simp only [hatA, star_sum, star_addChar_eq_neg, neg_neg]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [dotProd_sub_right, sub_eq_add_neg, dotProd_comm ξ c, dotProd_comm ξ a, e.map_add_eq_mul,
          mul_comm]
      simp_rw [hexp]; rw [Finset.sum_comm]
      have hswap : ∀ a ∈ A, ∑ ξ : Fin 5 → F, ∑ c ∈ A, e (dotProd ξ (c - a)) = qC ^ 5 :=
        fun a ha ↦ by
          rw [Finset.sum_comm]
          have h1 : ∀ c ∈ A, ∑ ξ : Fin 5 → F, e (dotProd ξ (c - a)) =
              if c = a then qC ^ 5 else 0 := fun c _ ↦ by
            rw [sum_addChar_dotProd_eq_ite he (c - a)]
            by_cases hca : c = a <;> simp [qC, hca, sub_eq_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [← ofReal_norm_sq] at hC; dsimp only [q, qC] at hC ⊢; exact_mod_cast hC
  have hcount : qC ^ 5 *
      (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℂ) =
      ∑ ξ : Fin 5 → F, hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ ξ : Fin 5 → F, hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ w ∈ C₀, ∑ p ∈ A ×ˢ A, e (dotProd ξ ((p.2 - p.1) - w)) := fun ξ ↦ by
      rw [ofReal_norm_sq]
      simp only [hatC, hatA, star_sum, star_addChar_eq_neg, neg_neg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show dotProd ξ ((c - a) - w) = -(dotProd w ξ) + (-(dotProd a ξ) + dotProd c ξ) by
        rw [dotProd_sub_right, dotProd_sub_right, dotProd_comm ξ c, dotProd_comm ξ a,
          dotProd_comm ξ w]; ring, e.map_add_eq_mul, e.map_add_eq_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ C₀, ∑ ξ : Fin 5 → F, ∑ p ∈ A ×ˢ A, e (dotProd ξ ((p.2 - p.1) - w)) =
        ∑ p ∈ A ×ˢ A, if p.2 - p.1 = w then qC ^ 5 else 0 := fun w _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum_addChar_dotProd_eq_ite he ((p.2 - p.1) - w)]
      by_cases hpw : p.2 - p.1 = w <;> simp [qC, hpw, sub_eq_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ p ∈ A ×ˢ A, ∑ w ∈ C₀, (if p.2 - p.1 = w then qC ^ 5 else 0) =
        if dotProd (p.1 - p.2) (p.1 - p.2) = 0 then qC ^ 5 else 0 := fun p _ ↦ by
      rw [Finset.sum_ite_eq]
      have hmem : p.2 - p.1 ∈ C₀ ↔ dotProd (p.1 - p.2) (p.1 - p.2) = 0 := by
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show p.2 - p.1 = -(p.1 - p.2) by abel, dotProd_neg_left, dotProd_neg_right, neg_neg]
      simp [hmem]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hcount
  have hlhs_re : (qC ^ 5 *
      (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℂ)).re =
      q ^ 5 * (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℝ) := by
    dsimp only [q, qC]; norm_cast
  rw [hlhs_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5 → F)), Complex.add_re] at hre
  have h0 : (hatC 0 * ((‖hatA 0‖ ^ 2 : ℝ) : ℂ)).re = q ^ 4 * (A.card : ℝ) ^ 2 := by
    have hC0 : hatC 0 = qC ^ 4 := by simpa [hatC, qC] using hC0_card
    have hA0 : ‖hatA 0‖ = (A.card : ℝ) := by simp [hatA]
    rw [hC0, hA0]; dsimp only [q, qC]; norm_cast
  have hnz : (∑ ξ ∈ Finset.univ.erase (0 : Fin 5 → F), hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ)).re ≤
      q ^ 2 * (q ^ 5 * (A.card : ℝ)) := by
    calc
      _ ≤ ‖∑ ξ ∈ Finset.univ.erase (0 : Fin 5 → F), hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : Fin 5 → F), ‖hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : Fin 5 → F), q ^ 2 * ‖hatA ξ‖ ^ 2 :=
          Finset.sum_le_sum fun ξ hξ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hC0_hat ξ (Finset.mem_erase.mp hξ).1) (sq_nonneg _)
      _ ≤ q ^ 2 * ∑ ξ : Fin 5 → F, ‖hatA ξ‖ ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = q ^ 2 * (q ^ 5 * (A.card : ℝ)) := by rw [hplanch]
  have hmul : q ^ 5 * (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℝ) ≤
      q ^ 5 * (q⁻¹ * (A.card : ℝ) ^ 2 + q ^ 2 * (A.card : ℝ)) := by
    rw [hre, h0]
    have hq5 : q ^ 5 * q⁻¹ = q ^ 4 := by field_simp [hq_pos.ne']
    linarith [show q ^ 5 * (q⁻¹ * (A.card : ℝ) ^ 2 + q ^ 2 * (A.card : ℝ)) =
      q ^ 4 * (A.card : ℝ) ^ 2 + q ^ 2 * (q ^ 5 * (A.card : ℝ)) by
      rw [mul_add, ← mul_assoc, hq5]; ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hq_pos 5)

private lemma hyperplane_variance_five_le (A : Finset (Fin 5 → F)) :
    ∑ n ∈ Finset.univ.erase (0 : Fin 5 → F), ∑ β : F,
        (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) -
          (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ)) ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ 4 * (A.card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hvar_n : ∀ n : Fin 5 → F,
      ∑ β : F, (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 =
        (∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2) -
          q⁻¹ * (A.card : ℝ) ^ 2 := fun n ↦ by
    have hsum_I : ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) = (A.card : ℝ) := by
      have hnat : ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card = A.card := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset F)
          (fun w ↦ dotProd n w)
      exact_mod_cast hnat
    have hexp : ∀ β : F,
        (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 =
          ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 -
            2 * (q⁻¹ * (A.card : ℝ)) * ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) +
            (q⁻¹ * (A.card : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_I,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hq_pos.ne']; ring
  simp_rw [hvar_n, Finset.sum_sub_distrib]
  have hnat_n : ∀ n : Fin 5 → F, ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 =
      ((A ×ˢ A).filter (fun p ↦ dotProd n (p.1 - p.2) = 0)).card := fun n ↦ by
    simp_rw [sq, ← Finset.card_product, ← Finset.filter_product]
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        dotProd_sub_right, sub_eq_zero]
      exact ⟨fun ⟨_, hp, h1, h2⟩ ↦ ⟨hp, h1.trans h2.symm⟩, fun ⟨hp, h12⟩ ↦ ⟨_, hp, h12, rfl⟩⟩
    · intro β₁ _ β₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
  have hnat_total : ∑ n ∈ Finset.univ.erase (0 : Fin 5 → F),
        ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 =
      ∑ p ∈ A ×ˢ A, if p.1 = p.2 then Fintype.card F ^ 5 - 1 else Fintype.card F ^ 4 - 1 := by
    simp_rw [hnat_n, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.card_filter,
      show (Finset.univ.erase (0 : Fin 5 → F)).filter (fun n ↦ dotProd n (p.1 - p.2) = 0) =
        (Finset.univ.filter (fun n : Fin 5 → F ↦ dotProd n (p.1 - p.2) = 0)).erase 0 by
        ext n; simp [and_comm],
      Finset.card_erase_of_mem (by simp), card_orthog_hyperplane (m := 4) (p.1 - p.2)]
    by_cases hp : p.1 = p.2 <;> simp [hp, sub_eq_zero]
  have hsum_sq : ∑ n ∈ Finset.univ.erase (0 : Fin 5 → F),
        ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 =
      (q ^ 4 - 1) * (A.card : ℝ) ^ 2 + (q ^ 5 - q ^ 4) * (A.card : ℝ) := by
    have hcast : ∑ n ∈ Finset.univ.erase (0 : Fin 5 → F),
          ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 =
        ∑ p ∈ A ×ˢ A, if p.1 = p.2 then q ^ 5 - 1 else q ^ 4 - 1 := by
      have hc : ((∑ n ∈ Finset.univ.erase (0 : Fin 5 → F),
            ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 : ℕ) : ℝ) =
          ((∑ p ∈ A ×ˢ A,
            if p.1 = p.2 then Fintype.card F ^ 5 - 1 else Fintype.card F ^ 4 - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat_total
      push_cast at hc; rw [hc]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> (rw [Nat.cast_sub (one_le_pow₀ Fintype.card_pos)]; push_cast; rfl)
    rw [hcast]
    have hsplit : ∀ p : (Fin 5 → F) × (Fin 5 → F),
        (if p.1 = p.2 then q ^ 5 - 1 else q ^ 4 - 1) =
          (q ^ 4 - 1) + if p.1 = p.2 then q ^ 5 - q ^ 4 else 0 := fun p ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    have hdiag : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then q ^ 5 - q ^ 4 else 0) =
        (q ^ 5 - q ^ 4) * (A.card : ℝ) := by
      rw [Finset.sum_product]
      have hrow : ∀ a ∈ A, ∑ b ∈ A, (if a = b then q ^ 5 - q ^ 4 else 0) = q ^ 5 - q ^ 4 :=
        fun a ha ↦ by simp [ha]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hdiag]; push_cast; ring
  rw [hsum_sq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (one_le_pow₀ Fintype.card_pos)]
  push_cast
  have hnonneg : 0 ≤ (1 - q⁻¹) * (A.card : ℝ) ^ 2 :=
    mul_nonneg (by linarith [inv_le_one_of_one_le₀ hq_ge]) (sq_nonneg _)
  have halg : (q ^ 4 - 1) * (A.card : ℝ) ^ 2 + (q ^ 5 - q ^ 4) * (A.card : ℝ) -
      (q ^ 5 - 1) * (q⁻¹ * (A.card : ℝ) ^ 2) =
      (q - 1) * q ^ 4 * (A.card : ℝ) - (1 - q⁻¹) * (A.card : ℝ) ^ 2 := by
    field_simp [hq_pos.ne']; ring
  linarith

private lemma nonisotropic_triples_five_le (A : Finset (Fin 5 → F)) :
    (((A ×ˢ A ×ˢ A).filter (fun t ↦
        dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧
          dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)).card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 + (Fintype.card F : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F)))
  let T₃ := (A ×ˢ A ×ˢ A).filter (fun t ↦
    dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧ dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)
  let S := Finset.univ.filter (fun p : (Fin 5 → F) × F ↦ dotProd p.1 p.1 ≠ 0)
  let M : ((Fin 5 → F) × F) → Finset ((Fin 5 → F) × (Fin 5 → F)) := fun p ↦
    (A ×ˢ A).filter (fun q ↦ (∃ r : F, r ≠ 0 ∧ q.1 - q.2 = r • p.1) ∧ dotProd p.1 q.2 = p.2)
  let I : ((Fin 5 → F) × F) → Finset (Fin 5 → F) := fun p ↦ A.filter (fun b ↦ dotProd p.1 b = p.2)
  have hT3_mul : (Fintype.card F - 1) * T₃.card ≤ ∑ p ∈ S, (M p).card * (I p).card := by
    rw [show Fintype.card F - 1 = (Finset.univ.erase (0 : F)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ],
      ← Finset.card_product, show ∑ p ∈ S, (M p).card * (I p).card =
        (S.sigma (fun p ↦ M p ×ˢ I p)).card by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_product _ _).symm]
    let f : (F × ((Fin 5 → F) × (Fin 5 → F) × (Fin 5 → F))) →
        Σ _ : (Fin 5 → F) × F, ((Fin 5 → F) × (Fin 5 → F)) × (Fin 5 → F) :=
      fun x ↦ ⟨(x.1 • (x.2.1 - x.2.2.2), dotProd (x.1 • (x.2.1 - x.2.2.2)) x.2.2.2),
        ((x.2.1, x.2.2.2), x.2.2.1)⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true, T₃, Finset.mem_filter] at hx
      rcases hx with ⟨hμ, ⟨ha, hb, hc⟩, horth, hnoniso⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, S, M, I, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_product, f]
      refine ⟨?_, ⟨⟨⟨ha, hc⟩, ⟨x.1⁻¹, inv_ne_zero hμ, ?_⟩, trivial⟩, ⟨hb, ?_⟩⟩⟩
      · rw [dotProd_smul_left, dotProd_smul_right, ← mul_assoc]
        exact mul_ne_zero (mul_ne_zero hμ hμ) hnoniso
      · rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      · rw [dotProd_smul_left, dotProd_smul_left]
        exact congrArg (x.1 * ·) (sub_eq_zero.mp (by rw [← dotProd_sub_right]; exact horth))
    · intro x₁ hx₁ x₂ hx₂ hf
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true, T₃, Finset.mem_filter] at hx₁ hx₂
      have hsnd := eq_of_heq (Sigma.ext_iff.mp hf).2
      have hfst := (Sigma.ext_iff.mp hf).1
      dsimp only [f] at hfst hsnd
      have habc : x₁.2 = x₂.2 := Prod.ext (congrArg (fun z ↦ z.1.1) hsnd)
        (Prod.ext (congrArg (fun z ↦ z.2) hsnd) (congrArg (fun z ↦ z.1.2) hsnd))
      have hn : x₁.1 • (x₁.2.1 - x₁.2.2.2) = x₂.1 • (x₁.2.1 - x₁.2.2.2) := by
        simpa [habc] using congrArg Prod.fst hfst
      have hdiff_ne : x₁.2.1 - x₁.2.2.2 ≠ 0 := fun h0 ↦ hx₁.2.2.2 (by rw [h0, dotProd_zero_left])
      have hμ : x₁.1 = x₂.1 := sub_eq_zero.mp <|
        (smul_eq_zero.mp (by rw [sub_smul, hn, sub_self])).resolve_right hdiff_ne
      exact Prod.ext hμ habc
  have hM_le : ∀ p ∈ S, (M p).card ≤ A.card := fun p hp ↦ by
    have hnn : dotProd p.1 p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1) fun q₁ hq₁ q₂ hq₂ hfst ↦ ?_
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    rcases hq₁ with ⟨_, ⟨r₁, _, hr₁⟩, hβ₁⟩; rcases hq₂ with ⟨_, ⟨r₂, _, hr₂⟩, hβ₂⟩
    have hr : r₁ = r₂ := mul_right_cancel₀ hnn <| by
      rw [← dotProd_smul_right, ← dotProd_smul_right, ← hr₁, ← hr₂, dotProd_sub_right,
        dotProd_sub_right, hfst, hβ₁, hβ₂]
    exact Prod.ext hfst (sub_right_inj.mp (show q₁.1 - q₁.2 = q₁.1 - q₂.2 by
      rw [hr₁, hr, ← hr₂, hfst]))
  have hM_sum : ∑ p ∈ S, (M p).card ≤ (Fintype.card F - 1) * A.card ^ 2 := by
    rw [← Finset.card_sigma, show (Fintype.card F - 1) * A.card ^ 2 =
        ((A ×ˢ A) ×ˢ (Finset.univ.erase (0 : F))).card by
      rw [Finset.card_product, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, sq, mul_comm]]
    let g : (((Fin 5 → F) × (Fin 5 → F)) × F) →
        Σ _ : (Fin 5 → F) × F, (Fin 5 → F) × (Fin 5 → F) :=
      fun x ↦ ⟨(x.2⁻¹ • (x.1.1 - x.1.2), dotProd (x.2⁻¹ • (x.1.1 - x.1.2)) x.1.2), x.1⟩
    refine le_trans ?_ (Finset.card_image_le (f := g))
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_sigma, S, M, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨_, hqA, ⟨r, hr, hdiff⟩, hβ⟩
    refine Finset.mem_image.mpr ⟨(z.2, r), Finset.mem_product.mpr ⟨hqA,
      Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩⟩, ?_⟩
    have hn : r⁻¹ • (z.2.1 - z.2.2) = z.1.1 := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hr, one_smul]
    exact Sigma.ext (Prod.ext hn (by dsimp [g]; rw [hn, hβ])) HEq.rfl
  have hS_var : ∑ p ∈ S, (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 ≤
      (q - 1) * q ^ 4 * (A.card : ℝ) := by
    have hsub : S ⊆ (Finset.univ.erase (0 : Fin 5 → F)) ×ˢ (Finset.univ : Finset F) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 ↦
        (Finset.mem_filter.mp hp).2 (by rw [h0, dotProd_zero_left]), Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (by rw [Finset.sum_product]; exact hyperplane_variance_five_le A)
  have hM_sum_R : ∑ p ∈ S, ((M p).card : ℝ) ≤ (q - 1) * (A.card : ℝ) ^ 2 := by
    have hc : ((∑ p ∈ S, (M p).card : ℕ) : ℝ) ≤ (((Fintype.card F - 1) * A.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hM_sum
    rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos] at hc; simpa [q] using hc
  have hM_sq_R : ∑ p ∈ S, ((M p).card : ℝ) ^ 2 ≤ (q - 1) * (A.card : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ p ∈ S, (A.card : ℝ) * ((M p).card : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le p hp) (Nat.cast_nonneg _)
      _ = (A.card : ℝ) * ∑ p ∈ S, ((M p).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A.card : ℝ) * ((q - 1) * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_sum_R (Nat.cast_nonneg _)
      _ = (q - 1) * (A.card : ℝ) ^ 3 := by ring
  have hCS : ∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ≤
      (q - 1) * q ^ 2 * (A.card : ℝ) ^ 2 := by
    have hsq : (∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ))) ^ 2 ≤
        ((q - 1) * q ^ 2 * (A.card : ℝ) ^ 2) ^ 2 := by
      calc
        _ ≤ (∑ p ∈ S, ((M p).card : ℝ) ^ 2) *
              (∑ p ∈ S, (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S _ _
        _ ≤ ((q - 1) * (A.card : ℝ) ^ 3) * ((q - 1) * q ^ 4 * (A.card : ℝ)) :=
            mul_le_mul hM_sq_R hS_var (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = _ := by ring
    nlinarith [show 0 ≤ (q - 1) * q ^ 2 * (A.card : ℝ) ^ 2 by positivity]
  have hT3_R : (q - 1) * (T₃.card : ℝ) ≤
      (q - 1) * (q⁻¹ * (A.card : ℝ) ^ 3 + q ^ 2 * (A.card : ℝ) ^ 2) := by
    have hcast : (q - 1) * (T₃.card : ℝ) ≤ ∑ p ∈ S, ((M p).card : ℝ) * ((I p).card : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hT3_mul
      rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos] at h; simpa [q] using h
    have hdecomp : ∑ p ∈ S, ((M p).card : ℝ) * ((I p).card : ℝ) =
        (q⁻¹ * (A.card : ℝ)) * (∑ p ∈ S, ((M p).card : ℝ)) +
          ∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmain : (q⁻¹ * (A.card : ℝ)) * (∑ p ∈ S, ((M p).card : ℝ)) ≤
        (q - 1) * (q⁻¹ * (A.card : ℝ) ^ 3) := by
      calc
        _ ≤ (q⁻¹ * (A.card : ℝ)) * ((q - 1) * (A.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hM_sum_R (by positivity)
        _ = _ := by ring
    linarith
  exact le_of_mul_le_mul_left hT3_R hqm1_pos

/-- Six-dimensional paraboloid additive energy bound: for any finite field $F$ of odd
characteristic and any subset $E \subseteq P_6 \subset F^5 \times F$,
$E[E, E] \le 6\,\bigl(|F|^{-1} |E|^3 + |F|^2 |E|^2\bigr)$. -/
theorem addEnergy_paraboloid_six_le (hF : ringChar F ≠ 2) {E : Finset ((Fin 5 → F) × F)}
    (hE : E ⊆ paraboloid F 5) :
    (Finset.addEnergy E E : ℝ) ≤
      6 * ((Fintype.card F : ℝ)⁻¹ * (E.card : ℝ) ^ 3 +
        (Fintype.card F : ℝ) ^ 2 * (E.card : ℝ) ^ 2) := by
  let A : Finset (Fin 5 → F) := E.image Prod.fst
  have hlift : ∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 → x = y := fun x hx y hy hxy ↦
    Prod.ext hxy ((mem_paraboloid_iff.mp (hE hx)).trans
      (by rw [hxy, ← mem_paraboloid_iff.mp (hE hy)]))
  have hA_card : A.card = E.card :=
    Finset.card_image_of_injOn fun x hx y hy hxy ↦ hlift x hx y hy hxy
  let T := (A ×ˢ A ×ˢ A).filter (fun t ↦ dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0)
  have hE_le_T : Finset.addEnergy E E ≤ T.card := by
    rw [Finset.addEnergy_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1.1, q.1.2.1, q.2.1.1)) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
      have hd1 : q.2.2.1 = q.1.1.1 + q.1.2.1 - q.2.1.1 :=
        eq_sub_of_add_eq' (congrArg Prod.fst heq).symm
      have hsnd : q.1.1.2 + q.1.2.2 = q.2.1.2 + q.2.2.2 := congrArg Prod.snd heq
      rw [mem_paraboloid_iff.mp (hE ha), mem_paraboloid_iff.mp (hE hb),
        mem_paraboloid_iff.mp (hE hc), mem_paraboloid_iff.mp (hE hd), hd1] at hsnd
      have horth2 : -(2 : F) * dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) = 0 := by
        have hcalc : dotProd q.1.1.1 q.1.1.1 + dotProd q.1.2.1 q.1.2.1 -
            (dotProd q.2.1.1 q.2.1.1 +
              dotProd (q.1.1.1 + q.1.2.1 - q.2.1.1) (q.1.1.1 + q.1.2.1 - q.2.1.1)) =
            -(2 : F) * dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) := by
          simp only [dotProd_add_left, dotProd_add_right, dotProd_sub_left, dotProd_sub_right]
          rw [dotProd_comm q.1.2.1 q.1.1.1, dotProd_comm q.2.1.1 q.1.1.1,
            dotProd_comm q.2.1.1 q.1.2.1]; ring
        rw [← hcalc, hsnd, sub_self]
      have horth : dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) = 0 :=
        (mul_eq_zero.mp horth2).resolve_left (neg_ne_zero.mpr (Ring.two_ne_zero hF))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hc⟩⟩, horth⟩
    · intro q₁ hq₁ q₂ hq₂ hmap
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
      have ha : q₁.1.1 = q₂.1.1 := hlift _ hq₁.1.1.1 _ hq₂.1.1.1 (congrArg (fun z ↦ z.1) hmap)
      have hb : q₁.1.2 = q₂.1.2 := hlift _ hq₁.1.1.2 _ hq₂.1.1.2 (congrArg (fun z ↦ z.2.1) hmap)
      have hc : q₁.2.1 = q₂.2.1 := hlift _ hq₁.1.2.1 _ hq₂.1.2.1 (congrArg (fun z ↦ z.2.2) hmap)
      have hd : q₁.2.2 = q₂.2.2 := add_left_cancel (show q₁.2.1 + q₁.2.2 = q₁.2.1 + q₂.2.2 by
        rw [← hq₁.2, ha, hb, hq₂.2, hc])
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
  let Tiso := (A ×ˢ A ×ˢ A).filter (fun t ↦ dotProd (t.1 - t.2.2) (t.1 - t.2.2) = 0)
  let Tnoniso := (A ×ˢ A ×ˢ A).filter (fun t ↦
    dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧ dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)
  have hT_sub : T ⊆ Tiso ∪ Tnoniso := fun t ht ↦ by
    simp only [T, Finset.mem_filter] at ht
    simp only [Finset.mem_union, Tiso, Tnoniso, Finset.mem_filter]
    by_cases hiso : dotProd (t.1 - t.2.2) (t.1 - t.2.2) = 0
    · exact Or.inl ⟨ht.1, hiso⟩
    · exact Or.inr ⟨ht.1, ht.2, hiso⟩
  have hTiso_card : Tiso.card =
      A.card * ((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ ↦ (t.2.1, (t.1, t.2.2)))
      (fun t ht ↦ by
        simp only [Tiso, Finset.mem_filter, Finset.mem_product] at ht
        exact Finset.mem_product.mpr ⟨ht.1.2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht.1.1, ht.1.2.2⟩, ht.2⟩⟩)
      (fun t₁ _ t₂ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.1) h)
        (Prod.ext (congrArg (fun z ↦ z.1) h) (congrArg (fun z ↦ z.2.2) h)))
      (fun x hx ↦ by
        simp only [Finset.mem_product, Finset.mem_filter] at hx
        exact ⟨(x.2.1, x.1, x.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.2.1.1,
          Finset.mem_product.mpr ⟨hx.1, hx.2.1.2⟩⟩, hx.2.2⟩, rfl⟩)
  have hTiso_le : (Tiso.card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 + (Fintype.card F : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by
    rw [hTiso_card, Nat.cast_mul]
    calc
      _ ≤ (A.card : ℝ) * ((Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 +
            (Fintype.card F : ℝ) ^ 2 * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (isotropic_pairs_five_le hF A) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hTnoniso_le := nonisotropic_triples_five_le A
  have hsum_le : (Finset.addEnergy E E : ℝ) ≤ (Tiso.card : ℝ) + (Tnoniso.card : ℝ) := by
    exact_mod_cast hE_le_T.trans ((Finset.card_le_card hT_sub).trans (Finset.card_union_le _ _))
  have hterm_nn : 0 ≤ (Fintype.card F : ℝ)⁻¹ * (E.card : ℝ) ^ 3 +
      (Fintype.card F : ℝ) ^ 2 * (E.card : ℝ) ^ 2 := by positivity
  rw [hA_card] at hTiso_le hTnoniso_le
  linarith

end SixDimAdditiveEnergy

/-! ### 6. Nontrivial Witnesses over `ZMod 3` -/

section Witnesses

/-- Active witness for `norm_quadGaussSum_eq_sqrt_card` on $\mathbb{F}_3$: the quadratic Gauss sum
of `ZMod.stdAddChar` at $1$ has modulus $\sqrt{3}$. -/
theorem norm_quadGaussSum_zmod3 :
    ‖quadGaussSum (ZMod.stdAddChar (N := 3)) 1‖ = Real.sqrt 3 := by
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  simpa [ZMod.card] using
    norm_quadGaussSum_eq_sqrt_card (F := ZMod 3) h3 (ZMod.isPrimitive_stdAddChar 3) one_ne_zero

/-- Active witness showing that `paraboloidKernel` is non-vanishing on
$\mathbb{F}_3^2 \times \mathbb{F}_3$ and achieves the sharp decay rate $|K(0, 1)| = 3^{-1}$. -/
theorem norm_paraboloidKernel_zmod3_eq :
    ‖paraboloidKernel (ZMod.stdAddChar (N := 3)) ((0 : Fin 2 → ZMod 3), (1 : ZMod 3))‖ =
      (3 : ℝ)⁻¹ := by
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have h := norm_paraboloidKernel_of_snd_ne_zero (F := ZMod 3) (m := 2) h3
    (ZMod.isPrimitive_stdAddChar 3) 0 one_ne_zero
  simp only [ZMod.card, Nat.cast_ofNat] at h
  rw [h]; norm_num

/-- Active witness instantiating the six-dimensional paraboloid additive energy bound on the full
paraboloid $P_6$ over $\mathbb{F}_3$. -/
theorem addEnergy_paraboloid_six_zmod3_le :
    (Finset.addEnergy (paraboloid (ZMod 3) 5) (paraboloid (ZMod 3) 5) : ℝ) ≤
      6 * ((3 : ℝ)⁻¹ * (243 : ℝ) ^ 3 + (3 : ℝ) ^ 2 * (243 : ℝ) ^ 2) := by
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have h := addEnergy_paraboloid_six_le (F := ZMod 3) h3
    (Finset.Subset.refl (paraboloid (ZMod 3) 5))
  rw [card_paraboloid, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    show (3 : ℝ) ^ 5 = 243 by norm_num] at h
  exact h

end Witnesses

end FiniteFieldRestriction

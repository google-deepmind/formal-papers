module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

/-!
# Root Discriminants, Tower Multiplicativity, and Unramified Rigidity

This module develops the theory of root discriminants and relative root discriminant factors for
extensions of algebraic number fields, building on `NumberField.rootDiscr` from Mathlib and
`TauCeti.relDiscr`, `TauCeti.NumberField.ramifiedSupport`, and
`TauCeti.ClassFieldTheory.hilbertClassField` from `TauCeti`.

For an algebraic number field $K$ of degree $d = [K : \mathbb{Q}] \ge 1$ with signed discriminant
$\Delta_K$, the root discriminant $\mathrm{rd}(K) = |\Delta_K|^{1/d}$ normalizes the exponential
growth of $|\Delta_K|$ across field towers. For any finite extension $L / K$ of number fields,
we introduce the relative root discriminant factor
$\mathrm{rd}(L / K) = \mathrm{N}(\mathfrak{d}_{L/K})^{1/[L:\mathbb{Q}]}$ attached to the relative
discriminant ideal $\mathfrak{d}_{L/K} \subseteq \mathcal{O}_K$, prove its positivity, lower bound
$\mathrm{rd}(L / K) \ge 1$, and equivalence between $\mathrm{rd}(L / K) = 1$,
$\mathrm{N}(\mathfrak{d}_{L/K}) = 1$, $\mathfrak{d}_{L/K} = \mathcal{O}_K$, empty ramified support,
and unramifiedness at every height-one prime ideal of $\mathcal{O}_L$.

From the absolute discriminant tower formula
$|\Delta_L| = |\Delta_K|^{[L:K]} \cdot \mathrm{N}(\mathfrak{d}_{L/K})$, we deduce exact
multiplicativity $\mathrm{rd}(L) = \mathrm{rd}(K) \cdot \mathrm{rd}(L / K)$, tower monotonicity
$\mathrm{rd}(K) \le \mathrm{rd}(L)$, strict growth in ramified extensions, constancy along the
Hilbert class field and narrow Hilbert class field, and Minkowski lower bounds characterizing
$\mathrm{rd}(K) = 1 \iff |\Delta_K| = 1 \iff [K : \mathbb{Q}] = 1$.

## Main declarations

- `NumberField.relRootDiscr`: relative root discriminant factor
  $\mathrm{N}(\mathfrak{d}_{L/K})^{1/[L:\mathbb{Q}]}$ of an extension $L / K$ of number fields,
  with defining unfolding `NumberField.relRootDiscr_def` and `@[simp]` self-identity
  `NumberField.relRootDiscr_self`.
- `NumberField.rootDiscr_pos`, `NumberField.rootDiscr_pow_finrank`, `NumberField.one_le_rootDiscr`,
  `NumberField.finrank_eq_of_ringEquiv`, `NumberField.rootDiscr_eq_of_ringEquiv`,
  `NumberField.rootDiscr_eq_of_algEquiv`: positivity, power recovery, lower bound $\ge 1$, and
  isomorphism invariance of $\mathrm{rd}(K)$.
- `NumberField.one_le_absNorm_relDiscr`, `NumberField.relRootDiscr_pos`,
  `NumberField.one_le_relRootDiscr`, `NumberField.relRootDiscr_eq_one_tfae`: lower bounds and
  five-way unramified characterization for $\mathrm{rd}(L / K) = 1$.
- `NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr`,
  `NumberField.abs_discr_eq_pow_mul_absNorm_relDiscr`,
  `NumberField.rootDiscr_eq_mul_relRootDiscr`, `NumberField.rootDiscr_le_of_tower`,
  `NumberField.rootDiscr_eq_tfae`, `NumberField.rootDiscr_lt_iff_ramifiedSupport_nonempty`:
  exact tower formulas, monotonicity, unramified equality criteria, and strict growth under
  ramification.
- `NumberField.rootDiscr_hilbertClassField`, `NumberField.rootDiscr_narrowHilbertClassField`,
  `NumberField.relRootDiscr_hilbertClassField`,
  `NumberField.relRootDiscr_narrowHilbertClassField`: root-discriminant invariance along the
  Hilbert class field and narrow Hilbert class field.
- `NumberField.minkowski_bound_le_rootDiscr`, `NumberField.rpow_four_div_nine_mul_le_rootDiscr`,
  `NumberField.one_lt_rootDiscr_of_one_lt_finrank`, `NumberField.rootDiscr_eq_one_tfae`:
  Minkowski lower bounds and characterization of $\mathbb{Q}$ as the unique number field of root
  discriminant $1$.
- `NumberField.rootDiscr_cyclotomicField_four`,
  `NumberField.exists_nontrivial_unramified_hilbertClassField_rootDiscr_eq`: explicit `[Nontrivial]`
  witnesses separating $\mathrm{rd} = 1$, $\mathrm{rd} > 1$, and nontrivial unramified class field
  extensions with $\mathrm{rd}(L / K) = 1$.
-/

public section

open scoped NumberField Real
open IsDedekindDomain Module NumberField.InfinitePlace

namespace NumberField

/-! ### Definition of root discriminant and relative root discriminant factor -/

section Defs

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The root discriminant of a number field $K$ expressed with exponent $1 / [K : \mathbb{Q}]$,
matching $|\Delta_K|^{1/[K:\mathbb{Q}]}$. -/
theorem rootDiscr_eq_rpow_one_div :
    rootDiscr K = |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ)) := by
  rw [rootDiscr_def, Int.cast_abs, one_div]

/-- The **relative root discriminant factor** $\mathrm{rd}(L / K) =
\mathrm{N}(\mathfrak{d}_{L/K})^{1/[L:\mathbb{Q}]}$ of an extension $L / K$ of number fields,
where $\mathfrak{d}_{L/K} \subseteq \mathcal{O}_K$ is the relative discriminant ideal of
$\mathcal{O}_L$ over $\mathcal{O}_K$. -/
noncomputable def relRootDiscr : ℝ :=
  (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) ^ (finrank ℚ L : ℝ)⁻¹

/-- Defining unfolding of `NumberField.relRootDiscr`. -/
theorem relRootDiscr_def :
    relRootDiscr K L =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) ^ (finrank ℚ L : ℝ)⁻¹ := by
  rw [relRootDiscr]

/-- Expression of `NumberField.relRootDiscr` with exponent $1 / [L : \mathbb{Q}]$. -/
theorem relRootDiscr_eq_rpow_one_div :
    relRootDiscr K L =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) ^ (1 / (finrank ℚ L : ℝ)) := by
  rw [relRootDiscr_def, one_div]

/-- The relative root discriminant factor of the identity extension $K / K$ is $1$. -/
@[simp, grind =]
theorem relRootDiscr_self : relRootDiscr K K = 1 := by
  have hrel :
      @TauCeti.relDiscr (𝓞 K) (𝓞 K) inferInstance inferInstance inferInstance inferInstance
        (NumberField.inst_ringOfIntegersAlgebra K K) inferInstance inferInstance = ⊤ :=
    TauCeti.relDiscr_self
  rw [relRootDiscr_def, hrel, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow]

end Defs

/-! ### Positivity, isomorphism invariance, and unramified criterion -/

section Basic

variable (K : Type*) [Field K] [NumberField K]

/-- The root discriminant of any number field is strictly positive. -/
theorem rootDiscr_pos : 0 < rootDiscr K := by
  rw [rootDiscr_def]
  exact Real.rpow_pos_of_pos (Int.cast_pos.mpr (abs_pos.mpr (discr_ne_zero K))) _

/-- Raising the root discriminant $\mathrm{rd}(K)$ to the natural-number power $[K : \mathbb{Q}]$
recovers the absolute discriminant $|\Delta_K|$ in $\mathbb{R}$. -/
@[simp]
theorem rootDiscr_pow_finrank : rootDiscr K ^ finrank ℚ K = |(discr K : ℝ)| := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [rootDiscr_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hd, Real.rpow_one, Int.cast_abs]

/-- Raising the root discriminant $\mathrm{rd}(K)$ to the real power $[K : \mathbb{Q}]$ recovers
$|\Delta_K|$. -/
theorem rootDiscr_rpow_finrank : rootDiscr K ^ (finrank ℚ K : ℝ) = |(discr K : ℝ)| := by
  rw [Real.rpow_natCast, rootDiscr_pow_finrank]

/-- Every number field has root discriminant at least $1$. -/
theorem one_le_rootDiscr : 1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  refine Real.one_le_rpow ?_ (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end Basic

section IsomorphismInvariance

/-- Any ring isomorphism between characteristic-zero fields is automatically $\mathbb{Q}$-linear
and therefore preserves $\mathbb{Q}$-dimension. -/
theorem finrank_eq_of_ringEquiv {K K' : Type*} [Field K] [CharZero K]
    [Field K'] [CharZero K'] (σ : K ≃+* K') : finrank ℚ K = finrank ℚ K' :=
  (AlgEquiv.ofCommutes (R := ℚ) σ fun _ ↦ by simp).toLinearEquiv.finrank_eq

/-- Every $\mathbb{Q}$-algebra equivalence between number fields preserves the root discriminant. -/
theorem rootDiscr_eq_of_algEquiv {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (σ : K ≃ₐ[ℚ] K') : rootDiscr K = rootDiscr K' := by
  rw [rootDiscr_def, rootDiscr_def, discr_eq_discr_of_algEquiv K σ, σ.toLinearEquiv.finrank_eq]

/-- Every ring isomorphism between number fields preserves both the degree and the signed
discriminant, and hence preserves the root discriminant. -/
theorem rootDiscr_eq_of_ringEquiv {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (σ : K ≃+* K') : rootDiscr K = rootDiscr K' := by
  rw [rootDiscr_def, rootDiscr_def, discr_eq_discr_of_ringEquiv K σ, finrank_eq_of_ringEquiv σ]

end IsomorphismInvariance

section RelativeBasic

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The absolute ideal norm of the relative discriminant ideal $\mathfrak{d}_{L/K}$ of a number
field extension is at least $1$. -/
theorem one_le_absNorm_relDiscr :
    1 ≤ Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
  exact TauCeti.relDiscr_ne_bot

/-- The relative root discriminant factor $\mathrm{rd}(L / K)$ is strictly positive. -/
theorem relRootDiscr_pos : 0 < relRootDiscr K L := by
  rw [relRootDiscr_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (one_le_absNorm_relDiscr K L)) _

/-- Raising $\mathrm{rd}(L / K)$ to the natural-number power $[L : \mathbb{Q}]$ recovers
$\mathrm{N}(\mathfrak{d}_{L/K})$. -/
@[simp]
theorem relRootDiscr_pow_finrank :
    relRootDiscr K L ^ finrank ℚ L = (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [relRootDiscr_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hd, Real.rpow_one]

/-- Raising $\mathrm{rd}(L / K)$ to the real power $[L : \mathbb{Q}]$ recovers
$\mathrm{N}(\mathfrak{d}_{L/K})$. -/
theorem relRootDiscr_rpow_finrank :
    relRootDiscr K L ^ (finrank ℚ L : ℝ) =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) := by
  rw [Real.rpow_natCast, relRootDiscr_pow_finrank]

/-- For every extension $L / K$ of number fields, $\mathrm{rd}(L / K) \ge 1$. -/
theorem one_le_relRootDiscr : 1 ≤ relRootDiscr K L := by
  rw [relRootDiscr_def]
  exact Real.one_le_rpow (Nat.one_le_cast.mpr (one_le_absNorm_relDiscr K L)) (by positivity)

variable {K L}

/-- The relative root discriminant factor equals $1$ if and only if
$\mathrm{N}(\mathfrak{d}_{L/K}) = 1$. -/
theorem relRootDiscr_eq_one_iff_absNorm_eq_one :
    relRootDiscr K L = 1 ↔ Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) = 1 := by
  constructor
  · intro h
    have hpow : relRootDiscr K L ^ finrank ℚ L = 1 := by rw [h, one_pow]
    rw [relRootDiscr_pow_finrank] at hpow
    exact_mod_cast hpow
  · intro h
    rw [relRootDiscr_def, h, Nat.cast_one, Real.one_rpow]

/-- The relative root discriminant factor equals $1$ if and only if
$\mathfrak{d}_{L/K} = \mathcal{O}_K$. -/
theorem relRootDiscr_eq_one_iff_relDiscr_eq_top :
    relRootDiscr K L = 1 ↔ TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ :=
  relRootDiscr_eq_one_iff_absNorm_eq_one.trans Ideal.absNorm_eq_one_iff

/-- The relative discriminant ideal $\mathfrak{d}_{L/K}$ equals $\mathcal{O}_K$ if and only if the
ramified support of $L / K$ in $\mathrm{Spec}^1(\mathcal{O}_K)$ is empty. -/
theorem relDiscr_eq_top_iff_ramifiedSupport_eq_empty :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ ↔ TauCeti.NumberField.ramifiedSupport K L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [TauCeti.NumberField.mem_ramifiedSupport]
  constructor
  · rintro h v hv
    rw [h, ← Ideal.one_eq_top] at hv
    exact v.prime.not_dvd_one hv
  · intro h
    by_contra hne
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (TauCeti.relDiscr (𝓞 K) (𝓞 L)) hne
    have hMne : M ≠ ⊥ := fun hbot ↦ TauCeti.relDiscr_ne_bot (le_bot_iff.mp (hbot ▸ hle))
    exact h ⟨M, hMmax.isPrime, hMne⟩ (Ideal.dvd_iff_le.mpr hle)

/-- The ramified support of $L / K$ is empty if and only if every height-one prime ideal of
$\mathcal{O}_L$ is unramified over $\mathcal{O}_K$. -/
theorem ramifiedSupport_eq_empty_iff_forall_isUnramifiedAt :
    TauCeti.NumberField.ramifiedSupport K L = ∅ ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [TauCeti.NumberField.mem_ramifiedSupport,
    TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt, not_exists, not_not]
  constructor
  · intro h w
    let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
    have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    exact h v ⟨w.asIdeal, w.isPrime, inferInstance⟩
  · intro h v P
    have hPne : (P : Ideal (𝓞 L)) ≠ ⊥ := by
      have := P.property.2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (P : Ideal (𝓞 L))
    exact h ⟨(P : Ideal (𝓞 L)), P.property.1, hPne⟩

/-- The relative discriminant ideal $\mathfrak{d}_{L/K}$ equals $\mathcal{O}_K$ if and only if
every height-one prime ideal of $\mathcal{O}_L$ is unramified over $\mathcal{O}_K$. -/
theorem relDiscr_eq_top_iff_forall_isUnramifiedAt :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  relDiscr_eq_top_iff_ramifiedSupport_eq_empty.trans
    ramifiedSupport_eq_empty_iff_forall_isUnramifiedAt

/-- The relative root discriminant factor $\mathrm{rd}(L / K)$ equals $1$ if and only if every
height-one prime ideal of $\mathcal{O}_L$ is unramified over $\mathcal{O}_K$. -/
theorem relRootDiscr_eq_one_iff_forall_isUnramifiedAt :
    relRootDiscr K L = 1 ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  relRootDiscr_eq_one_iff_relDiscr_eq_top.trans relDiscr_eq_top_iff_forall_isUnramifiedAt

/-- The relative root discriminant factor $\mathrm{rd}(L / K)$ equals $1$ if and only if the
ramified support of $L / K$ is empty. -/
theorem relRootDiscr_eq_one_iff_ramifiedSupport_eq_empty :
    relRootDiscr K L = 1 ↔ TauCeti.NumberField.ramifiedSupport K L = ∅ :=
  relRootDiscr_eq_one_iff_relDiscr_eq_top.trans relDiscr_eq_top_iff_ramifiedSupport_eq_empty

variable (K L) in
/-- Five-way equivalence characterizing unramifiedness of a finite extension $L / K$ of number
fields via its relative root discriminant factor, ideal norm, relative discriminant ideal,
height-one primes of $\mathcal{O}_L$, and ramified support in $\mathcal{O}_K$. -/
theorem relRootDiscr_eq_one_tfae :
    [relRootDiscr K L = 1,
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) = 1,
      TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤,
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal,
      TauCeti.NumberField.ramifiedSupport K L = ∅].TFAE := by
  tfae_have 1 ↔ 2 := relRootDiscr_eq_one_iff_absNorm_eq_one
  tfae_have 2 ↔ 3 := Ideal.absNorm_eq_one_iff
  tfae_have 3 ↔ 5 := relDiscr_eq_top_iff_ramifiedSupport_eq_empty
  tfae_have 5 ↔ 4 := ramifiedSupport_eq_empty_iff_forall_isUnramifiedAt
  tfae_finish

end RelativeBasic

/-! ### Tower formulas, monotonicity, and strict growth under ramification -/

section Tower

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Absolute discriminant tower formula** (in $\mathbb{N}$): for a finite extension $L / K$ of
number fields, $|\Delta_L| = |\Delta_K|^{[L:K]} \cdot \mathrm{N}(\mathfrak{d}_{L/K})$. -/
theorem natAbs_discr_eq_pow_mul_absNorm_relDiscr :
    (discr L).natAbs =
      (discr K).natAbs ^ finrank K L * Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
    TauCeti.relDiscr_def, Ideal.absNorm_relNorm, mul_comm]

/-- **Absolute discriminant tower formula** (in $\mathbb{R}$): for a finite extension $L / K$ of
number fields, $|\Delta_L| = |\Delta_K|^{[L:K]} \cdot \mathrm{N}(\mathfrak{d}_{L/K})$. -/
theorem abs_discr_eq_pow_mul_absNorm_relDiscr :
    |(discr L : ℝ)| =
      |(discr K : ℝ)| ^ finrank K L * (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (natAbs_discr_eq_pow_mul_absNorm_relDiscr K L)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] using h

/-- **Root-discriminant tower formula**: for a finite extension $L / K$ of number fields,
$\mathrm{rd}(L) = \mathrm{rd}(K) \cdot \mathrm{rd}(L / K)$. -/
theorem rootDiscr_eq_mul_relRootDiscr :
    rootDiscr L = rootDiscr K * relRootDiscr K L := by
  have hdKL : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hcast := abs_discr_eq_pow_mul_absNorm_relDiscr K L
  rw [rootDiscr_def, rootDiscr_def, relRootDiscr_def, Int.cast_abs, Int.cast_abs, hcast,
    Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  congr 1
  field_simp [hdKL]

/-- **Monotonicity of root discriminants in towers**: for every finite extension $L / K$ of number
fields, $\mathrm{rd}(K) \le \mathrm{rd}(L)$. -/
theorem rootDiscr_le_of_tower : rootDiscr K ≤ rootDiscr L := by
  rw [rootDiscr_eq_mul_relRootDiscr K L]
  exact le_mul_of_one_le_right (rootDiscr_pos K).le (one_le_relRootDiscr K L)

variable {K L}

/-- In a tower $L / K$ of number fields, $\mathrm{rd}(L) = \mathrm{rd}(K)$ if and only if
$\mathrm{rd}(L / K) = 1$. -/
theorem rootDiscr_eq_iff_relRootDiscr_eq_one :
    rootDiscr L = rootDiscr K ↔ relRootDiscr K L = 1 := by
  rw [rootDiscr_eq_mul_relRootDiscr K L, mul_eq_left₀ (rootDiscr_pos K).ne']

/-- In a tower $L / K$ of number fields, $\mathrm{rd}(L) = \mathrm{rd}(K)$ if and only if
$\mathfrak{d}_{L/K} = \mathcal{O}_K$. -/
theorem rootDiscr_eq_iff_relDiscr_eq_top :
    rootDiscr L = rootDiscr K ↔ TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ :=
  rootDiscr_eq_iff_relRootDiscr_eq_one.trans relRootDiscr_eq_one_iff_relDiscr_eq_top

/-- In a tower $L / K$ of number fields, $\mathrm{rd}(L) = \mathrm{rd}(K)$ if and only if every
height-one prime ideal of $\mathcal{O}_L$ is unramified over $\mathcal{O}_K$. -/
theorem rootDiscr_eq_iff_forall_isUnramifiedAt :
    rootDiscr L = rootDiscr K ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  rootDiscr_eq_iff_relRootDiscr_eq_one.trans relRootDiscr_eq_one_iff_forall_isUnramifiedAt

/-- In a tower $L / K$ of number fields, $\mathrm{rd}(L) = \mathrm{rd}(K)$ if and only if the
ramified support of $L / K$ is empty. -/
theorem rootDiscr_eq_iff_ramifiedSupport_eq_empty :
    rootDiscr L = rootDiscr K ↔ TauCeti.NumberField.ramifiedSupport K L = ∅ :=
  rootDiscr_eq_iff_relRootDiscr_eq_one.trans relRootDiscr_eq_one_iff_ramifiedSupport_eq_empty

variable (K L) in
/-- Equivalence of root-discriminant constancy $\mathrm{rd}(L) = \mathrm{rd}(K)$ with
$\mathrm{rd}(L / K) = 1$, $\mathfrak{d}_{L/K} = \mathcal{O}_K$, unramifiedness at all height-one
primes of $\mathcal{O}_L$, and emptiness of the ramified support. -/
theorem rootDiscr_eq_tfae :
    [rootDiscr L = rootDiscr K,
      relRootDiscr K L = 1,
      TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤,
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal,
      TauCeti.NumberField.ramifiedSupport K L = ∅].TFAE := by
  tfae_have 1 ↔ 2 := rootDiscr_eq_iff_relRootDiscr_eq_one
  tfae_have 2 ↔ 3 := relRootDiscr_eq_one_iff_relDiscr_eq_top
  tfae_have 3 ↔ 4 := relDiscr_eq_top_iff_forall_isUnramifiedAt
  tfae_have 3 ↔ 5 := relDiscr_eq_top_iff_ramifiedSupport_eq_empty
  tfae_finish

/-- Strict root-discriminant growth $\mathrm{rd}(K) < \mathrm{rd}(L)$ holds if and only if
$1 < \mathrm{rd}(L / K)$. -/
theorem rootDiscr_lt_iff_one_lt_relRootDiscr :
    rootDiscr K < rootDiscr L ↔ 1 < relRootDiscr K L := by
  rw [rootDiscr_eq_mul_relRootDiscr K L, lt_mul_iff_one_lt_right (rootDiscr_pos K)]

/-- Strict root-discriminant growth $\mathrm{rd}(K) < \mathrm{rd}(L)$ holds if and only if at
least one height-one prime ideal of $\mathcal{O}_K$ ramifies in $L$. -/
theorem rootDiscr_lt_iff_ramifiedSupport_nonempty :
    rootDiscr K < rootDiscr L ↔ (TauCeti.NumberField.ramifiedSupport K L).Nonempty := by
  rw [(rootDiscr_le_of_tower K L).lt_iff_ne, ne_comm, not_iff_comm,
    Finset.not_nonempty_iff_eq_empty]
  exact (rootDiscr_eq_iff_ramifiedSupport_eq_empty (K := K) (L := L)).symm

/-- Strict root-discriminant growth $\mathrm{rd}(K) < \mathrm{rd}(L)$ holds if and only if some
height-one prime ideal of $\mathcal{O}_L$ is ramified over $\mathcal{O}_K$. -/
theorem rootDiscr_lt_iff_exists_not_isUnramifiedAt :
    rootDiscr K < rootDiscr L ↔
      ∃ w : HeightOneSpectrum (𝓞 L), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  rw [(rootDiscr_le_of_tower K L).lt_iff_ne, ne_comm, ← not_forall]
  exact (rootDiscr_eq_iff_forall_isUnramifiedAt (K := K) (L := L)).not

end Tower

/-! ### Hilbert class field and narrow Hilbert class field invariance -/

section HilbertClassField

variable {K : Type} [Field K] [NumberField K]

/-- The relative root discriminant factor of the Hilbert class field $H_K$ over $K$ is $1$. -/
@[simp, grind =]
theorem relRootDiscr_hilbertClassField :
    relRootDiscr K (TauCeti.ClassFieldTheory.hilbertClassField K) = 1 :=
  relRootDiscr_eq_one_iff_forall_isUnramifiedAt.mpr
    (TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassField K)

/-- **Hilbert class field root-discriminant invariance**: $\mathrm{rd}(H_K) = \mathrm{rd}(K)$. -/
@[simp]
theorem rootDiscr_hilbertClassField :
    rootDiscr (TauCeti.ClassFieldTheory.hilbertClassField K) = rootDiscr K :=
  rootDiscr_eq_iff_forall_isUnramifiedAt.mpr
    (TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassField K)

/-- The relative root discriminant factor of the narrow Hilbert class field $H_K^+$ over $K$ is
$1$. -/
@[simp, grind =]
theorem relRootDiscr_narrowHilbertClassField :
    relRootDiscr K (TauCeti.ClassFieldTheory.narrowHilbertClassField K) = 1 :=
  relRootDiscr_eq_one_iff_forall_isUnramifiedAt.mpr
    (TauCeti.ClassFieldTheory.isUnramifiedAt_narrowHilbertClassField K)

/-- **Narrow Hilbert class field root-discriminant invariance**:
$\mathrm{rd}(H_K^+) = \mathrm{rd}(K)$. -/
@[simp]
theorem rootDiscr_narrowHilbertClassField :
    rootDiscr (TauCeti.ClassFieldTheory.narrowHilbertClassField K) = rootDiscr K :=
  rootDiscr_eq_iff_forall_isUnramifiedAt.mpr
    (TauCeti.ClassFieldTheory.isUnramifiedAt_narrowHilbertClassField K)

end HilbertClassField

/-! ### Minkowski lower bounds and characterization of rational root discriminant -/

section Minkowski

variable (K : Type*) [Field K] [NumberField K]

/-- **Minkowski lower bound on the root discriminant**: every number field $K$ of degree
$d = [K : \mathbb{Q}]$ with $r_2$ complex places satisfies
$\mathrm{rd}(K) \ge d^2 / ((4 / \pi)^{2 r_2 / d} \cdot (d!)^{2 / d})$. -/
theorem minkowski_bound_le_rootDiscr :
    (finrank ℚ K : ℝ) ^ 2 /
      ((4 / Real.pi) ^ (2 * (nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
        ((finrank ℚ K).factorial : ℝ) ^ (2 / (finrank ℚ K : ℝ))) ≤ rootDiscr K := by
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h4pi : (0 : ℝ) < 4 / Real.pi := by positivity
  have hfac : (0 : ℝ) < ((finrank ℚ K).factorial : ℝ) := by positivity
  rw [rootDiscr_def,
    ← Real.rpow_le_rpow_iff (z := finrank ℚ K) (by positivity) (by positivity) hd,
    Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h4pi.le, div_mul_cancel₀ _ hd.ne',
    show (2 : ℝ) * (nrComplexPlaces K : ℝ) = ((2 * nrComplexPlaces K : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast (4 / Real.pi) (2 * nrComplexPlaces K),
    ← Real.rpow_mul hfac.le, div_mul_cancel₀ _ hd.ne', Real.rpow_two,
    Real.rpow_natCast ((finrank ℚ K : ℝ) ^ 2), ← pow_mul]
  exact abs_discr_ge' K

variable {K}

/-- **Uniform Minkowski lower bound for nontrivial extensions**: if $[K : \mathbb{Q}] > 1$, then
$(4 / 9)^{1 / [K:\mathbb{Q}]} \cdot (3 \pi / 4) \le \mathrm{rd}(K)$. -/
theorem rpow_four_div_nine_mul_le_rootDiscr (h : 1 < finrank ℚ K) :
    (4 / 9 : ℝ) ^ (1 / (finrank ℚ K : ℝ)) * (3 * Real.pi / 4) ≤ rootDiscr K := by
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h3pi : (0 : ℝ) < 3 * Real.pi / 4 := by positivity
  rw [rootDiscr_def,
    ← Real.rpow_le_rpow_iff (z := finrank ℚ K) (by positivity) (by positivity) hd,
    Real.mul_rpow (by positivity) h3pi.le,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one,
    Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  exact abs_discr_ge h

/-- **Hermite–Minkowski root-discriminant bound**: every number field of degree
$[K : \mathbb{Q}] > 1$ satisfies $1 < \mathrm{rd}(K)$. -/
theorem one_lt_rootDiscr_of_one_lt_finrank (h : 1 < finrank ℚ K) : 1 < rootDiscr K := by
  rw [rootDiscr_def]
  refine Real.one_lt_rpow ?_ (inv_pos.mpr (Nat.cast_pos.mpr finrank_pos))
  have h2 : (2 : ℝ) < |(discr K : ℝ)| := by exact_mod_cast abs_discr_gt_two h
  rw [Int.cast_abs]
  linarith

/-- A number field of degree $1$ over $\mathbb{Q}$ has signed discriminant $1$. -/
theorem discr_eq_one_of_finrank_eq_one (h : finrank ℚ K = 1) : discr K = 1 := by
  let e : ℚ ≃ₐ[ℚ] K :=
    AlgEquiv.ofBijective (Algebra.ofId ℚ K)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  rw [← discr_eq_discr_of_algEquiv ℚ e, Rat.numberField_discr]

/-- For a number field $K$, $|\Delta_K| = 1$ in $\mathbb{N}$ if and only if
$[K : \mathbb{Q}] = 1$. -/
@[simp, grind =]
theorem natAbs_discr_eq_one_iff_finrank_eq_one :
    (discr K).natAbs = 1 ↔ finrank ℚ K = 1 := by
  constructor
  · intro h
    have hpos : 0 < finrank ℚ K := finrank_pos
    by_contra hne
    have hgt : 2 < |discr K| := abs_discr_gt_two (by omega)
    have habs : |discr K| = 1 := by
      rw [Int.abs_eq_natAbs, h, Nat.cast_one]
    omega
  · intro h
    rw [discr_eq_one_of_finrank_eq_one h, Int.natAbs_one]

/-- For a number field $K$, $|\Delta_K| = 1$ in $\mathbb{R}$ if and only if
$[K : \mathbb{Q}] = 1$. -/
theorem abs_discr_eq_one_iff_finrank_eq_one :
    |(discr K : ℝ)| = 1 ↔ finrank ℚ K = 1 := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_eq_one]
  exact natAbs_discr_eq_one_iff_finrank_eq_one

/-- For a number field $K$, $\mathrm{rd}(K) = 1$ if and only if $|\Delta_K| = 1$ in $\mathbb{N}$. -/
theorem rootDiscr_eq_one_iff_natAbs_discr_eq_one :
    rootDiscr K = 1 ↔ (discr K).natAbs = 1 := by
  constructor
  · intro h
    have hpow : rootDiscr K ^ finrank ℚ K = 1 := by rw [h, one_pow]
    rw [rootDiscr_pow_finrank, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hpow
    exact_mod_cast hpow
  · intro h
    rw [rootDiscr_def, Int.abs_eq_natAbs, h, Nat.cast_one, Int.cast_one, Real.one_rpow]

/-- For a number field $K$, $\mathrm{rd}(K) = 1$ if and only if $|\Delta_K| = 1$ in $\mathbb{R}$. -/
theorem rootDiscr_eq_one_iff_abs_discr_eq_one :
    rootDiscr K = 1 ↔ |(discr K : ℝ)| = 1 := by
  rw [rootDiscr_eq_one_iff_natAbs_discr_eq_one, natAbs_discr_eq_one_iff_finrank_eq_one,
    abs_discr_eq_one_iff_finrank_eq_one]

/-- **Characterization of rational root discriminant**: $\mathrm{rd}(K) = 1$ if and only if
$[K : \mathbb{Q}] = 1$. -/
@[simp, grind =]
theorem rootDiscr_eq_one_iff_finrank_eq_one :
    rootDiscr K = 1 ↔ finrank ℚ K = 1 :=
  rootDiscr_eq_one_iff_natAbs_discr_eq_one.trans natAbs_discr_eq_one_iff_finrank_eq_one

variable (K) in
/-- Equivalence of $\mathrm{rd}(K) = 1$, $|\Delta_K| = 1$ (in $\mathbb{N}$ and $\mathbb{R}$), and
$[K : \mathbb{Q}] = 1$. -/
theorem rootDiscr_eq_one_tfae :
    [rootDiscr K = 1,
      (discr K).natAbs = 1,
      |(discr K : ℝ)| = 1,
      finrank ℚ K = 1].TFAE := by
  tfae_have 1 ↔ 2 := rootDiscr_eq_one_iff_natAbs_discr_eq_one
  tfae_have 2 ↔ 4 := natAbs_discr_eq_one_iff_finrank_eq_one
  tfae_have 3 ↔ 4 := abs_discr_eq_one_iff_finrank_eq_one
  tfae_finish

end Minkowski

/-! ### Non-vacuity and separation witnesses on nontrivial number fields -/

section Witnesses

/-- Explicit root discriminant of the Gaussian rationals
$\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$: $\mathrm{rd}(\mathbb{Q}(i)) = 2 > 1$,
witnessing strict inequality over $\mathrm{rd}(\mathbb{Q}) = 1$. -/
theorem rootDiscr_cyclotomicField_four :
    rootDiscr (CyclotomicField 4 ℚ) = 2 ∧
      relRootDiscr ℚ (CyclotomicField 4 ℚ) = 2 ∧
      1 < rootDiscr (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hdeg : finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hrd : rootDiscr (CyclotomicField 4 ℚ) = 2 := by
    rw [rootDiscr_def, NumberField.WorkedExamples.abs_discr_cyclotomicField_four, hdeg]
    norm_num
  have hrel : relRootDiscr ℚ (CyclotomicField 4 ℚ) = 2 := by
    have hmul := rootDiscr_eq_mul_relRootDiscr ℚ (CyclotomicField 4 ℚ)
    rw [hrd, rootDiscr_rat, one_mul] at hmul
    exact hmul.symm
  exact ⟨hrd, hrel, by linarith⟩

/-- Explicit nontrivial unramified extension witness: for $K = \mathbb{Q}(\sqrt{-5})$, its Hilbert
class field $H_K$ has degree $[H_K : K] = 2 > 1$ while satisfying $\mathrm{rd}(H_K / K) = 1$,
$\mathrm{rd}(H_K) = \mathrm{rd}(K)$, and $1 < \mathrm{rd}(K)$. -/
theorem exists_nontrivial_unramified_hilbertClassField_rootDiscr_eq :
    ∃ (K L : Type) (_ : Field K) (_ : NumberField K) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L),
      1 < finrank K L ∧
      relRootDiscr K L = 1 ∧
      rootDiscr L = rootDiscr K ∧
      1 < rootDiscr K := by
  let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
  let L := ↥(TauCeti.ClassFieldTheory.hilbertClassField K)
  refine ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, relRootDiscr_hilbertClassField, rootDiscr_hilbertClassField, ?_⟩
  · rw [TauCeti.ClassFieldTheory.finrank_hilbertClassField,
      TauCeti.NumberField.SqrtNegFive.classNumber_eq_two]
    decide
  · apply one_lt_rootDiscr_of_one_lt_finrank
    rw [QuadraticAlgebra.finrank_eq_two]
    decide

end Witnesses

end NumberField

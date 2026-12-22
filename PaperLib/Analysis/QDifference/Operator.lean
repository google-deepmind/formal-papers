module

public import PaperLib.Analysis.QDifference.ConvergentSeries
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import TauCeti.RingTheory.LaurentSeries.Valuation.Basic

import Mathlib.Tactic.Ring

/-!
# Linear $q$-Difference Operator Rings and Rescaling Automorphisms

Operator-algebraic foundations for linear $q$-difference equations over formal and convergent
power-series and Laurent-series rings (`K⟦X⟧`, `K⸨X⸩`, `PowerSeries.convergentSubalgebra K`,
`LaurentSeries.convergentSubalgebra K`):

1. **Multiplicative rescaling automorphisms**: extension of `TauCeti.LaurentSeries.rescale` with
   variable action (`rescale_X`), iteration (`rescale_iterate`, `rescale_symm_iterate`), and
   invariance of the real valuation `LaurentSeries.realAddVal` (`realAddVal_rescale`).
2. **Non-commutative rings of $q$-difference operators**: `QDifference.LaurentOp`,
   `QDifference.ConvergentOp`, and `QDifference.PowerSeriesOp` built on `TauCeti.OreExtension`,
   connected by the canonical embeddings `QDifference.toLaurentOp` and their operator actions via
   `OreExtension.liftAlgHom` (`QDifference.apply`), together with the $x^r$-conjugation identity
   for order-$1$ factors (`QDifference.C_single_mul_orderOne`).
3. **Differential Euler operators**: the Euler derivation $\delta = x \frac{d}{dx}$ via
   `LaurentSeries.weightDerivation` and its Ore operator ring `QDifference.EulerDiffOp`.
4. **Positive and negative witnesses**: operator non-commutativity (`x σ_q ≠ σ_q x`) and evaluation
   of the Euler differential operator vs. $q$-difference operator at $q = 2$.

## Main declarations

* `TauCeti.LaurentSeries.rescale_X`, `TauCeti.LaurentSeries.rescale_iterate`,
  `TauCeti.LaurentSeries.realAddVal_rescale`: rescaling identities and valuation invariance.
* `PowerSeries.rescaleAlgHom`, `LaurentSeries.convergentRescale`: algebra homomorphisms and
  automorphisms for $x \mapsto q x$.
* `QDifference.LaurentOp`, `QDifference.ConvergentOp`, `QDifference.PowerSeriesOp`,
  `QDifference.toLaurentOp`: genuine Ore rings $R[\sigma_q]$ over the four analytic and formal
  series rings.
* `QDifference.apply`, `QDifference.apply_mul`, `QDifference.apply_C_mul_X_sub`,
  `QDifference.C_single_mul_orderOne`: action of $R[\sigma_q]$ and $x^r$-conjugation.
* `QDifference.eulerSigmaDerivation`, `QDifference.EulerDiffOp`, `QDifference.diffApply`:
  Euler differential operators $\mathbb{C}[x^{-1}][[x]][x\partial_x]$.

## References

* Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*, arXiv:2107.03536
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open HahnSeries LaurentSeries PowerSeries TauCeti
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

section RescaleLemmas

variable {R : Type*}

/-- Rescaling the indeterminate $X$ by $q \in R^\times$ yields $q X$. -/
theorem rescale_X [CommSemiring R] (q : Rˣ) :
    rescale q (single (1 : ℤ) (1 : R)) = single (1 : ℤ) (q : R) := by
  simp [rescale_single]

/-- Positive iteration of the rescaling automorphism satisfies $\sigma_q^k = \sigma_{q^k}$. -/
theorem rescale_iterate [CommSemiring R] (q : Rˣ) (k : ℕ) (f : R⸨X⸩) :
    (((rescale q : R⸨X⸩ ≃ₐ[R] R⸨X⸩))^[k]) f = rescale (q ^ k) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, AlgEquiv.mul_apply]

/-- Negative iteration of the rescaling automorphism satisfies $\sigma_q^{-k} = \sigma_{q^{-k}}$. -/
@[simp]
theorem rescale_symm_iterate [CommSemiring R] (q : Rˣ) (k : ℕ) (f : R⸨X⸩) :
    (((rescale q : R⸨X⸩ ≃ₐ[R] R⸨X⸩).symm)^[k]) f = rescale (q⁻¹ ^ k) f := by
  have hsymm : (rescale q : R⸨X⸩ ≃ₐ[R] R⸨X⸩).symm = rescale q⁻¹ := by
    refine AlgEquiv.ext fun g ↦ (rescale q).injective ?_
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgEquiv.one_apply]
  rw [hsymm]
  exact rescale_iterate q⁻¹ k f

/-- Rescaling by a unit preserves the real additive valuation on Laurent series. -/
theorem realAddVal_rescale [CommRing R] [IsDomain R] (q : Rˣ) (f : R⸨X⸩) :
    _root_.LaurentSeries.realAddVal R (rescale q f) = _root_.LaurentSeries.realAddVal R f := by
  simp [_root_.LaurentSeries.realAddVal_apply]

end RescaleLemmas

end TauCeti.LaurentSeries

namespace PowerSeries

/-- Inclusion `PowerSeries.convergentSubalgebra K →ₐ[K] K⟦X⟧` as a $K$-algebra homomorphism. -/
noncomputable def convergentSubalgebraVal (K : Type*) [NormedField K] :
    PowerSeries.convergentSubalgebra K →ₐ[K] K⟦X⟧ :=
  (PowerSeries.convergentSubalgebra K).val

@[simp]
theorem convergentSubalgebraVal_apply {K : Type*} [NormedField K]
    (f : PowerSeries.convergentSubalgebra K) :
    convergentSubalgebraVal K f = (f : K⟦X⟧) :=
  rfl

/-- Canonical embedding of formal power series into formal Laurent series as an $R$-algebra
homomorphism. -/
noncomputable def toLaurentAlgHom (R : Type*) [CommSemiring R] : R⟦X⟧ →ₐ[R] R⸨X⸩ where
  toRingHom := HahnSeries.ofPowerSeries ℤ R
  commutes' _ := rfl

@[simp]
theorem toLaurentAlgHom_apply {R : Type*} [CommSemiring R] (f : R⟦X⟧) :
    toLaurentAlgHom R f = (f : R⸨X⸩) :=
  rfl

end PowerSeries

namespace LaurentSeries

section ConvergentRescale

variable {K : Type*} [NormedField K]

variable (K) in
/-- Rescaling automorphism $f(x) \mapsto f(q x)$ on the convergent Laurent subalgebra
$K[x^{-1}]\{x\}$. -/
noncomputable def convergentRescale (q : Kˣ) :
    LaurentSeries.convergentSubalgebra K ≃ₐ[K] LaurentSeries.convergentSubalgebra K where
  toFun f := ⟨TauCeti.LaurentSeries.rescale q (f : K⸨X⸩),
    (LaurentSeries.isConvergent_rescale_iff q _).mpr
      ((LaurentSeries.mem_convergentSubalgebra_iff _).mp f.property)⟩
  invFun f := ⟨TauCeti.LaurentSeries.rescale q⁻¹ (f : K⸨X⸩),
    (LaurentSeries.isConvergent_rescale_iff q⁻¹ _).mpr
      ((LaurentSeries.mem_convergentSubalgebra_iff _).mp f.property)⟩
  left_inv f := Subtype.ext <| by
    change TauCeti.LaurentSeries.rescale q⁻¹ (TauCeti.LaurentSeries.rescale q (f : K⸨X⸩)) = f
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  right_inv f := Subtype.ext <| by
    change TauCeti.LaurentSeries.rescale q (TauCeti.LaurentSeries.rescale q⁻¹ (f : K⸨X⸩)) = f
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext <| by
    change TauCeti.LaurentSeries.rescale q (algebraMap K K⸨X⸩ a * (f : K⸨X⸩)) =
      algebraMap K K⸨X⸩ a * TauCeti.LaurentSeries.rescale q (f : K⸨X⸩)
    rw [map_mul]
    congr 1
    change TauCeti.LaurentSeries.rescale q (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a)) = _
    rw [TauCeti.LaurentSeries.rescale_coe, PowerSeries.rescale_C]
    rfl

@[simp, grind =]
theorem coe_convergentRescale (q : Kˣ)
    (f : LaurentSeries.convergentSubalgebra K) :
    ((convergentRescale K q f : LaurentSeries.convergentSubalgebra K) : K⸨X⸩) =
      TauCeti.LaurentSeries.rescale q (f : K⸨X⸩) :=
  rfl

end ConvergentRescale

end LaurentSeries

namespace QDifference

/-! ### Non-commutative rings of $q$-difference operators $R[\sigma_q]$ -/

/-- The rescaling $R$-algebra endomorphism $f(X) \mapsto f(q X)$ on
$R\llparenthesis X\rrparenthesis$ for `HahnSeries.powerSeriesAlgebra`. -/
noncomputable def laurentRescaleAlgHom {R : Type*} [CommSemiring R] (q : Rˣ) :
    R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toRingHom := (TauCeti.LaurentSeries.rescale q : R⸨X⸩ ≃ₐ[R] R⸨X⸩).toRingEquiv.toRingHom
  commutes' r := by
    change TauCeti.LaurentSeries.rescale q (HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r)) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r)
    rw [TauCeti.LaurentSeries.rescale_coe, PowerSeries.rescale_C]

@[simp]
theorem laurentRescaleAlgHom_apply {R : Type*} [CommSemiring R] (q : Rˣ) (f : R⸨X⸩) :
    laurentRescaleAlgHom q f = TauCeti.LaurentSeries.rescale q f :=
  rfl

/-- Ring of formal Laurent $q$-difference operators $(R\llparenthesis X\rrparenthesis)[\sigma_q]$
for a unit $q \in R^\times$. -/
abbrev LaurentOp (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  OreExtension (laurentRescaleAlgHom (R := R) q) 0

/-- Ring of analytic $q$-difference operators $(K\{X\})[\sigma_q]$ with convergent power-series
coefficients over a normed field `K`. -/
abbrev ConvergentOp (K : Type*) [NormedField K] (q : Kˣ) : Type _ :=
  OreExtension ((PowerSeries.convergentRescale (K := K) q).toAlgHom) 0

/-- Ring of formal power-series $q$-difference operators $(R\llbracket X\rrbracket)[\sigma_q]$. -/
abbrev PowerSeriesOp (R : Type*) [CommRing R] (q : R) : Type _ :=
  OreExtension (PowerSeries.rescaleAlgHom (R := R) q) 0

/-- Inclusion of convergent $q$-difference operators $(K\{X\})[\sigma_q]$ into formal Laurent
$q$-difference operators $(K\llparenthesis X\rrparenthesis)[\sigma_q]$. -/
noncomputable def toLaurentOp (K : Type*) [NormedField K] (q : Kˣ) :
    ConvergentOp K q →ₐ[K] LaurentOp K q :=
  OreExtension.mapAlgHom
    ((PowerSeries.toLaurentAlgHom K).comp (PowerSeries.convergentSubalgebraVal K))
    (fun a ↦ by
      change (((PowerSeries.convergentRescale (K := K) q a :
          PowerSeries.convergentSubalgebra K) : K⟦X⟧) : K⸨X⸩) =
        TauCeti.LaurentSeries.rescale q (((a : K⟦X⟧) : K⸨X⸩))
      rw [PowerSeries.coe_convergentRescale, TauCeti.LaurentSeries.rescale_coe])
    (fun _ ↦ by simp)

@[simp]
theorem toLaurentOp_C {K : Type*} [NormedField K] (q : Kˣ)
    (a : PowerSeries.convergentSubalgebra K) :
    toLaurentOp K q (OreExtension.C a) = OreExtension.C ((a : K⟦X⟧) : K⸨X⸩) := by
  rw [toLaurentOp, OreExtension.mapAlgHom_C]
  rfl

@[simp]
theorem toLaurentOp_X {K : Type*} [NormedField K] (q : Kˣ) :
    toLaurentOp K q OreExtension.X = OreExtension.X := by
  rw [toLaurentOp, OreExtension.mapAlgHom_X]

@[simp]
theorem toLaurentOp_monomial {K : Type*} [NormedField K] (q : Kˣ) (m : ℕ)
    (a : PowerSeries.convergentSubalgebra K) :
    toLaurentOp K q (OreExtension.monomial m a) = OreExtension.monomial m ((a : K⟦X⟧) : K⸨X⸩) := by
  rw [toLaurentOp, OreExtension.mapAlgHom_monomial]
  rfl

/-- Evaluation of left coefficients of `QDifference.toLaurentOp`. -/
@[simp]
theorem coeff_toLaurentOp {K : Type*} [NormedField K] (q : Kˣ) (L : ConvergentOp K q) (n : ℕ) :
    (toLaurentOp K q L).coeff n = ((L.coeff n : PowerSeries.convergentSubalgebra K) : K⟦X⟧) := by
  induction L using OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    simp only [map_add, OreExtension.coeff_add, toLaurentOp_monomial, OreExtension.coeff_monomial,
      ih]
    split_ifs <;> simp

/-- `QDifference.toLaurentOp` is injective. -/
theorem toLaurentOp_injective {K : Type*} [NormedField K] (q : Kˣ) :
    Function.Injective (toLaurentOp K q) := by
  intro L₁ L₂ h
  refine OreExtension.ext fun n ↦ ?_
  have h1 := congrArg (fun p : LaurentOp K q ↦ p.coeff n) h
  rw [coeff_toLaurentOp, coeff_toLaurentOp] at h1
  exact Subtype.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) h1)

/-- Inclusion of formal power-series $q$-difference operators $(R\llbracket X\rrbracket)[\sigma_q]$
into formal Laurent $q$-difference operators $(R\llparenthesis X\rrparenthesis)[\sigma_q]$. -/
noncomputable def powerSeriesOpToLaurentOp (R : Type*) [CommRing R] (q : Rˣ) :
    PowerSeriesOp R (q : R) →ₐ[R] LaurentOp R q :=
  OreExtension.mapAlgHom (PowerSeries.toLaurentAlgHom R)
    (fun a ↦ by
      change ((MvPowerSeries.rescaleAlgHom (fun _ : Unit ↦ (q : R)) a : R⟦X⟧) : R⸨X⸩) =
        TauCeti.LaurentSeries.rescale q (a : R⸨X⸩)
      rw [MvPowerSeries.rescaleAlgHom_apply, ← PowerSeries.rescale_eq,
        TauCeti.LaurentSeries.rescale_coe])
    (fun _ ↦ by simp)

@[simp]
theorem powerSeriesOpToLaurentOp_C {R : Type*} [CommRing R] (q : Rˣ) (a : R⟦X⟧) :
    powerSeriesOpToLaurentOp R q (OreExtension.C a) = OreExtension.C (a : R⸨X⸩) := by
  rw [powerSeriesOpToLaurentOp, OreExtension.mapAlgHom_C]
  rfl

@[simp]
theorem powerSeriesOpToLaurentOp_X {R : Type*} [CommRing R] (q : Rˣ) :
    powerSeriesOpToLaurentOp R q OreExtension.X = OreExtension.X := by
  rw [powerSeriesOpToLaurentOp, OreExtension.mapAlgHom_X]

@[simp]
theorem powerSeriesOpToLaurentOp_monomial {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) (a : R⟦X⟧) :
    powerSeriesOpToLaurentOp R q (OreExtension.monomial m a) =
      OreExtension.monomial m (a : R⸨X⸩) := by
  rw [powerSeriesOpToLaurentOp, OreExtension.mapAlgHom_monomial]
  rfl

@[simp]
theorem coeff_powerSeriesOpToLaurentOp {R : Type*} [CommRing R] (q : Rˣ)
    (L : PowerSeriesOp R (q : R)) (n : ℕ) :
    (powerSeriesOpToLaurentOp R q L).coeff n = (L.coeff n : R⸨X⸩) := by
  induction L using OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    simp only [map_add, OreExtension.coeff_add, powerSeriesOpToLaurentOp_monomial,
      OreExtension.coeff_monomial, ih]
    split_ifs <;> simp

section Action

variable {R : Type*} [CommRing R]

/-- Canonical action of a $q$-difference operator
$L \in (R\llparenthesis X\rrparenthesis)[\sigma_q]$ on $f \in R\llparenthesis X\rrparenthesis$. -/
noncomputable def apply (q : Rˣ) (L : LaurentOp R q) (f : R⸨X⸩) : R⸨X⸩ :=
  (OreExtension.lift
    ({ toFun := LinearMap.mulLeft R
       map_one' := LinearMap.mulLeft_one R R⸨X⸩
       map_mul' := LinearMap.mulLeft_mul R R⸨X⸩
       map_zero' := LinearMap.mulLeft_zero_eq_zero R R⸨X⸩
       map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _ } :
        R⸨X⸩ →+* Module.End R R⸨X⸩)
    ({ toFun := fun g ↦ laurentRescaleAlgHom q g
       map_add' := fun g h ↦ map_add _ g h
       map_smul' := fun c g ↦ by
         simp only [RingHom.id_apply, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul,
           AlgHom.commutes] } :
        Module.End R R⸨X⸩)
    (fun a ↦ LinearMap.ext fun b ↦ by
      simp only [mul_apply_eq_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, SigmaDerivation.coe_zero,
        Pi.zero_apply, map_zero, add_zero, map_mul]) L) f

/-- Unfolding of `QDifference.apply` via `OreExtension.lift`. -/
theorem apply_def (q : Rˣ) (L : LaurentOp R q) (f : R⸨X⸩) :
    apply q L f =
      (OreExtension.lift
        ({ toFun := LinearMap.mulLeft R
           map_one' := LinearMap.mulLeft_one R R⸨X⸩
           map_mul' := LinearMap.mulLeft_mul R R⸨X⸩
           map_zero' := LinearMap.mulLeft_zero_eq_zero R R⸨X⸩
           map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _ } :
            R⸨X⸩ →+* Module.End R R⸨X⸩)
        ({ toFun := fun g ↦ laurentRescaleAlgHom q g
           map_add' := fun g h ↦ map_add _ g h
           map_smul' := fun c g ↦ by
             simp only [RingHom.id_apply, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul,
               AlgHom.commutes] } :
            Module.End R R⸨X⸩)
        (fun a ↦ LinearMap.ext fun b ↦ by
          simp only [mul_apply_eq_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, SigmaDerivation.coe_zero,
            Pi.zero_apply, map_zero, add_zero, map_mul]) L) f :=
  rfl

@[simp]
theorem apply_C (q : Rˣ) (a f : R⸨X⸩) : apply q (OreExtension.C a) f = a * f := by
  rw [apply, OreExtension.lift_C]
  rfl

@[simp]
theorem apply_X (q : Rˣ) (f : R⸨X⸩) :
    apply q (OreExtension.X : LaurentOp R q) f = TauCeti.LaurentSeries.rescale q f := by
  rw [apply, OreExtension.lift_X]
  rfl

@[simp]
theorem apply_one (q : Rˣ) (f : R⸨X⸩) : apply q 1 f = f := by
  rw [apply, map_one]
  rfl

@[simp]
theorem apply_zero (q : Rˣ) (f : R⸨X⸩) : apply q 0 f = 0 := by
  rw [apply, map_zero]
  rfl

@[simp]
theorem apply_add (q : Rˣ) (L₁ L₂ : LaurentOp R q) (f : R⸨X⸩) :
    apply q (L₁ + L₂) f = apply q L₁ f + apply q L₂ f := by
  rw [apply, map_add]
  rfl

@[simp]
theorem apply_sub (q : Rˣ) (L₁ L₂ : LaurentOp R q) (f : R⸨X⸩) :
    apply q (L₁ - L₂) f = apply q L₁ f - apply q L₂ f := by
  rw [apply, map_sub]
  rfl

@[simp]
theorem apply_neg (q : Rˣ) (L : LaurentOp R q) (f : R⸨X⸩) :
    apply q (-L) f = -apply q L f := by
  rw [apply, map_neg]
  rfl

@[simp]
theorem apply_mul (q : Rˣ) (L₁ L₂ : LaurentOp R q) (f : R⸨X⸩) :
    apply q (L₁ * L₂) f = apply q L₁ (apply q L₂ f) := by
  rw [apply, map_mul, mul_apply_eq_comp]
  rfl

@[simp]
theorem apply_smul (q : Rˣ) (c : R) (L : LaurentOp R q) (f : R⸨X⸩) :
    apply q (c • L) f = c • apply q L f := by
  rw [Algebra.smul_def, OreExtension.algebraMap_apply, apply_mul, apply_C,
    TauCeti.laurentSeries_algebraMap_mul_eq_smul]

@[simp]
theorem apply_sum {ι : Type*} (s : Finset ι) (q : Rˣ) (L : ι → LaurentOp R q) (f : R⸨X⸩) :
    apply q (∑ i ∈ s, L i) f = ∑ i ∈ s, apply q (L i) f := by
  rw [apply, map_sum, LinearMap.sum_apply]
  rfl

/-- Action of a binomial order-$1$ operator $(a \sigma_q + b)(f) = a \sigma_q(f) + b f$. -/
theorem apply_C_mul_X_add (q : Rˣ) (a b f : R⸨X⸩) :
    apply q (OreExtension.C a * OreExtension.X + OreExtension.C b) f =
      a * TauCeti.LaurentSeries.rescale q f + b * f := by
  simp

/-- Action of $(a \sigma_q - b)(f) = a \sigma_q(f) - b f$. -/
theorem apply_C_mul_X_sub (q : Rˣ) (a b f : R⸨X⸩) :
    apply q (OreExtension.C a * OreExtension.X - OreExtension.C b) f =
      a * TauCeti.LaurentSeries.rescale q f - b * f := by
  simp

/-- Iterated action of $\sigma_q^k$ on $f \in R\llparenthesis X\rrparenthesis$. -/
theorem apply_X_pow (q : Rˣ) (k : ℕ) (f : R⸨X⸩) :
    apply q (OreExtension.X ^ k) f = TauCeti.LaurentSeries.rescale (q ^ k) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', apply_mul, apply_X, ih, pow_succ', map_mul, AlgEquiv.mul_apply]

/-- Action of a general $q$-difference operator via its left coefficients:
$L(f) = \sum_k a_k \sigma_q^k(f)$. -/
theorem apply_eq_sum_support (q : Rˣ) (L : LaurentOp R q) (f : R⸨X⸩) :
    apply q L f =
      ∑ k ∈ L.toFinsupp.support, L.coeff k * TauCeti.LaurentSeries.rescale (q ^ k) f := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq L]
  rw [apply_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, apply_mul, apply_C, apply_X_pow]

/-- Canonical $q$-difference action on formal power series `R⟦X⟧` via `PowerSeries.rescaleAlgHom`.
-/
noncomputable def applyPowerSeries (q : R) (L : PowerSeriesOp R q) (f : R⟦X⟧) : R⟦X⟧ :=
  (OreExtension.lift
    ({ toFun := LinearMap.mulLeft R
       map_one' := LinearMap.mulLeft_one R R⟦X⟧
       map_mul' := LinearMap.mulLeft_mul R R⟦X⟧
       map_zero' := LinearMap.mulLeft_zero_eq_zero R R⟦X⟧
       map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _ } :
        R⟦X⟧ →+* Module.End R R⟦X⟧)
    ({ toFun := fun g ↦ PowerSeries.rescaleAlgHom (R := R) q g
       map_add' := fun g h ↦ map_add _ g h
       map_smul' := fun c g ↦ map_smul _ c g } :
        Module.End R R⟦X⟧)
    (fun a ↦ LinearMap.ext fun b ↦ by
      simp only [mul_apply_eq_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, SigmaDerivation.coe_zero,
        Pi.zero_apply, map_zero, add_zero, map_mul]) L) f

@[simp]
theorem applyPowerSeries_C (q : R) (a f : R⟦X⟧) :
    applyPowerSeries q (OreExtension.C a) f = a * f := by
  rw [applyPowerSeries, OreExtension.lift_C]
  rfl

@[simp]
theorem applyPowerSeries_X (q : R) (f : R⟦X⟧) :
    applyPowerSeries q OreExtension.X f = PowerSeries.rescale q f := by
  rw [applyPowerSeries, OreExtension.lift_X]
  change MvPowerSeries.rescaleAlgHom (fun _ : Unit ↦ q) f = _
  rw [MvPowerSeries.rescaleAlgHom_apply, ← PowerSeries.rescale_eq]

@[simp]
theorem applyPowerSeries_mul (q : R) (L₁ L₂ : PowerSeriesOp R q) (f : R⟦X⟧) :
    applyPowerSeries q (L₁ * L₂) f = applyPowerSeries q L₁ (applyPowerSeries q L₂ f) := by
  rw [applyPowerSeries, map_mul, mul_apply_eq_comp]
  rfl

@[simp]
theorem applyPowerSeries_add (q : R) (L₁ L₂ : PowerSeriesOp R q) (f : R⟦X⟧) :
    applyPowerSeries q (L₁ + L₂) f = applyPowerSeries q L₁ f + applyPowerSeries q L₂ f := by
  rw [applyPowerSeries, map_add]
  rfl

@[simp]
theorem applyPowerSeries_sub (q : R) (L₁ L₂ : PowerSeriesOp R q) (f : R⟦X⟧) :
    applyPowerSeries q (L₁ - L₂) f = applyPowerSeries q L₁ f - applyPowerSeries q L₂ f := by
  rw [applyPowerSeries, map_sub]
  rfl

/-- Compatibility between power-series operator action and Laurent-series operator action. -/
theorem coe_applyPowerSeries (q : Rˣ) (L : PowerSeriesOp R (q : R)) (f : R⟦X⟧) :
    (applyPowerSeries (q : R) L f : R⸨X⸩) =
      apply q (powerSeriesOpToLaurentOp R q L) (f : R⸨X⸩) := by
  induction L using OreExtension.induction_on_mul generalizing f with
  | C a =>
    rw [applyPowerSeries_C, PowerSeries.coe_mul, powerSeriesOpToLaurentOp_C, apply_C]
  | X =>
    rw [applyPowerSeries_X, powerSeriesOpToLaurentOp_X, apply_X,
      TauCeti.LaurentSeries.rescale_coe]
  | add L₁ L₂ ih₁ ih₂ =>
    rw [applyPowerSeries_add, PowerSeries.coe_add, map_add, apply_add, ih₁, ih₂]
  | mul L₁ L₂ ih₁ ih₂ =>
    rw [applyPowerSeries_mul, map_mul, apply_mul, ih₁, ih₂]

/-- Moving a monomial $x^r$ ($r \in \mathbb{Z}$) past an order-$1$ $q$-difference factor in
$(R\llparenthesis X\rrparenthesis)[\sigma_q]$ rescales the leading coefficient by $q^{-r}$:
$x^r (a \sigma_q - b) = (q^{-r} a \sigma_q - b) x^r$. -/
theorem C_single_mul_orderOne (q : Rˣ) (r : ℤ) (a b : R⸨X⸩) :
    (OreExtension.C (single r (1 : R)) : LaurentOp R q) *
        (OreExtension.C a * OreExtension.X - OreExtension.C b) =
      (OreExtension.C (((q⁻¹ ^ r : Rˣ) : R) • a) * OreExtension.X - OreExtension.C b) *
        OreExtension.C (single r (1 : R)) := by
  have hX : (OreExtension.X : LaurentOp R q) * OreExtension.C (single r (1 : R)) =
      OreExtension.C (single r ((q ^ r : Rˣ) : R)) * OreExtension.X := by
    rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    change OreExtension.C ((TauCeti.LaurentSeries.rescale q) (single r (1 : R))) *
        OreExtension.X = _
    rw [TauCeti.LaurentSeries.rescale_single, mul_one]
  have hsingle : single r ((q ^ r : Rˣ) : R) =
      algebraMap R R⸨X⸩ ((q ^ r : Rˣ) : R) * single r (1 : R) := by
    ext m
    rw [TauCeti.LaurentSeries.coeff_algebraMap_mul]
    simp [HahnSeries.coeff_single]
  have ha : single r (1 : R) * a =
      (((q⁻¹ ^ r : Rˣ) : R) • a) * single r ((q ^ r : Rˣ) : R) := by
    calc single r (1 : R) * a
        = (algebraMap R R⸨X⸩ 1 * a) * single r (1 : R) := by
          rw [(algebraMap R R⸨X⸩).map_one, one_mul, mul_comm]
      _ = (algebraMap R R⸨X⸩ (((q⁻¹ ^ r : Rˣ) : R) * ((q ^ r : Rˣ) : R)) * a) *
            single r (1 : R) := by
          rw [← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one]
      _ = (algebraMap R R⸨X⸩ ((q⁻¹ ^ r : Rˣ) : R) * a) *
            (algebraMap R R⸨X⸩ ((q ^ r : Rˣ) : R) * single r (1 : R)) := by
          rw [(algebraMap R R⸨X⸩).map_mul]; ring
      _ = (((q⁻¹ ^ r : Rˣ) : R) • a) * single r ((q ^ r : Rˣ) : R) := by
          rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul, hsingle]
  calc (OreExtension.C (single r (1 : R)) : LaurentOp R q) *
          (OreExtension.C a * OreExtension.X - OreExtension.C b)
      = (OreExtension.C (single r (1 : R)) * OreExtension.C a) * OreExtension.X -
          OreExtension.C (single r (1 : R)) * OreExtension.C b := by
        rw [mul_sub, mul_assoc]
    _ = OreExtension.C ((((q⁻¹ ^ r : Rˣ) : R) • a) * single r ((q ^ r : Rˣ) : R)) *
            OreExtension.X - OreExtension.C (single r (1 : R) * b) := by
        rw [← OreExtension.C_mul, ← OreExtension.C_mul, ha]
    _ = OreExtension.C (((q⁻¹ ^ r : Rˣ) : R) • a) *
            (OreExtension.C (single r ((q ^ r : Rˣ) : R)) * OreExtension.X) -
          OreExtension.C (b * single r (1 : R)) := by
        rw [OreExtension.C_mul, mul_assoc, mul_comm b]
    _ = (OreExtension.C (((q⁻¹ ^ r : Rˣ) : R) • a) * OreExtension.X - OreExtension.C b) *
          OreExtension.C (single r (1 : R)) := by
        rw [← hX, ← mul_assoc, OreExtension.C_mul, sub_mul]

/-- Moving $x^r$ past $(a \sigma_q + b)$ gives $(q^{-r} a \sigma_q + b) x^r$. -/
theorem C_single_mul_orderOne_add (q : Rˣ) (r : ℤ) (a b : R⸨X⸩) :
    (OreExtension.C (single r (1 : R)) : LaurentOp R q) *
        (OreExtension.C a * OreExtension.X + OreExtension.C b) =
      (OreExtension.C (((q⁻¹ ^ r : Rˣ) : R) • a) * OreExtension.X + OreExtension.C b) *
        OreExtension.C (single r (1 : R)) := by
  simpa [sub_neg_eq_add] using C_single_mul_orderOne q r a (-b)

end Action

/-! ### Classical Euler differential operators and $q$-Euler operators -/

section EulerAndQEuler

/-- The $q$-Euler operator $\delta_q = (q - 1)^{-1} (\sigma_q - 1)$ inside
$(K\llparenthesis X\rrparenthesis)[\sigma_q]$ for $q \ne 0, 1$. -/
noncomputable def qEulerOp {K : Type*} [Field K] (q : Kˣ) : LaurentOp K q :=
  ((q : K) - 1)⁻¹ • (OreExtension.X - 1)

/-- Explicit expression for `QDifference.qEulerOp` as $(q - 1)^{-1} (\sigma_q - 1)$. -/
theorem qEulerOp_def {K : Type*} [Field K] (q : Kˣ) :
    qEulerOp q = ((q : K) - 1)⁻¹ • (OreExtension.X - 1) :=
  rfl

/-- Coefficientwise action of $\delta_q$ on $f \in K\llparenthesis X\rrparenthesis$:
$(\delta_q f)(x) = \frac{f(q x) - f(x)}{q - 1}$. -/
@[simp]
theorem apply_qEulerOp {K : Type*} [Field K] (q : Kˣ) (f : K⸨X⸩) :
    apply q (qEulerOp q) f = ((q : K) - 1)⁻¹ • (TauCeti.LaurentSeries.rescale q f - f) := by
  simp [qEulerOp]

/-- The Euler derivation $\delta = x \frac{d}{dx}$ on formal Laurent series
$R\llparenthesis X\rrparenthesis$ packaged as a `TauCeti.SigmaDerivation (AlgHom.id R R⸨X⸩)`. -/
noncomputable def eulerSigmaDerivation (R : Type*) [CommRing R] :
    SigmaDerivation (AlgHom.id R R⸨X⸩) where
  toFun f := single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [@Algebra.smul_def R R⸨X⸩ _ _ _, @Algebra.smul_def R R⸨X⸩ _ _ _,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_smul,
      ← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    ring
  leibniz' a b := by
    change single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R (a * b) =
      (AlgHom.id R R⸨X⸩) a * (single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R b) +
        (single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R a) * b
    rw [_root_.LaurentSeries.derivative_mul, AlgHom.id_apply]
    ring
  map_one' := by
    have h1 : _root_.LaurentSeries.derivative R (1 : R⸨X⸩) = 0 := by
      ext n
      rw [_root_.LaurentSeries.derivative_apply, _root_.LaurentSeries.hasseDeriv_coeff,
        HahnSeries.coeff_zero, Ring.choose_one_right, HahnSeries.coeff_one]
      split_ifs with h
      · rw [h, zero_zsmul]
      · rw [smul_zero]
    change single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R (1 : R⸨X⸩) = 0
    rw [h1, mul_zero]

@[simp]
theorem eulerSigmaDerivation_apply {R : Type*} [CommRing R] (f : R⸨X⸩) :
    eulerSigmaDerivation R f = single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R f :=
  rfl

/-- The non-commutative ring $(R\llparenthesis X\rrparenthesis)[\delta]$ of Euler differential
operators with $\delta \cdot a = a \cdot \delta + \delta(a)$. -/
abbrev EulerDiffOp (R : Type*) [CommRing R] : Type _ :=
  OreExtension (AlgHom.id R R⸨X⸩) (eulerSigmaDerivation R)

/-- Canonical operator action of $(R\llparenthesis X\rrparenthesis)[\delta]$ on
$R\llparenthesis X\rrparenthesis$. -/
noncomputable def diffApply {R : Type*} [CommRing R] (L : EulerDiffOp R) (f : R⸨X⸩) : R⸨X⸩ :=
  (OreExtension.lift
    ({ toFun := LinearMap.mulLeft R
       map_one' := LinearMap.mulLeft_one R R⸨X⸩
       map_mul' := LinearMap.mulLeft_mul R R⸨X⸩
       map_zero' := LinearMap.mulLeft_zero_eq_zero R R⸨X⸩
       map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _ } :
        R⸨X⸩ →+* Module.End R R⸨X⸩)
    ({ toFun := fun g ↦ single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R g
       map_add' := fun g h ↦ by rw [map_add, mul_add]
       map_smul' := fun c g ↦ by simp only [RingHom.id_apply, map_smul, mul_smul_comm] } :
        Module.End R R⸨X⸩)
    (fun a ↦ LinearMap.ext fun b ↦ by
      simp only [mul_apply_eq_comp, LinearMap.add_apply, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.id_apply,
        eulerSigmaDerivation_apply, _root_.LaurentSeries.derivative_mul]
      ring) L) f

@[simp]
theorem diffApply_C {R : Type*} [CommRing R] (a f : R⸨X⸩) :
    diffApply (OreExtension.C a) f = a * f := by
  rw [diffApply, OreExtension.lift_C]
  rfl

@[simp]
theorem diffApply_X {R : Type*} [CommRing R] (f : R⸨X⸩) :
    diffApply (OreExtension.X : EulerDiffOp R) f =
      single (1 : ℤ) (1 : R) * _root_.LaurentSeries.derivative R f := by
  rw [diffApply, OreExtension.lift_X]
  rfl

@[simp]
theorem diffApply_one {R : Type*} [CommRing R] (f : R⸨X⸩) :
    diffApply (1 : EulerDiffOp R) f = f := by
  rw [diffApply, map_one]
  rfl

@[simp]
theorem diffApply_zero {R : Type*} [CommRing R] (f : R⸨X⸩) :
    diffApply (0 : EulerDiffOp R) f = 0 := by
  rw [diffApply, map_zero]
  rfl

@[simp]
theorem diffApply_add {R : Type*} [CommRing R] (L₁ L₂ : EulerDiffOp R) (f : R⸨X⸩) :
    diffApply (L₁ + L₂) f = diffApply L₁ f + diffApply L₂ f := by
  rw [diffApply, map_add]
  rfl

@[simp]
theorem diffApply_sub {R : Type*} [CommRing R] (L₁ L₂ : EulerDiffOp R) (f : R⸨X⸩) :
    diffApply (L₁ - L₂) f = diffApply L₁ f - diffApply L₂ f := by
  rw [diffApply, map_sub]
  rfl

@[simp]
theorem diffApply_mul {R : Type*} [CommRing R] (L₁ L₂ : EulerDiffOp R) (f : R⸨X⸩) :
    diffApply (L₁ * L₂) f = diffApply L₁ (diffApply L₂ f) := by
  rw [diffApply, map_mul, mul_apply_eq_comp]
  rfl

/-- Commutation relation in $(K\llparenthesis X\rrparenthesis)[\delta]$:
$(x \delta + 1) \cdot \frac{1}{2 x} = \frac{1}{2 x} \cdot (x \delta + 1 - x)$ in characteristic
zero. -/
theorem C_single_mul_eulerDeriv_sub {K : Type*} [Field K] [CharZero K] :
    (OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1 : EulerDiffOp K) *
        OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) =
      OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) *
        (OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X +
          OreExtension.C (1 - single (1 : ℤ) (1 : K))) := by
  have hderiv : (eulerSigmaDerivation K) (single (-1 : ℤ) ((2 : K)⁻¹)) =
      single (-1 : ℤ) (-((2 : K)⁻¹)) := by
    rw [eulerSigmaDerivation_apply]
    ext n
    rw [HahnSeries.coeff_single_mul, one_mul, _root_.LaurentSeries.derivative_apply,
      _root_.LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single, Ring.choose_one_right,
      zsmul_eq_mul, HahnSeries.coeff_single]
    by_cases hn : n = -1
    · subst hn; simp
    · simp [hn]
  have hXC : (OreExtension.X : EulerDiffOp K) * OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) =
      OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) * OreExtension.X +
        OreExtension.C (single (-1 : ℤ) (-((2 : K)⁻¹))) := by
    rw [OreExtension.X_mul_C, AlgHom.id_apply]
    change _ + OreExtension.C ((eulerSigmaDerivation K) (single (-1 : ℤ) ((2 : K)⁻¹))) = _
    rw [hderiv]
  calc (OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1 : EulerDiffOp K) *
          OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹))
      = OreExtension.C (single (1 : ℤ) (1 : K)) *
            (OreExtension.X * OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹))) +
          OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) := by
        rw [add_mul, one_mul, mul_assoc]
    _ = OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹)) *
          (OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X +
            OreExtension.C (1 - single (1 : ℤ) (1 : K))) := by
        rw [hXC, mul_add, ← mul_assoc, ← OreExtension.C_mul, ← OreExtension.C_mul,
          mul_add (OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹))),
          ← mul_assoc (OreExtension.C (single (-1 : ℤ) ((2 : K)⁻¹))),
          ← OreExtension.C_mul, ← OreExtension.C_mul,
          mul_comm (single (1 : ℤ) (1 : K)) (single (-1 : ℤ) ((2 : K)⁻¹)), add_assoc]
        congr 2
        rw [← map_add]
        congr 1
        ext n
        rw [mul_sub, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_sub,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.coeff_single,
          HahnSeries.coeff_single, HahnSeries.coeff_single]
        simp only [add_neg_cancel, neg_add_cancel]
        split_ifs <;> ring

end EulerAndQEuler

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Non-commutativity witness: for $q = 2$, $(2 : \mathbb{C}) \ne 1$ implies
$\sigma_2 X \ne X \sigma_2$ in `LaurentOp ℂ 2`. -/
theorem X_mul_C_single_one_ne :
    (OreExtension.X : LaurentOp ℂ (Units.mk0 2 (by norm_num))) *
        OreExtension.C (single (1 : ℤ) (1 : ℂ)) ≠
      OreExtension.C (single (1 : ℤ) (1 : ℂ)) * OreExtension.X := by
  intro h
  have h1 := congrArg (fun p : LaurentOp ℂ (Units.mk0 2 (by norm_num)) ↦ p.coeff 1) h
  rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at h1
  have hX : laurentRescaleAlgHom (Units.mk0 (2 : ℂ) (by norm_num)) (single (1 : ℤ) (1 : ℂ)) =
      single (1 : ℤ) (2 : ℂ) :=
    TauCeti.LaurentSeries.rescale_X (Units.mk0 (2 : ℂ) (by norm_num))
  rw [hX, ← pow_one (OreExtension.X : LaurentOp ℂ _), OreExtension.C_mul_X_pow_eq_monomial,
    OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
    OreExtension.coeff_monomial, ite_eq_left rfl, ite_eq_left rfl] at h1
  have h2 := congrArg (fun s : ℂ⸨X⸩ ↦ s.coeff 1) h1
  norm_num [HahnSeries.coeff_single] at h2

/-- Concrete operator action witness: applying $(x \sigma_2 + 1)$ to $1 + x$ yields
$1 + 2 x + 2 x^2$. -/
theorem apply_euler_op_witness :
    apply (Units.mk0 (2 : ℂ) (by norm_num))
      (OreExtension.C (single (1 : ℤ) (1 : ℂ)) * OreExtension.X + 1)
      (1 + single (1 : ℤ) (1 : ℂ)) =
      1 + single (1 : ℤ) (2 : ℂ) + single (2 : ℤ) (2 : ℂ) := by
  have hmap1 :
      TauCeti.LaurentSeries.rescale (Units.mk0 (2 : ℂ) (by norm_num)) (1 : ℂ⸨X⸩) = 1 :=
    map_one _
  rw [apply_add, apply_mul, apply_X, apply_C, apply_one, map_add, hmap1,
    TauCeti.LaurentSeries.rescale_X, mul_add, mul_one,
    HahnSeries.single_mul_single, one_mul, one_add_one_eq_two]
  ext n
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one]
  split_ifs <;> norm_num

end Witnesses

end QDifference

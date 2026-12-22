/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Algebra.Semiring.BourneQuotient

/-!
# Asymptotic `Θ`-Congruence Dioids and Power Series Absorption

This module equips univariate polynomial and formal power series semirings over idempotent
semirings with their coefficientwise absorption dioid structures, characterizes the Bourne
congruence on `R⟦X⟧` modulo principal monomial ideals `⟨X ^ w⟩` over arbitrary commutative
semirings, and constructs Golan's asymptotic `Θ`-congruence dioid `Asymptotics.ThetaDioid` on
nonnegative real sequences `ℕ → ℝ≥0` together with its invertible scale group, linear binomial
asymptotics, strict eventual dominance across scale powers, and the canonical semiring homomorphism
from polynomial sequences `ℕ → ℕ[X]` into `ThetaDioid⟦X⟧`, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.instIdemSemiring`, `Polynomial.instIdemCommSemiring`, `PowerSeries.instIdemSemiring`,
  `PowerSeries.instIdemCommSemiring`: scoped (in `IdemPowerSeries`) idempotent (commutative)
  semiring structures on `R[X]` and `R⟦X⟧` with coefficientwise absorption order.
* `PowerSeries.instIsSubtractiveSpanXPow`: subtractiveness of `⟨X ^ w⟩` in `R⟦X⟧` over any
  commutative semiring `R`.
* `Asymptotics.thetaRingCon`, `Asymptotics.ThetaDioid`, `Asymptotics.ThetaDioid.mk`: the `atTop`
  asymptotic `Θ`-congruence on `ℕ → ℝ≥0` and its quotient commutative dioid `ThetaDioid`.
* `Asymptotics.ThetaDioid.instIdemCommSemiringPoly`,
  `Asymptotics.ThetaDioid.instIdemCommSemiringPowerSeries`, `Asymptotics.ThetaDioid.scale`,
  `Asymptotics.ThetaDioid.scaleInv`, `Asymptotics.ThetaDioid.scaleUnit`,
  `Asymptotics.ThetaDioid.zpowScale`: canonical dioid instances on `ThetaDioid[X]` and
  `ThetaDioid⟦X⟧`, the invertible scale unit `[k ↦ k]_Θ`, and integer scale powers.
* `Asymptotics.ThetaDioid.polySeqHom`: coefficientwise unital semiring homomorphism
  `(ℕ → ℕ[X]) →+* ThetaDioid⟦X⟧`.

## Main results

* `Polynomial.le_iff_coeff`, `PowerSeries.le_iff_coeff`, `PowerSeries.C_mono`,
  `PowerSeries.C_le_C_iff`, `Polynomial.coe_le_coe_powerSeries_iff`: coefficientwise absorption
  order characterizations and order embeddings for `R[X]` and `R⟦X⟧`.
* `PowerSeries.mem_span_X_pow_iff`, `PowerSeries.bourneCon_span_X_pow_iff`,
  `PowerSeries.bourneQuotient_mk_span_X_pow_eq_iff`: exact truncation characterization of the
  Bourne congruence and Bourne quotient modulo `⟨X ^ w⟩` in `R⟦X⟧`.
* `Asymptotics.ThetaDioid.mk_eq_mk_iff`, `Asymptotics.ThetaDioid.mk_le_mk_iff`,
  `Asymptotics.ThetaDioid.exists_mul_eq_zero_ne_zero`: characterizations of equality and the
  absorption order on `ThetaDioid` via `=Θ[atTop]` and `=O[atTop]`, plus zero-divisor witnesses.
* `Asymptotics.ThetaDioid.mk_zpow`, `Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff`,
  `Asymptotics.ThetaDioid.scale_pow_le_scale_pow_iff`: strict order embedding `ℤ ↪ ThetaDioid`
  along integer scale powers.
* `Asymptotics.ThetaDioid.mk_choose_linear`,
  `Asymptotics.ThetaDioid.eventually_lt_of_mk_eq_scale_pow`,
  `Asymptotics.ThetaDioid.eventually_lt_nat_of_mk_eq_scale_pow`: linear binomial asymptotics
  `[k ↦ (a * k + b).choose r]_Θ = scale ^ r` (`1 ≤ a`) and eventual strict dominance for `a < b`.

## References

* J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, Dordrecht, 1999,
  pp. 95–97, ISBN 978-0-7923-5786-5, `doi:10.1007/978-94-015-9333-5`.
* M. Gondran and M. Minoux, *Graphs, Dioids and Semirings*, Operations Research/Computer Science
  Interfaces Series **41**, Springer, New York, 2008, Section 2.2,
  `doi:10.1007/978-0-387-75450-5`.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics **161**, American Mathematical Society, Providence, RI, 2015,
  ISBN 978-0-8218-5198-2, `doi:10.1090/gsm/161`.
* César Bautista-Ramos, *Unbounded log-concavity breaks in independence polynomials of
  spherically symmetric trees*, arXiv:2610.04172 (2026) (source licensed under CC BY 4.0).

## Tags

dioid, idempotent semiring, asymptotic equivalence, Bourne congruence, formal power series
-/

public section

open scoped Polynomial PowerSeries NNReal

/-! ### Idempotent polynomial and formal power series semirings -/

namespace IdemPowerSeries
end IdemPowerSeries

namespace Polynomial

section IdemSemiring

variable {R : Type*} [IdemSemiring R]

/-- Univariate polynomials over an idempotent semiring form an idempotent semiring under
coefficientwise absorption `p ≤ q ↔ p + q = q` (enable via `open scoped IdemPowerSeries`). -/
@[expose, instance_reducible]
noncomputable def instIdemSemiring : IdemSemiring R[X] :=
  { IdemSemiring.ofSemiring fun p ↦
      AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by rw [coeff_add, add_idem]) with }

end IdemSemiring

end Polynomial

scoped[IdemPowerSeries] attribute [instance] Polynomial.instIdemSemiring

namespace Polynomial

section IdemSemiringLemmas

variable {R : Type*} [IdemSemiring R]

open scoped IdemPowerSeries

/-- In `R[X]` over an idempotent semiring `R`, the canonical absorption order coincides with the
coefficientwise order (under `open scoped IdemPowerSeries`). -/
theorem le_iff_coeff {p q : R[X]} : p ≤ q ↔ ∀ n, p.coeff n ≤ q.coeff n := by
  rw [← add_eq_right_iff_le, ← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff]
  simp only [coeff_add, add_eq_right_iff_le]

end IdemSemiringLemmas

section IdemCommSemiring

variable {R : Type*} [IdemCommSemiring R]

open scoped IdemPowerSeries

/-- Univariate polynomials over an idempotent commutative semiring form an idempotent commutative
semiring (enable via `open scoped IdemPowerSeries`). -/
@[expose, instance_reducible]
noncomputable def instIdemCommSemiring : IdemCommSemiring R[X] where

end IdemCommSemiring

end Polynomial

scoped[IdemPowerSeries] attribute [instance] Polynomial.instIdemCommSemiring

namespace PowerSeries

section IdemSemiring

variable {R : Type*} [IdemSemiring R]

/-- Formal power series over an idempotent semiring form an idempotent semiring under
coefficientwise absorption `p ≤ q ↔ p + q = q` (enable via `open scoped IdemPowerSeries`). -/
@[expose, instance_reducible]
noncomputable def instIdemSemiring : IdemSemiring R⟦X⟧ :=
  { IdemSemiring.ofSemiring fun p ↦ PowerSeries.ext fun n ↦ by rw [map_add, add_idem] with }

end IdemSemiring

end PowerSeries

scoped[IdemPowerSeries] attribute [instance] PowerSeries.instIdemSemiring

namespace PowerSeries

section IdemSemiringLemmas

variable {R : Type*} [IdemSemiring R]

open scoped IdemPowerSeries

/-- In `R⟦X⟧` over an idempotent semiring `R`, the canonical absorption order coincides with the
coefficientwise order (under `open scoped IdemPowerSeries`). -/
theorem le_iff_coeff {p q : R⟦X⟧} : p ≤ q ↔ ∀ n, p.coeff n ≤ q.coeff n := by
  rw [← add_eq_right_iff_le, PowerSeries.ext_iff]
  simp only [map_add, add_eq_right_iff_le]

/-- Constant formal power series `PowerSeries.C` reflect and preserve the absorption order over an
idempotent semiring (under `open scoped IdemPowerSeries`). -/
theorem C_le_C_iff {a b : R} : (PowerSeries.C a : R⟦X⟧) ≤ PowerSeries.C b ↔ a ≤ b := by
  rw [le_iff_coeff]
  refine ⟨fun h ↦ by simpa using h 0, fun hab n ↦ ?_⟩
  rcases n with _ | n
  · simpa using hab
  · simp

/-- The constant formal power series embedding `PowerSeries.C : R →+* R⟦X⟧` is monotone over an
idempotent semiring (under `open scoped IdemPowerSeries`). -/
theorem C_mono : Monotone (PowerSeries.C : R →+* R⟦X⟧) :=
  fun _ _ hab ↦ C_le_C_iff.mpr hab

end IdemSemiringLemmas

section IdemCommSemiring

variable {R : Type*} [IdemCommSemiring R]

open scoped IdemPowerSeries

/-- Formal power series over an idempotent commutative semiring form an idempotent commutative
semiring (enable via `open scoped IdemPowerSeries`). -/
@[expose, instance_reducible]
noncomputable def instIdemCommSemiring : IdemCommSemiring R⟦X⟧ where

end IdemCommSemiring

end PowerSeries

scoped[IdemPowerSeries] attribute [simp] PowerSeries.C_le_C_iff
scoped[IdemPowerSeries] attribute [instance] PowerSeries.instIdemCommSemiring

namespace Polynomial

section PowerSeriesCoe

variable {R : Type*} [IdemSemiring R]

open scoped IdemPowerSeries

/-- The canonical inclusion `R[X] → R⟦X⟧` preserves and reflects the absorption order over an
idempotent semiring (under `open scoped IdemPowerSeries`). -/
theorem coe_le_coe_powerSeries_iff {p q : R[X]} : (p : R⟦X⟧) ≤ (q : R⟦X⟧) ↔ p ≤ q := by
  simp only [PowerSeries.le_iff_coeff, Polynomial.le_iff_coeff, Polynomial.coeff_coe]

end PowerSeriesCoe

end Polynomial

scoped[IdemPowerSeries] attribute [simp] Polynomial.coe_le_coe_powerSeries_iff

/-! ### Truncated Bourne congruence modulo `⟨X ^ w⟩` in `R⟦X⟧` -/

namespace PowerSeries

section BourneSpanXPow

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, a formal power series `p : R⟦X⟧` lies in the principal ideal
generated by `X ^ w` if and only if all coefficients of degree `< w` vanish. -/
theorem mem_span_X_pow_iff (w : ℕ) (p : R⟦X⟧) :
    p ∈ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ w} ↔ ∀ j < w, p.coeff j = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

/-- Over any commutative semiring `R`, the principal ideal `⟨X ^ w⟩ ⊆ R⟦X⟧` is subtractive without
requiring additive cancellation in `R`. -/
instance instIsSubtractiveSpanXPow (w : ℕ) :
    (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ w}).IsSubtractive where
  mem_of_add_mem {p q} hpq hq := by
    rw [mem_span_X_pow_iff] at hpq hq ⊢
    intro j hj
    have hsum := hpq j hj
    rw [map_add, hq j hj, add_zero] at hsum
    exact hsum

/-- Over any commutative semiring `R`, two formal power series `p, q : R⟦X⟧` are Bourne congruent
modulo `⟨X ^ w⟩` if and only if their coefficients agree in all degrees `< w`. -/
theorem bourneCon_span_X_pow_iff (w : ℕ) {p q : R⟦X⟧} :
    (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ w}).bourneCon p q ↔
      ∀ j < w, p.coeff j = q.coeff j := by
  rw [Ideal.bourneCon_rel_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hpq⟩ j hj
    have hu0 := (mem_span_X_pow_iff w u).mp hu j hj
    have hv0 := (mem_span_X_pow_iff w v).mp hv j hj
    have hcoeff : (p + u).coeff j = (q + v).coeff j := congrArg (PowerSeries.coeff j) hpq
    rwa [map_add, map_add, hu0, hv0, add_zero, add_zero] at hcoeff
  · intro h
    refine ⟨PowerSeries.X ^ w * PowerSeries.mk (fun i ↦ q.coeff (i + w)),
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      PowerSeries.X ^ w * PowerSeries.mk (fun i ↦ p.coeff (i + w)),
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
    ext j
    rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hj
    · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.sub_add_cancel hj, add_comm]
    · rw [add_zero, add_zero]
      exact h j (lt_of_not_ge hj)

/-- Over any commutative semiring `R`, two formal power series `p, q : R⟦X⟧` map to the same
element of the Bourne quotient modulo `⟨X ^ w⟩` if and only if their coefficients agree in all
degrees `< w`. -/
theorem bourneQuotient_mk_span_X_pow_eq_iff (w : ℕ) {p q : R⟦X⟧} :
    Ideal.BourneQuotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ w}) p =
      Ideal.BourneQuotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ w}) q ↔
        ∀ j < w, p.coeff j = q.coeff j := by
  rw [Ideal.BourneQuotient.mk_eq_mk_iff, bourneCon_span_X_pow_iff]

end BourneSpanXPow

end PowerSeries

/-! ### Asymptotic `Θ`-congruence and the commutative dioid `Asymptotics.ThetaDioid` -/

namespace Asymptotics

noncomputable section

/-- Left summand domination `(fun k ↦ (f k : ℝ)) =O[atTop] (fun k ↦ ((f + g) k : ℝ))` for
nonnegative sequences `f, g : ℕ → ℝ≥0`. -/
private lemma isBigO_add_self_right (f g : ℕ → ℝ≥0) :
    (fun k ↦ (f k : ℝ)) =O[Filter.atTop] (fun k ↦ ((f + g) k : ℝ)) := by
  refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [Pi.add_apply, NNReal.coe_add, one_mul,
    Real.norm_of_nonneg (f k).coe_nonneg,
    Real.norm_of_nonneg (add_nonneg (f k).coe_nonneg (g k).coe_nonneg)]
  exact le_add_of_nonneg_right (g k).coe_nonneg

/-- Right summand domination `(fun k ↦ (g k : ℝ)) =O[atTop] (fun k ↦ ((f + g) k : ℝ))` for
nonnegative sequences `f, g : ℕ → ℝ≥0`. -/
private lemma isBigO_add_self_left (f g : ℕ → ℝ≥0) :
    (fun k ↦ (g k : ℝ)) =O[Filter.atTop] (fun k ↦ ((f + g) k : ℝ)) := by
  rw [add_comm f g]
  exact isBigO_add_self_right g f

/-- For nonnegative sequences `f, g, h : ℕ → ℝ≥0`, `f + g =O[atTop] h` holds iff both
`f =O[atTop] h` and `g =O[atTop] h` hold. -/
private lemma add_isBigO_iff_nnreal {f g h : ℕ → ℝ≥0} :
    ((fun k ↦ ((f + g) k : ℝ)) =O[Filter.atTop] fun k ↦ (h k : ℝ)) ↔
      ((fun k ↦ (f k : ℝ)) =O[Filter.atTop] fun k ↦ (h k : ℝ)) ∧
        ((fun k ↦ (g k : ℝ)) =O[Filter.atTop] fun k ↦ (h k : ℝ)) :=
  ⟨fun H ↦ ⟨(isBigO_add_self_right f g).trans H, (isBigO_add_self_left f g).trans H⟩,
    fun ⟨hf, hg⟩ ↦ hf.add hg⟩

/-- Golan's asymptotic `Θ`-congruence on the commutative semiring `ℕ → ℝ≥0` of nonnegative real
sequences, relating `f` and `g` when `(fun k ↦ (f k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (g k : ℝ))`. -/
@[expose] def thetaRingCon : RingCon (ℕ → ℝ≥0) where
  r f g := (fun k ↦ (f k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (g k : ℝ))
  iseqv :=
    { refl _ := isTheta_rfl
      symm h := h.symm
      trans h₁ h₂ := h₁.trans h₂ }
  add' {f₁ g₁ f₂ g₂} h₁ h₂ := by
    have hle (p q : ℕ → ℝ≥0) :
        (fun k ↦ (p k : ℝ)) =O[Filter.atTop] (fun k ↦ ((p + q) k : ℝ)) := by
      refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
      simp only [Pi.add_apply, NNReal.coe_add, one_mul,
        Real.norm_of_nonneg (p k).coe_nonneg,
        Real.norm_of_nonneg (add_nonneg (p k).coe_nonneg (q k).coe_nonneg)]
      exact le_add_of_nonneg_right (q k).coe_nonneg
    exact ⟨(h₁.1.trans (hle g₁ g₂)).add (h₂.1.trans (add_comm g₁ g₂ ▸ hle g₂ g₁)),
      (h₁.2.trans (hle f₁ f₂)).add (h₂.2.trans (add_comm f₁ f₂ ▸ hle f₂ f₁))⟩
  mul' h₁ h₂ := h₁.mul h₂

/-- Underlying relation of `Asymptotics.thetaRingCon`. -/
theorem thetaRingCon_def :
    ⇑thetaRingCon =
      fun f g ↦ (fun k ↦ (f k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (g k : ℝ)) :=
  rfl

/-- Two nonnegative sequences `f, g : ℕ → ℝ≥0` are related by `thetaRingCon` iff they are `=Θ`
along `Filter.atTop` after coercion to `ℝ`. -/
@[simp, grind =]
theorem thetaRingCon_iff {f g : ℕ → ℝ≥0} :
    thetaRingCon f g ↔ (fun k ↦ (f k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (g k : ℝ)) :=
  Iff.rfl

/-- The asymptotic `Θ`-congruence dioid `(ℕ → ℝ≥0) / thetaRingCon`, forming an idempotent
commutative semiring whose canonical absorption partial order corresponds to `=O[Filter.atTop]`. -/
@[expose] def ThetaDioid : Type :=
  thetaRingCon.Quotient

namespace ThetaDioid

/-- Commutative semiring structure on `Asymptotics.ThetaDioid` inherited from
`thetaRingCon.Quotient`. -/
instance instCommSemiring : CommSemiring ThetaDioid :=
  inferInstanceAs (CommSemiring thetaRingCon.Quotient)

/-- Idempotent semiring structure on `Asymptotics.ThetaDioid`, where `[f]_Θ + [f]_Θ = [f]_Θ`
because `2 * f(k) =Θ f(k)`. -/
instance instIdemSemiring : IdemSemiring ThetaDioid :=
  { IdemSemiring.ofSemiring fun x ↦ by
      obtain ⟨f, rfl⟩ := thetaRingCon.mk'_surjective x
      change (Quotient.mk'' (f + f) : thetaRingCon.Quotient) = Quotient.mk'' f
      rw [Quotient.eq'']
      change (fun k ↦ ((f + f) k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (f k : ℝ))
      have h2 : (fun k ↦ ((f + f) k : ℝ)) = fun k ↦ (2 : ℝ) * (f k : ℝ) := by
        ext k
        simp [two_mul]
      rw [h2]
      exact (isTheta_const_mul_left (two_ne_zero' ℝ)).mpr isTheta_rfl with }

/-- Idempotent commutative semiring (commutative dioid) structure on `Asymptotics.ThetaDioid`. -/
instance instIdemCommSemiring : IdemCommSemiring ThetaDioid where

open scoped IdemPowerSeries in
/-- Univariate polynomials over `Asymptotics.ThetaDioid` form an idempotent commutative semiring. -/
noncomputable instance instIdemCommSemiringPoly : IdemCommSemiring ThetaDioid[X] :=
  inferInstance

open scoped IdemPowerSeries in
/-- Formal power series over `Asymptotics.ThetaDioid` form an idempotent commutative semiring. -/
noncomputable instance instIdemCommSemiringPowerSeries :
    IdemCommSemiring ThetaDioid⟦X⟧ :=
  inferInstance

/-- `Asymptotics.ThetaDioid` is nontrivial since the constant sequence `1` is not `=Θ[atTop]` to
`0`. -/
instance instNontrivial : Nontrivial ThetaDioid := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hq : (Quotient.mk'' (0 : ℕ → ℝ≥0) : thetaRingCon.Quotient) = Quotient.mk'' 1 := h
  have hθ : (fun _ : ℕ ↦ (0 : ℝ)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Quotient.eq''.mp hq
  rw [isTheta_const_const_iff] at hθ
  exact one_ne_zero (hθ.mp rfl)

/-- The canonical surjective semiring homomorphism `(ℕ → ℝ≥0) →+* ThetaDioid` sending a sequence
to its asymptotic `Θ`-equivalence class. -/
@[expose] def mk : (ℕ → ℝ≥0) →+* ThetaDioid :=
  thetaRingCon.mk'

/-- Definitional unfolding of `Asymptotics.ThetaDioid.mk` as `thetaRingCon.mk'`. -/
theorem mk_def : mk = thetaRingCon.mk' :=
  rfl

/-- The canonical projection `Asymptotics.ThetaDioid.mk` is surjective. -/
theorem mk_surjective : Function.Surjective mk :=
  thetaRingCon.mk'_surjective

/-- `RingHomSurjective` instance for `Asymptotics.ThetaDioid.mk`. -/
instance instRingHomSurjectiveMk : RingHomSurjective mk :=
  ⟨mk_surjective⟩

/-- Two sequences `f, g : ℕ → ℝ≥0` define equal classes in `ThetaDioid` iff they are `=Θ` along
`Filter.atTop`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f g : ℕ → ℝ≥0} :
    mk f = mk g ↔ (fun k ↦ (f k : ℝ)) =Θ[Filter.atTop] (fun k ↦ (g k : ℝ)) :=
  Quotient.eq''

/-- In `ThetaDioid`, `mk f ≤ mk g` holds in the canonical absorption partial order if and only if
`f` is big-`O` of `g` along `Filter.atTop`. -/
theorem mk_le_mk_iff {f g : ℕ → ℝ≥0} :
    mk f ≤ mk g ↔ (fun k ↦ (f k : ℝ)) =O[Filter.atTop] (fun k ↦ (g k : ℝ)) := by
  rw [← add_eq_right_iff_le, ← map_add, mk_eq_mk_iff, IsTheta, add_isBigO_iff_nnreal]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, isBigO_refl _ _⟩, isBigO_add_self_left f g⟩⟩

/-! ### Invertible asymptotic scale unit and integer scale powers -/

/-- The canonical linear asymptotic scale element `κ = [k ↦ k]_Θ` in `ThetaDioid`. -/
@[expose] def scale : ThetaDioid :=
  mk (fun k ↦ (k : ℝ≥0))

/-- Definitional unfolding of `Asymptotics.ThetaDioid.scale`. -/
theorem scale_def : scale = mk (fun k ↦ (k : ℝ≥0)) :=
  rfl

/-- The inverse asymptotic scale element `κ⁻¹ = [k ↦ k⁻¹]_Θ` in `ThetaDioid` (with `0⁻¹ = 0` in
`ℝ≥0`). -/
@[expose] def scaleInv : ThetaDioid :=
  mk (fun k ↦ (k : ℝ≥0)⁻¹)

/-- Definitional unfolding of `Asymptotics.ThetaDioid.scaleInv`. -/
theorem scaleInv_def : scaleInv = mk (fun k ↦ (k : ℝ≥0)⁻¹) :=
  rfl

@[simp]
theorem scale_mul_scaleInv : scale * scaleInv = 1 := by
  rw [scale_def, scaleInv_def, ← map_mul, ← map_one mk, mk_eq_mk_iff]
  refine Filter.EventuallyEq.isTheta ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  simp [hk0]

@[simp]
theorem scaleInv_mul_scale : scaleInv * scale = 1 := by
  rw [mul_comm, scale_mul_scaleInv]

/-- The linear scale `scale` bundled as an invertible unit in `ThetaDioidˣ` with inverse
`scaleInv`. -/
@[expose] def scaleUnit : ThetaDioidˣ where
  val := scale
  inv := scaleInv
  val_inv := scale_mul_scaleInv
  inv_val := scaleInv_mul_scale

@[simp]
theorem scaleUnit_val : (scaleUnit : ThetaDioid) = scale :=
  rfl

@[simp]
theorem scaleUnit_inv : (↑scaleUnit⁻¹ : ThetaDioid) = scaleInv :=
  rfl

/-- Integer powers `κ ^ z` of the asymptotic scale unit in `ThetaDioid`. -/
@[expose] def zpowScale (z : ℤ) : ThetaDioid :=
  ((scaleUnit ^ z : ThetaDioidˣ) : ThetaDioid)

/-- Definitional unfolding of `Asymptotics.ThetaDioid.zpowScale`. -/
theorem zpowScale_def (z : ℤ) :
    zpowScale z = ((scaleUnit ^ z : ThetaDioidˣ) : ThetaDioid) :=
  rfl

@[simp]
theorem zpowScale_zero : zpowScale 0 = 1 := by
  simp [zpowScale_def]

@[simp]
theorem zpowScale_one : zpowScale 1 = scale := by
  simp [zpowScale_def]

@[simp]
theorem zpowScale_neg_one : zpowScale (-1) = scaleInv := by
  simp [zpowScale_def]

@[simp]
theorem zpowScale_natCast (n : ℕ) : zpowScale (n : ℤ) = scale ^ n := by
  simp [zpowScale_def]

/-- Multiplication of integer scale powers adds their exponents. -/
theorem zpowScale_add (a b : ℤ) : zpowScale (a + b) = zpowScale a * zpowScale b := by
  rw [zpowScale_def, zpowScale_def, zpowScale_def, zpow_add, Units.val_mul]

/-- Subtraction of exponents in `zpowScale` factors through `zpowScale (-b)`. -/
theorem zpowScale_sub (a b : ℤ) : zpowScale (a - b) = zpowScale a * zpowScale (-b) := by
  rw [sub_eq_add_neg, zpowScale_add]

/-- Natural powers of `zpowScale a` multiply the integer exponent by `n`. -/
theorem zpowScale_pow (a : ℤ) (n : ℕ) : zpowScale a ^ n = zpowScale (n * a) := by
  rw [zpowScale_def, zpowScale_def, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    mul_comm]

/-- For every integer `z : ℤ`, the sequence `k ↦ (k : ℝ≥0) ^ z` represents `zpowScale z` in
`ThetaDioid`. -/
theorem mk_zpow (z : ℤ) : mk (fun k ↦ (k : ℝ≥0) ^ z) = zpowScale z := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, zpowScale_natCast]
    change mk ((fun k : ℕ ↦ (k : ℝ≥0)) ^ n) = scale ^ n
    rw [map_pow, scale_def]
  | negSucc n =>
    simp only [zpow_negSucc]
    have hpow : (fun k : ℕ ↦ ((k : ℝ≥0) ^ (n + 1))⁻¹) = (fun k : ℕ ↦ (k : ℝ≥0)⁻¹) ^ (n + 1) := by
      ext k
      simp [inv_pow]
    rw [hpow, map_pow, ← scaleInv_def, zpowScale_def, zpow_negSucc, ← inv_pow,
      Units.val_pow_eq_pow_val, scaleUnit_inv]

private lemma one_le_scale : (1 : ThetaDioid) ≤ scale := by
  rw [← map_one mk, scale_def, mk_le_mk_iff]
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simpa [Real.norm_of_nonneg hknonneg] using hk1

private lemma not_scale_le_one : ¬ (scale ≤ 1) := by
  rw [scale_def, ← map_one mk, mk_le_mk_iff, isBigO_iff]
  rintro ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨k, hk⟩ := exists_nat_gt (max C (N : ℝ))
  have hkN : N ≤ k := by
    have : (N : ℝ) < (k : ℝ) := (le_max_right C (N : ℝ)).trans_lt hk
    exact_mod_cast this.le
  have hkC : C < (k : ℝ) := (le_max_left C (N : ℝ)).trans_lt hk
  have hbound := hN k hkN
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simp only [Pi.one_apply, NNReal.coe_natCast, NNReal.coe_one,
    Real.norm_of_nonneg hknonneg, norm_one, mul_one] at hbound
  linarith

private lemma one_le_scale_pow_aux : ∀ n : ℕ, (1 : ThetaDioid) ≤ scale ^ n
  | 0 => by simp
  | n + 1 => by
    calc (1 : ThetaDioid)
        = 1 * 1 := (mul_one 1).symm
      _ ≤ scale ^ n * 1 := mul_left_mono (one_le_scale_pow_aux n)
      _ ≤ scale ^ n * scale := mul_right_mono one_le_scale
      _ = scale ^ (n + 1) := (pow_succ scale n).symm

/-- Integer powers of `scale` form a strict order embedding `ℤ ↪ ThetaDioid`:
`zpowScale a ≤ zpowScale b ↔ a ≤ b`. -/
@[simp, grind =]
theorem zpowScale_le_zpowScale_iff {a b : ℤ} : zpowScale a ≤ zpowScale b ↔ a ≤ b := by
  constructor
  · intro hab
    by_contra hba
    push Not at hba
    have hmul : zpowScale a * zpowScale (-b) ≤ zpowScale b * zpowScale (-b) :=
      mul_left_mono hab
    rw [← zpowScale_add, ← zpowScale_add, add_neg_cancel, zpowScale_zero] at hmul
    obtain ⟨m, hm⟩ : ∃ m : ℕ, a + -b = (m + 1 : ℕ) :=
      ⟨(a - b - 1).toNat, by omega⟩
    rw [hm, zpowScale_natCast, pow_succ] at hmul
    have hscale : scale ≤ 1 := by
      calc scale
          = 1 * scale := (one_mul scale).symm
        _ ≤ scale ^ m * scale := mul_left_mono (one_le_scale_pow_aux m)
        _ ≤ 1 := hmul
    exact not_scale_le_one hscale
  · intro hab
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    rw [hn, zpowScale_add, zpowScale_natCast]
    calc zpowScale a
        = zpowScale a * 1 := (mul_one _).symm
      _ ≤ zpowScale a * scale ^ n := mul_right_mono (one_le_scale_pow_aux n)

/-- Integer powers of `scale` are injective: `zpowScale a = zpowScale b ↔ a = b`. -/
@[simp, grind =]
theorem zpowScale_eq_zpowScale_iff {a b : ℤ} : zpowScale a = zpowScale b ↔ a = b := by
  rw [le_antisymm_iff, zpowScale_le_zpowScale_iff, zpowScale_le_zpowScale_iff, le_antisymm_iff]

/-- Adding two integer scale powers absorbs the smaller exponent into the larger. -/
theorem zpowScale_add_zpowScale_of_le {a b : ℤ} (hab : a ≤ b) :
    zpowScale a + zpowScale b = zpowScale b :=
  add_eq_right_iff_le.mpr (zpowScale_le_zpowScale_iff.mpr hab)

/-- Natural powers of `scale` preserve and reflect `≤`. -/
@[simp, grind =]
theorem scale_pow_le_scale_pow_iff {m n : ℕ} : scale ^ m ≤ scale ^ n ↔ m ≤ n := by
  rw [← zpowScale_natCast, ← zpowScale_natCast, zpowScale_le_zpowScale_iff, Int.ofNat_le]

/-- Natural powers of `scale` are injective. -/
@[simp, grind =]
theorem scale_pow_eq_scale_pow_iff {m n : ℕ} : scale ^ m = scale ^ n ↔ m = n := by
  rw [← zpowScale_natCast, ← zpowScale_natCast, zpowScale_eq_zpowScale_iff, Nat.cast_inj]

/-- Every natural power `scale ^ n` dominates `1` in `ThetaDioid`. -/
theorem one_le_scale_pow (n : ℕ) : (1 : ThetaDioid) ≤ scale ^ n :=
  one_le_scale_pow_aux n

/-! ### Linear binomial asymptotics and eventual strict dominance -/

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ (r n k : ℕ), 2 * r ≤ k → k ≤ n → k ^ r ≤ 2 ^ r * n.descFactorial r
  | 0, _, _, _, _ => by simp
  | r + 1, n, k, hkr, hkn => by
    rw [Nat.descFactorial_succ, pow_succ' k r, pow_succ' 2 r]
    have ih := pow_le_two_pow_mul_descFactorial r n k (by omega) hkn
    have hfac : k ≤ 2 * (n - r) := by omega
    calc k * k ^ r
        ≤ (2 * (n - r)) * (2 ^ r * n.descFactorial r) := Nat.mul_le_mul hfac ih
      _ = 2 * 2 ^ r * ((n - r) * n.descFactorial r) := by ring

/-- For `1 ≤ a` and arbitrary `b, r : ℕ`, the linear binomial sequence
`k ↦ ((a * k + b).choose r : ℝ≥0)` has asymptotic class `scale ^ r` in `ThetaDioid`. -/
theorem mk_choose_linear {a b r : ℕ} (ha : 1 ≤ a) :
    mk (fun k ↦ ((a * k + b).choose r : ℝ≥0)) = scale ^ r := by
  have hpow : scale ^ r = mk (fun k ↦ ((k ^ r : ℕ) : ℝ≥0)) := by
    rw [scale_def, ← map_pow]
    congr 1
    ext k
    simp
  rw [hpow, mk_eq_mk_iff]
  constructor
  · refine IsBigO.of_bound ((a + b) ^ r : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h1 : (a * k + b).choose r ≤ r.factorial * (a * k + b).choose r :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    have h2 : r.factorial * (a * k + b).choose r = (a * k + b).descFactorial r :=
      (Nat.descFactorial_eq_factorial_mul_choose (a * k + b) r).symm
    have h3 : (a * k + b).descFactorial r ≤ (a * k + b) ^ r := Nat.descFactorial_le_pow _ _
    have h4 : a * k + b ≤ (a + b) * k := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b hk) (a * k)
    have h5 : (a * k + b).choose r ≤ (a + b) ^ r * k ^ r := by
      calc (a * k + b).choose r
          ≤ (a * k + b) ^ r := h1.trans (h2.symm ▸ h3)
        _ ≤ ((a + b) * k) ^ r := Nat.pow_le_pow_left h4 r
        _ = (a + b) ^ r * k ^ r := mul_pow (a + b) k r
    simp only [NNReal.coe_natCast, Real.norm_natCast]
    exact_mod_cast h5
  · refine IsBigO.of_bound ((2 ^ r * r.factorial : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * r)] with k hk
    have hkn : k ≤ a * k + b :=
      (Nat.le_mul_of_pos_left k ha).trans (Nat.le_add_right _ b)
    have hlow : k ^ r ≤ (2 ^ r * r.factorial) * (a * k + b).choose r := by
      calc k ^ r
          ≤ 2 ^ r * (a * k + b).descFactorial r :=
            pow_le_two_pow_mul_descFactorial r (a * k + b) k hk hkn
        _ = (2 ^ r * r.factorial) * (a * k + b).choose r := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
    simp only [NNReal.coe_natCast, Real.norm_natCast]
    exact_mod_cast hlow

/-- If `f, g : ℕ → ℝ≥0` satisfy `mk f = scale ^ a` and `mk g = scale ^ b` with `a < b`, then
`f k < g k` holds for all sufficiently large `k`. -/
theorem eventually_lt_of_mk_eq_scale_pow {f g : ℕ → ℝ≥0} {a b : ℕ}
    (hf : mk f = scale ^ a) (hg : mk g = scale ^ b) (hab : a < b) :
    ∀ᶠ k in Filter.atTop, f k < g k := by
  have hfa : mk f = mk (fun k ↦ (k : ℝ≥0) ^ a) := by
    rw [hf, scale_def, ← map_pow]
    rfl
  have hgb : mk (fun k ↦ (k : ℝ≥0) ^ (a + 1)) ≤ mk g := by
    have hpow : mk (fun k ↦ (k : ℝ≥0) ^ (a + 1)) = scale ^ (a + 1) := by
      rw [scale_def, ← map_pow]
      rfl
    rw [hpow, hg, scale_pow_le_scale_pow_iff]
    exact hab
  obtain ⟨C₁, _hC₁pos, hC₁⟩ := (mk_eq_mk_iff.mp hfa).1.exists_pos
  obtain ⟨C₂, hC₂pos, hC₂⟩ := (mk_le_mk_iff.mp hgb).exists_pos
  rw [isBigOWith_iff] at hC₁ hC₂
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C₁ * C₂)
  filter_upwards [hC₁, hC₂, Filter.eventually_ge_atTop (max 1 K₀)] with k hk₁ hk₂ hk
  have hk1 : 1 ≤ k := (le_max_left 1 K₀).trans hk
  have hkK₀ : K₀ ≤ k := (le_max_right 1 K₀).trans hk
  have hkC : C₁ * C₂ < (k : ℝ) := hK₀.trans_le (by exact_mod_cast hkK₀)
  have hkpos : (0 : ℝ) < (k : ℝ) ^ a :=
    pow_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) a
  have hka_nn : (0 : ℝ) ≤ (k : ℝ) ^ a := pow_nonneg (Nat.cast_nonneg k) a
  have hka1_nn : (0 : ℝ) ≤ (k : ℝ) ^ (a + 1) := pow_nonneg (Nat.cast_nonneg k) (a + 1)
  simp only [NNReal.coe_pow, NNReal.coe_natCast,
    Real.norm_of_nonneg (f k).coe_nonneg, Real.norm_of_nonneg (g k).coe_nonneg,
    Real.norm_of_nonneg hka_nn, Real.norm_of_nonneg hka1_nn] at hk₁ hk₂
  have hmul : C₂ * (f k : ℝ) < C₂ * (g k : ℝ) := by
    calc C₂ * (f k : ℝ)
        ≤ C₂ * (C₁ * (k : ℝ) ^ a) := mul_le_mul_of_nonneg_left hk₁ hC₂pos.le
      _ = (C₁ * C₂) * (k : ℝ) ^ a := by ring
      _ < (k : ℝ) * (k : ℝ) ^ a := mul_lt_mul_of_pos_right hkC hkpos
      _ = (k : ℝ) ^ (a + 1) := (pow_succ' (k : ℝ) a).symm
      _ ≤ C₂ * (g k : ℝ) := hk₂
  exact_mod_cast lt_of_mul_lt_mul_left hmul hC₂pos.le

/-- Natural-valued specialization of `eventually_lt_of_mk_eq_scale_pow`: if `f, g : ℕ → ℕ` have
asymptotic classes `scale ^ a` and `scale ^ b` with `a < b`, then `f k < g k` eventually. -/
theorem eventually_lt_nat_of_mk_eq_scale_pow {f g : ℕ → ℕ} {a b : ℕ}
    (hf : mk (fun k ↦ (f k : ℝ≥0)) = scale ^ a)
    (hg : mk (fun k ↦ (g k : ℝ≥0)) = scale ^ b) (hab : a < b) :
    ∀ᶠ k in Filter.atTop, f k < g k := by
  refine (eventually_lt_of_mk_eq_scale_pow hf hg hab).mono fun k hk ↦ ?_
  exact_mod_cast hk

/-! ### Coefficientwise lift of polynomial sequences and zero-divisor witness -/

/-- The canonical unital semiring homomorphism `(ℕ → ℕ[X]) →+* ThetaDioid⟦X⟧` taking each
sequence of natural-coefficient polynomials `q` to the formal power series whose `j`-th
coefficient is `[k ↦ (q k).coeff j]_Θ`. -/
@[expose] def polySeqHom : (ℕ → ℕ[X]) →+* ThetaDioid⟦X⟧ where
  toFun q := PowerSeries.mk fun j ↦ mk fun k ↦ ((q k).coeff j : ℝ≥0)
  map_zero' := by
    ext j
    simp only [PowerSeries.coeff_mk, Pi.zero_apply, Polynomial.coeff_zero, Nat.cast_zero, map_zero]
    exact map_zero mk
  map_one' := by
    ext j
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [↓reduceIte, Pi.one_apply, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), Nat.cast_one]
      exact map_one mk
    · simp only [hj, ↓reduceIte, Pi.one_apply, Polynomial.coeff_one, Nat.cast_zero]
      exact map_zero mk
  map_add' p q := by
    ext j
    simp only [PowerSeries.coeff_mk, map_add, Pi.add_apply, Polynomial.coeff_add, Nat.cast_add]
    exact map_add mk (fun k ↦ ((p k).coeff j : ℝ≥0)) (fun k ↦ ((q k).coeff j : ℝ≥0))
  map_mul' p q := by
    ext j
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, Pi.mul_apply, Polynomial.coeff_mul, Nat.cast_sum,
      Nat.cast_mul]
    have hsum :
        (fun k ↦ ∑ x ∈ Finset.antidiagonal j, ((p k).coeff x.1 : ℝ≥0) * ((q k).coeff x.2 : ℝ≥0)) =
          ∑ x ∈ Finset.antidiagonal j,
            (fun k ↦ ((p k).coeff x.1 : ℝ≥0)) * (fun k ↦ ((q k).coeff x.2 : ℝ≥0)) := by
      ext k
      simp
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact map_mul mk _ _

/-- Definitional unfolding of `Asymptotics.ThetaDioid.polySeqHom`. -/
theorem polySeqHom_def (q : ℕ → ℕ[X]) :
    polySeqHom q = PowerSeries.mk fun j ↦ mk fun k ↦ ((q k).coeff j : ℝ≥0) :=
  rfl

@[simp, grind =]
theorem coeff_polySeqHom (q : ℕ → ℕ[X]) (j : ℕ) :
    (polySeqHom q).coeff j = mk (fun k ↦ ((q k).coeff j : ℝ≥0)) := by
  rw [polySeqHom_def, PowerSeries.coeff_mk]

/-- `polySeqHom` sends the constant sequence `k ↦ Polynomial.X` to `PowerSeries.X`. -/
@[simp]
theorem polySeqHom_const_X : polySeqHom (fun _ ↦ Polynomial.X) = PowerSeries.X := by
  ext j
  rw [coeff_polySeqHom, PowerSeries.coeff_X]
  rcases eq_or_ne j 1 with rfl | hj
  · simp only [↓reduceIte, Polynomial.coeff_X_one, Nat.cast_one]
    exact map_one mk
  · simp only [hj, ↓reduceIte, Polynomial.coeff_X, Nat.cast_zero]
    exact map_zero mk

/-- `polySeqHom` sends every nonzero constant natural-cast polynomial sequence `k ↦ (c : ℕ[X])`
(`c ≠ 0`) to `1 : ThetaDioid⟦X⟧`. -/
@[simp]
theorem polySeqHom_const_natCast (c : ℕ) (hc : c ≠ 0) :
    polySeqHom (fun _ ↦ (c : ℕ[X])) = 1 := by
  ext j
  rw [coeff_polySeqHom, PowerSeries.coeff_one]
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [↓reduceIte, Polynomial.coeff_natCast_ite]
    change mk (c : ℕ → ℝ≥0) = 1
    rw [map_natCast, natCast_eq_one hc]
  · simp only [hj, ↓reduceIte, Polynomial.coeff_natCast_ite, Nat.cast_zero]
    exact map_zero mk

/-- `polySeqHom` sends every nonzero constant polynomial sequence `k ↦ Polynomial.C c` (`c ≠ 0`)
to `1 : ThetaDioid⟦X⟧`. -/
theorem polySeqHom_const_C (c : ℕ) (hc : c ≠ 0) :
    polySeqHom (fun _ ↦ Polynomial.C c) = 1 := by
  simp [hc]

private lemma mk_ne_zero_of_frequently_one {f : ℕ → ℝ≥0}
    (hf : ∀ N : ℕ, ∃ k ≥ N, f k = 1) : mk f ≠ 0 := by
  intro h
  rw [← map_zero mk, mk_eq_mk_iff] at h
  simp only [Pi.zero_apply, NNReal.coe_zero, isTheta_zero_right] at h
  rw [Filter.EventuallyEq, Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  obtain ⟨k, hk, hfk⟩ := hf N
  have hk0 := hN k hk
  simp [hfk] at hk0

/-- Benchmark non-integrality witness: `Asymptotics.ThetaDioid` possesses nonzero zero divisors,
given by the parity indicator sequences of even and odd natural numbers. -/
theorem exists_mul_eq_zero_ne_zero :
    ∃ x y : ThetaDioid, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  let eEven : ℕ → ℝ≥0 := fun k ↦ if k % 2 = 0 then 1 else 0
  let eOdd : ℕ → ℝ≥0 := fun k ↦ if k % 2 = 0 then 0 else 1
  refine ⟨mk eEven, mk eOdd,
    mk_ne_zero_of_frequently_one fun N ↦ ⟨2 * N, by omega, by simp [eEven]⟩,
    mk_ne_zero_of_frequently_one fun N ↦ ⟨2 * N + 1, by omega, by simp [eOdd]⟩, ?_⟩
  rw [← map_mul]
  have hzero : eEven * eOdd = 0 := by
    ext k
    simp only [Pi.mul_apply, Pi.zero_apply, eEven, eOdd]
    split_ifs <;> simp
  rw [hzero, map_zero]

end ThetaDioid

end

end Asymptotics

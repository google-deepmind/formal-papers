module

public import PaperLib.RingTheory.Polynomial.TruncatedPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.Jet

/-!
# Power-Series Truncation and Hahn Series Embeddings

This module connects `PaperLib.TruncatedPolynomial R n` (`R[ε]/(ε^(n+1))`) to formal power
series, Hahn series, and finite-support Laurent group algebras:

1. **Power-series truncation quotient homomorphism**: bridges `TauCeti`'s canonical `R`-algebra
   homomorphism `PowerSeries.jet R (n + 1) : R⟦X⟧ →ₐ[R] TruncatedPolynomial R n` (with kernel
   `PowerSeries.ker_jet` and surjectivity `PowerSeries.jet_surjective`) to
   `PaperLib.TruncatedPolynomial`'s coordinate extraction `coeff`, nilpotent generator `eps`,
   truncation projections `truncMap`, and power-series `order`.
2. **Hahn series embeddings**: `PaperLib.TruncatedPolynomial.toHahnSeries` and
   `PaperLib.TruncatedPolynomial.toRealHahnSeries` embed `TruncatedPolynomial R n` and
   `TruncatedPolynomial ℝ n` `R`-linearly and injectively into `HahnSeries ℕ R` and
   `HahnSeries ℝ ℝ`; `PaperLib.TruncatedPolynomial.negExponentAlgEquiv` gives the finite-support
   order-reversing exponent-negation automorphism on `AddMonoidAlgebra R Γ` paired with the
   `R`-algebra embedding `PaperLib.TruncatedPolynomial.addMonoidAlgebraToHahnSeries` into
   `HahnSeries Γ R` (capturing the infinite element $\omega = \varepsilon^{-1}$).

## Main declarations

- `PaperLib.TruncatedPolynomial.coeff_jet`, `PaperLib.TruncatedPolynomial.coeff_jet_of_le`,
  `PaperLib.TruncatedPolynomial.jet_X_eq_eps`,
  `PaperLib.TruncatedPolynomial.jet_eq_zero_iff_le_order`,
  `PaperLib.TruncatedPolynomial.truncMap_comp_jet`.
- `PaperLib.TruncatedPolynomial.toHahnSeries`, `PaperLib.TruncatedPolynomial.coeff_toHahnSeries`,
  `PaperLib.TruncatedPolynomial.toHahnSeries_injective`.
- `PaperLib.TruncatedPolynomial.toRealHahnSeries`,
  `PaperLib.TruncatedPolynomial.coeff_toRealHahnSeries`,
  `PaperLib.TruncatedPolynomial.toRealHahnSeries_injective`.
- `PaperLib.TruncatedPolynomial.negExponentAlgEquiv`,
  `PaperLib.TruncatedPolynomial.coeff_negExponentAlgEquiv`,
  `PaperLib.TruncatedPolynomial.negExponentAlgEquiv_single`,
  `PaperLib.TruncatedPolynomial.addMonoidAlgebraToHahnSeries`,
  `PaperLib.TruncatedPolynomial.coeff_addMonoidAlgebraToHahnSeries`,
  `PaperLib.TruncatedPolynomial.addMonoidAlgebraToHahnSeries_single_mul_negExponent`,
  `PaperLib.TruncatedPolynomial.orderTop_addMonoidAlgebraToHahnSeries_negExponent`.

## References

* Marat S. Mukhametzhanov, *High Precision Differentiation Techniques for Data-Driven Solution
  of Nonlinear PDEs by Physics-Informed Neural Networks*, arXiv:2210.00518 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.TruncatedPolynomial

section PowerSeriesTruncation

open scoped Polynomial PowerSeries

/-- Extracting the `k`-th coefficient of `PowerSeries.jet R (n + 1) f` yields
`PowerSeries.coeff k f` for `k ≤ n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_jet {R : Type*} [CommRing R] {n : ℕ} (k : ℕ) (f : R⟦X⟧) :
    coeff k (PowerSeries.jet R (n + 1) f) = if k ≤ n then PowerSeries.coeff k f else 0 := by
  rw [PowerSeries.jet_apply, coeff_mk, PowerSeries.coeff_trunc]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, ite_eq_left (Nat.lt_succ_of_le hk), ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- For `k ≤ n`, `coeff k (PowerSeries.jet R (n + 1) f)` equals `PowerSeries.coeff k f`. -/
theorem coeff_jet_of_le {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) (f : R⟦X⟧) :
    coeff k (PowerSeries.jet R (n + 1) f) = PowerSeries.coeff k f := by
  rw [coeff_jet, ite_eq_left hk]

/-- `PowerSeries.jet R (n + 1)` sends the power-series indeterminate `X` to `eps R n`. -/
theorem jet_X_eq_eps (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.jet R (n + 1) PowerSeries.X = eps R n :=
  PowerSeries.jet_X

/-- A formal power series lies in the kernel of `PowerSeries.jet R N` if and only if its order is
at least `N`. -/
theorem jet_eq_zero_iff_le_order {R : Type*} [CommRing R] {N : ℕ} (f : R⟦X⟧) :
    PowerSeries.jet R N f = 0 ↔ (N : ℕ∞) ≤ f.order := by
  rw [PowerSeries.jet_eq_zero_iff, PowerSeries.X_pow_dvd_iff, PowerSeries.nat_le_order_iff]

/-- Truncation compatibility: composing `PowerSeries.jet R (n + 1)` with `truncMap h` for
`m ≤ n` gives `PowerSeries.jet R (m + 1)`. -/
@[simp]
theorem truncMap_comp_jet {R : Type*} [CommRing R] {m n : ℕ} (h : m ≤ n) :
    (truncMap (R := R) h).comp (PowerSeries.jet R (n + 1)) = PowerSeries.jet R (m + 1) := by
  ext1 f
  exact PowerSeries.algHomOfDvd_jet (Nat.succ_le_succ h) f

end PowerSeriesTruncation

section HahnEmbeddings

section NatHahn

open scoped Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Canonical injective `R`-linear embedding of `TruncatedPolynomial R n` into the `ℕ`-indexed
Hahn series ring `HahnSeries ℕ R`. -/
@[expose]
noncomputable def toHahnSeries : TruncatedPolynomial R n →ₗ[R] HahnSeries ℕ R :=
  ∑ i : Fin (n + 1), (HahnSeries.single.linearMap (i : ℕ)).comp (coeffHom (i : ℕ))

/-- Definitional characterization of `TruncatedPolynomial.toHahnSeries`. -/
theorem toHahnSeries_def :
    (toHahnSeries : TruncatedPolynomial R n →ₗ[R] HahnSeries ℕ R) =
      ∑ i : Fin (n + 1), (HahnSeries.single.linearMap (i : ℕ)).comp (coeffHom (i : ℕ)) :=
  rfl

/-- Evaluating `toHahnSeries x` at any degree `k : ℕ` recovers `coeff k x`. -/
@[simp, grind =]
theorem coeff_toHahnSeries (x : TruncatedPolynomial R n) (k : ℕ) :
    (toHahnSeries x).coeff k = coeff k x := by
  rw [toHahnSeries_def, LinearMap.sum_apply, HahnSeries.coeff_sum]
  simp only [LinearMap.comp_apply, HahnSeries.single.linearMap_apply, coeffHom_apply]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · exact HahnSeries.coeff_single_same k _
    · intro i _ hi
      exact HahnSeries.coeff_single_of_ne (fun h ↦ hi (Fin.ext h.symm))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [coeff_of_lt (by omega) x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact HahnSeries.coeff_single_of_ne (by omega)

/-- `toHahnSeries : TruncatedPolynomial R n →ₗ[R] HahnSeries ℕ R` is injective. -/
theorem toHahnSeries_injective : Function.Injective (toHahnSeries (R := R) (n := n)) := by
  intro x y hxy
  apply TruncatedPolynomial.ext
  intro k _
  rw [← coeff_toHahnSeries x k, ← coeff_toHahnSeries y k, hxy]

/-- For `d ≤ n`, `toHahnSeries` maps `eps R n ^ d` to the monomial `HahnSeries.single d 1`. -/
@[simp, grind =]
theorem toHahnSeries_eps_pow {d : ℕ} (hd : d ≤ n) :
    toHahnSeries (eps R n ^ d) = HahnSeries.single d (1 : R) := by
  ext k
  rw [coeff_toHahnSeries, coeff_eps_pow, HahnSeries.coeff_single]
  by_cases hk : k = d
  · subst hk
    rw [ite_eq_left ⟨rfl, hd⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h ↦ hk h.1), ite_eq_right hk]

/-- `toHahnSeries` sends `1` to `1 : HahnSeries ℕ R`. -/
@[simp]
theorem toHahnSeries_one : toHahnSeries (1 : TruncatedPolynomial R n) = 1 := by
  simpa using toHahnSeries_eps_pow (R := R) (n := n) (Nat.zero_le n)

/-- `toHahnSeries` sends scalars `AdjoinRoot.of _ r` to constant Hahn series `HahnSeries.C r`. -/
@[simp, grind =]
theorem toHahnSeries_of (r : R) :
    toHahnSeries (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (n + 1)) r) = HahnSeries.C r := by
  ext k
  rw [coeff_toHahnSeries, coeff_of, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hk : k = 0 <;> simp [hk]

end NatHahn

section RealHahn

open scoped Polynomial

variable {n : ℕ}

/-- Canonical injective `ℝ`-linear embedding of `TruncatedPolynomial ℝ n` into the real-exponent
Hahn series ring `HahnSeries ℝ ℝ`. -/
@[expose]
noncomputable def toRealHahnSeries : TruncatedPolynomial ℝ n →ₗ[ℝ] HahnSeries ℝ ℝ :=
  (HahnSeries.embDomainLinearMap (Nat.castOrderEmbedding : ℕ ↪o ℝ)).comp toHahnSeries

/-- Definitional characterization of `TruncatedPolynomial.toRealHahnSeries`. -/
theorem toRealHahnSeries_def :
    (toRealHahnSeries : TruncatedPolynomial ℝ n →ₗ[ℝ] HahnSeries ℝ ℝ) =
      (HahnSeries.embDomainLinearMap (Nat.castOrderEmbedding : ℕ ↪o ℝ)).comp toHahnSeries :=
  rfl

/-- At every natural-number exponent `(k : ℝ)`, `(toRealHahnSeries x).coeff (k : ℝ)` equals
`coeff k x`. -/
@[simp, grind =]
theorem coeff_toRealHahnSeries (x : TruncatedPolynomial ℝ n) (k : ℕ) :
    (toRealHahnSeries x).coeff (k : ℝ) = coeff k x := by
  rw [toRealHahnSeries_def, LinearMap.comp_apply, HahnSeries.embDomainLinearMap_apply]
  change (HahnSeries.embDomain (Nat.castOrderEmbedding : ℕ ↪o ℝ) (toHahnSeries x)).coeff
    ((Nat.castOrderEmbedding : ℕ ↪o ℝ) k) = coeff k x
  rw [HahnSeries.embDomain_coeff, coeff_toHahnSeries]

/-- Outside the range of `Nat.cast : ℕ → ℝ`, every coefficient of `toRealHahnSeries x`
vanishes. -/
theorem coeff_toRealHahnSeries_of_notMem_range (x : TruncatedPolynomial ℝ n) {r : ℝ}
    (hr : ∀ k : ℕ, (k : ℝ) ≠ r) : (toRealHahnSeries x).coeff r = 0 := by
  rw [toRealHahnSeries_def, LinearMap.comp_apply, HahnSeries.embDomainLinearMap_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨k, hk⟩
  exact hr k hk

/-- `toRealHahnSeries : TruncatedPolynomial ℝ n →ₗ[ℝ] HahnSeries ℝ ℝ` is injective. -/
theorem toRealHahnSeries_injective : Function.Injective (toRealHahnSeries (n := n)) := by
  intro x y hxy
  apply toHahnSeries_injective
  apply HahnSeries.embDomain_injective (f := (Nat.castOrderEmbedding : ℕ ↪o ℝ))
  simpa [toRealHahnSeries_def] using hxy

/-- For `0 < n`, `toRealHahnSeries` sends `eps ℝ n` to `HahnSeries.single (1 : ℝ) 1`. -/
@[simp]
theorem toRealHahnSeries_eps_of_pos (hn : 0 < n) :
    toRealHahnSeries (eps ℝ n) = HahnSeries.single (1 : ℝ) 1 := by
  ext r
  by_cases hr : ∃ k : ℕ, (k : ℝ) = r
  · obtain ⟨k, rfl⟩ := hr
    rw [coeff_toRealHahnSeries, coeff_eps, HahnSeries.coeff_single]
    by_cases hk : k = 1
    · subst hk
      rw [ite_eq_left ⟨rfl, hn⟩, Nat.cast_one, ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hk h.1), ite_eq_right (by exact_mod_cast hk)]
  · push Not at hr
    rw [coeff_toRealHahnSeries_of_notMem_range _ hr, HahnSeries.coeff_single_of_ne]
    intro h
    exact hr 1 (by simpa using h.symm)

end RealHahn

section NegExponent

/-- The order-reversing exponent-negation `R`-algebra automorphism on the finite-support group
algebra `AddMonoidAlgebra R Γ`, mapping `single g r` to `single (-g) r`. -/
@[expose]
noncomputable def negExponentAlgEquiv (R Γ : Type*) [CommSemiring R] [AddCommGroup Γ] :
    AddMonoidAlgebra R Γ ≃ₐ[R] AddMonoidAlgebra R Γ :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.neg Γ)

/-- Definitional characterization of `TruncatedPolynomial.negExponentAlgEquiv` via
`AddMonoidAlgebra.domCongr`. -/
theorem negExponentAlgEquiv_def (R Γ : Type*) [CommSemiring R] [AddCommGroup Γ] :
    negExponentAlgEquiv R Γ = AddMonoidAlgebra.domCongr R R (AddEquiv.neg Γ) :=
  rfl

/-- Applying `negExponentAlgEquiv R Γ` negates the exponent index in every coefficient. -/
@[simp, grind =]
theorem coeff_negExponentAlgEquiv {R Γ : Type*} [CommSemiring R] [AddCommGroup Γ]
    (x : AddMonoidAlgebra R Γ) (g : Γ) :
    (negExponentAlgEquiv R Γ x).coeff g = x.coeff (-g) := by
  rw [negExponentAlgEquiv_def, AddMonoidAlgebra.coeff_domCongr]
  rfl

/-- `negExponentAlgEquiv R Γ` maps `AddMonoidAlgebra.single g r` to
`AddMonoidAlgebra.single (-g) r`. -/
@[simp, grind =]
theorem negExponentAlgEquiv_single {R Γ : Type*} [CommSemiring R] [AddCommGroup Γ]
    (g : Γ) (r : R) :
    negExponentAlgEquiv R Γ (AddMonoidAlgebra.single g r) = AddMonoidAlgebra.single (-g) r := by
  rw [negExponentAlgEquiv_def, AddMonoidAlgebra.domCongr_single]
  rfl

/-- `negExponentAlgEquiv R Γ` is self-inverse. -/
@[simp]
theorem negExponentAlgEquiv_symm (R Γ : Type*) [CommSemiring R] [AddCommGroup Γ] :
    (negExponentAlgEquiv R Γ).symm = negExponentAlgEquiv R Γ := by
  ext1 x
  ext g
  simp [negExponentAlgEquiv_def]

/-- `negExponentAlgEquiv R Γ` is an involution. -/
theorem negExponentAlgEquiv_involutive (R Γ : Type*) [CommSemiring R] [AddCommGroup Γ] :
    Function.Involutive (negExponentAlgEquiv R Γ) := fun x ↦ by
  ext g
  simp

/-- Support membership under `negExponentAlgEquiv R Γ`: `g` lies in the support of the image iff
`-g` lies in the original support. -/
theorem mem_support_negExponentAlgEquiv {R Γ : Type*} [CommSemiring R] [AddCommGroup Γ]
    (x : AddMonoidAlgebra R Γ) (g : Γ) :
    g ∈ (negExponentAlgEquiv R Γ x).coeff.support ↔ -g ∈ x.coeff.support := by
  simp only [Finsupp.mem_support_iff, coeff_negExponentAlgEquiv]

/-- Exponent negation in an ordered commutative group is order-reversing:
`g₁ ≤ g₂` iff `-g₂ ≤ -g₁`. -/
theorem negExponentAlgEquiv_order_reversing {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ]
    [IsOrderedAddMonoid Γ] (g₁ g₂ : Γ) : g₁ ≤ g₂ ↔ -g₂ ≤ -g₁ :=
  neg_le_neg_iff.symm

/-- Canonical `R`-algebra embedding of the finite-support monoid algebra `AddMonoidAlgebra R Γ`
into `HahnSeries Γ R`. -/
@[expose]
noncomputable def addMonoidAlgebraToHahnSeries (R Γ : Type*) [CommSemiring R] [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] :
    AddMonoidAlgebra R Γ →ₐ[R] HahnSeries Γ R :=
  AddMonoidAlgebra.lift R (HahnSeries Γ R) Γ
    ({ toFun := fun g : Multiplicative Γ ↦ HahnSeries.single g.toAdd (1 : R)
       map_one' := by simp
       map_mul' := fun g h ↦ by simp [HahnSeries.single_mul_single] } :
      Multiplicative Γ →* HahnSeries Γ R)

/-- Definitional characterization of `TruncatedPolynomial.addMonoidAlgebraToHahnSeries` via
`AddMonoidAlgebra.lift`. -/
theorem addMonoidAlgebraToHahnSeries_def (R Γ : Type*) [CommSemiring R] [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] :
    addMonoidAlgebraToHahnSeries R Γ =
      AddMonoidAlgebra.lift R (HahnSeries Γ R) Γ
        ({ toFun := fun g : Multiplicative Γ ↦ HahnSeries.single g.toAdd (1 : R)
           map_one' := by simp
           map_mul' := fun g h ↦ by simp [HahnSeries.single_mul_single] } :
          Multiplicative Γ →* HahnSeries Γ R) :=
  rfl

/-- `addMonoidAlgebraToHahnSeries R Γ` sends `AddMonoidAlgebra.single g r` to
`HahnSeries.single g r`. -/
@[simp, grind =]
theorem addMonoidAlgebraToHahnSeries_single {R Γ : Type*} [CommSemiring R] [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] (g : Γ) (r : R) :
    addMonoidAlgebraToHahnSeries R Γ (AddMonoidAlgebra.single g r) = HahnSeries.single g r := by
  rw [addMonoidAlgebraToHahnSeries_def, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, ← HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_mul_single,
    zero_add, mul_one]

/-- Every coefficient of `addMonoidAlgebraToHahnSeries R Γ x` equals `x.coeff g`. -/
@[simp, grind =]
theorem coeff_addMonoidAlgebraToHahnSeries {R Γ : Type*} [CommSemiring R] [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] (x : AddMonoidAlgebra R Γ) (g : Γ) :
    (addMonoidAlgebraToHahnSeries R Γ x).coeff g = x.coeff g := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r => simp [HahnSeries.coeff_single, Finsupp.single_apply]

/-- `addMonoidAlgebraToHahnSeries R Γ` is injective. -/
theorem addMonoidAlgebraToHahnSeries_injective (R Γ : Type*) [CommSemiring R] [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] :
    Function.Injective (addMonoidAlgebraToHahnSeries R Γ) := by
  intro x y hxy
  ext g
  rw [← coeff_addMonoidAlgebraToHahnSeries x g, ← coeff_addMonoidAlgebraToHahnSeries y g, hxy]

/-- Capturing $\omega = \varepsilon^{-1}$: in `HahnSeries Γ R`, the image of
`AddMonoidAlgebra.single g 1` and its exponent-negation image under `negExponentAlgEquiv R Γ`
multiply to `1`. -/
theorem addMonoidAlgebraToHahnSeries_single_mul_negExponent {R Γ : Type*} [CommSemiring R]
    [AddCommGroup Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ] (g : Γ) :
    addMonoidAlgebraToHahnSeries R Γ (AddMonoidAlgebra.single g (1 : R)) *
      addMonoidAlgebraToHahnSeries R Γ
        (negExponentAlgEquiv R Γ (AddMonoidAlgebra.single g (1 : R))) = 1 := by
  simp [HahnSeries.single_mul_single]

/-- For a nonzero element `x : AddMonoidAlgebra R Γ` with top exponent `g` in its support,
applying `negExponentAlgEquiv R Γ` and embedding into `HahnSeries Γ R` yields `orderTop = -g`. -/
theorem orderTop_addMonoidAlgebraToHahnSeries_negExponent {R Γ : Type*} [CommSemiring R]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {x : AddMonoidAlgebra R Γ} {g : Γ} (hg : g ∈ x.coeff.support)
    (hmax : ∀ h ∈ x.coeff.support, h ≤ g) :
    (addMonoidAlgebraToHahnSeries R Γ (negExponentAlgEquiv R Γ x)).orderTop =
      ((-g : Γ) : WithTop Γ) := by
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support, coeff_addMonoidAlgebraToHahnSeries, coeff_negExponentAlgEquiv,
      neg_neg]
    exact Finsupp.mem_support_iff.mp hg
  · intro g' hg'
    rw [HahnSeries.mem_support, coeff_addMonoidAlgebraToHahnSeries,
      coeff_negExponentAlgEquiv] at hg'
    have hle : -g' ≤ g := hmax (-g') (Finsupp.mem_support_iff.mpr hg')
    exact neg_le.mp hle

end NegExponent

end HahnEmbeddings

end PaperLib.TruncatedPolynomial

module

public import Mathlib.NumberTheory.LSeries.HardyZ
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic

import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conrey
import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic

/-!
# Self-Dual Completed L-Functions, Central Vanishing Parity, and Generalized Hardy Z-Functions

This module develops self-duality for completed $L$-functions in the analytic normalization
(`TauCeti.LFunctions.AnalyticLFunctionData`), central iterated-derivative and vanishing-order
parity, and the generalized critical-line Hardy $Z$-function:

1. **Self-duality and total polar multiplicity**: exact (`PaperLib.LSeries.IsSelfDual`) and
   index-zero-insensitive (`PaperLib.LSeries.IsSelfDualOffZero`) self-duality, componentwise
   criteria, real-axis reality, total pole count (`PaperLib.LSeries.totalPolarOrder`), degree
   of `polarPolynomial`, and sharp criteria and witnesses for `riemannZetaData` and `dirichletData`.
2. **Root-number sign dichotomy and functional equations**: under self-duality and
   `HasFunctionalEquation`, $\varepsilon^2 = 1$ ($\varepsilon \in \{1, -1\}$),
   $\mathrm{ord}_{1-s}(d) = \mathrm{ord}_s(d)$, $P_d(1 - s) = (-1)^{\Omega(d)} P_d(s)$,
   $\Lambda(1 - s) = \varepsilon\,\Lambda(s)$ off poles, and globally
   $\Lambda_0(1 - s) = (-1)^{\Omega(d)}\varepsilon\,\Lambda_0(s)$ and
   $\overline{\Lambda_0(\overline{s})} = \Lambda_0(s)$.
3. **Iterated-derivative and central vanishing order parity**: for entire $F$ satisfying
   $F(1 - s) = c\,F(s)$, $F^{(k)}(1/2) = (-1)^k c\,F^{(k)}(1/2)$ and
   $(-1)^{\mathrm{ord}_{1/2} F} = c$
   when $F \not\equiv 0$; specialized to $\Lambda_0$, this forces central zeros when
   $(-1)^{\Omega(d)}\varepsilon = -1$ and equates odd/even central order with $\varepsilon = \mp 1$.
4. **Generalized critical-line phase and Hardy $Z$-function**: the branch-cut-free identity
   $\varepsilon\,\varepsilon^{-1/2} = \overline{\varepsilon^{-1/2}}$ for
   $\lVert\varepsilon\rVert = 1$,
   `PaperLib.LSeries.rootPhase` and `PaperLib.LSeries.hardyZ`, critical-line reality,
   modulus, zero-locus equivalence, continuity, agreement with `_root_.hardyZ` on `riemannZetaData`,
   specialization to primitive Dirichlet $L$-functions, and even/odd self-dual parity.

## Main definitions

- `PaperLib.LSeries.IsSelfDual`, `PaperLib.LSeries.IsSelfDualOffZero`: exact and
  index-zero-insensitive self-duality predicates for `AnalyticLFunctionData`.
- `PaperLib.LSeries.totalPolarOrder`: total polar multiplicity of a completed $L$-function card.
- `PaperLib.LSeries.rootPhase`: critical-line root-number phase $\varepsilon_d^{-1/2}$.
- `PaperLib.LSeries.hardyZ`: generalized critical-line Hardy $Z$-function of a completed
  $L$-function card.

## Main results

- `PaperLib.LSeries.dirichletData_isSelfDual_iff`,
  `PaperLib.LSeries.dirichletData_isSelfDualOffZero_iff`: sharp self-duality criteria for primitive
  Dirichlet $L$-function cards.
- `PaperLib.LSeries.rootNumber_eq_one_or_neg_one`,
  `PaperLib.LSeries.entireCompletion_one_sub`,
  `PaperLib.LSeries.neg_one_pow_analyticOrderNatAt_entireCompletion_half`,
  `PaperLib.LSeries.odd_analyticOrderNatAt_entireCompletion_half_iff`,
  `PaperLib.LSeries.even_analyticOrderNatAt_entireCompletion_half_iff`: root-number sign
  dichotomy, global reflection, and central vanishing order parity.
- `PaperLib.LSeries.mul_cpow_neg_half_eq_conj_of_norm_eq_one`,
  `PaperLib.LSeries.riemannZetaData_hardyZ`, `PaperLib.LSeries.abs_dirichletData_hardyZ`,
  `PaperLib.LSeries.dirichletData_hardyZ_eq_zero_iff`: unit-circle phase identity and critical-line
  properties of the generalized Hardy $Z$-function.
-/

public section

open Complex ComplexConjugate Filter Topology Polynomial

namespace PaperLib.LSeries

open TauCeti.LFunctions

/-! ### Self-duality predicates and componentwise characterizations -/

/-- A completed $L$-function card is **self-dual** if it equals its dual card $d^\vee$. -/
def IsSelfDual (d : AnalyticLFunctionData) : Prop := d.dual = d

/-- Definitional expansion of `PaperLib.LSeries.IsSelfDual`. -/
theorem isSelfDual_def (d : AnalyticLFunctionData) : IsSelfDual d = (d.dual = d) := (rfl)

/-- Equivalence characterization of `PaperLib.LSeries.IsSelfDual`. -/
@[simp, grind =]
theorem isSelfDual_iff (d : AnalyticLFunctionData) : IsSelfDual d ↔ d.dual = d := Iff.rfl

/-- Unpack `IsSelfDual` as the equality `d.dual = d`. -/
theorem IsSelfDual.dual_eq {d : AnalyticLFunctionData} (h : IsSelfDual d) : d.dual = d := h

/-- The dual card is self-dual if and only if the original card is self-dual. -/
@[grind =]
theorem isSelfDual_dual_iff (d : AnalyticLFunctionData) :
    IsSelfDual d.dual ↔ IsSelfDual d := by
  rw [isSelfDual_iff, isSelfDual_iff, AnalyticLFunctionData.dual_dual, eq_comm]

/-- A completed $L$-function card is **self-dual away from index zero** if `d.dual.EqOffZero d`. -/
def IsSelfDualOffZero (d : AnalyticLFunctionData) : Prop := d.dual.EqOffZero d

/-- Definitional expansion of `PaperLib.LSeries.IsSelfDualOffZero`. -/
theorem isSelfDualOffZero_def (d : AnalyticLFunctionData) :
    IsSelfDualOffZero d = d.dual.EqOffZero d := (rfl)

/-- Equivalence characterization of `PaperLib.LSeries.IsSelfDualOffZero`. -/
@[simp, grind =]
theorem isSelfDualOffZero_iff (d : AnalyticLFunctionData) :
    IsSelfDualOffZero d ↔ d.dual.EqOffZero d := Iff.rfl

/-- Exact self-duality implies self-duality away from index zero. -/
theorem IsSelfDual.isSelfDualOffZero {d : AnalyticLFunctionData} (h : IsSelfDual d) :
    IsSelfDualOffZero d := by rw [isSelfDualOffZero_iff, h.dual_eq]

/-- Self-duality away from index zero is invariant under `EqOffZero` comparison of cards. -/
theorem EqOffZero.isSelfDualOffZero_iff {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    IsSelfDualOffZero d ↔ IsSelfDualOffZero e :=
  ⟨fun hd ↦ h.dual.symm.trans (hd.trans h), fun he ↦ h.dual.trans (he.trans h.symm)⟩

/-- Exact self-duality is equivalent to `IsSelfDualOffZero` plus reality of `d.coeff 0`. -/
theorem isSelfDual_iff_isSelfDualOffZero_and_conj_coeff_zero (d : AnalyticLFunctionData) :
    IsSelfDual d ↔ IsSelfDualOffZero d ∧ conj (d.coeff 0) = d.coeff 0 := by
  rw [isSelfDual_iff, AnalyticLFunctionData.eq_iff_eqOffZero_and_coeff_zero,
    isSelfDualOffZero_iff, AnalyticLFunctionData.dual_coeff]

/-- Componentwise characterization of exact self-duality across all fields of a card. -/
theorem isSelfDual_iff_components (d : AnalyticLFunctionData) :
    IsSelfDual d ↔
      (∀ n, conj (d.coeff n) = d.coeff n) ∧ d.gammaR.map conj = d.gammaR ∧
        d.gammaC.map conj = d.gammaC ∧ conj d.rootNumber = d.rootNumber ∧
        (∀ s, conj (d.completed (conj s)) = d.completed s) ∧
        (∀ s, d.polarOrder (conj s) = d.polarOrder s) := by
  rw [isSelfDual_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, ?_, ?_, ?_, fun s ↦ ?_, fun s ↦ ?_⟩, ?_⟩
  · simpa using congrArg (fun e : AnalyticLFunctionData ↦ e.coeff n) h
  · simpa using congrArg AnalyticLFunctionData.gammaR h
  · simpa using congrArg AnalyticLFunctionData.gammaC h
  · simpa using congrArg AnalyticLFunctionData.rootNumber h
  · simpa [AnalyticLFunctionData.dual_completed_apply] using
      congrArg (fun e : AnalyticLFunctionData ↦ e.completed s) h
  · simpa using congrArg (fun e : AnalyticLFunctionData ↦ e.polarOrder s) h
  · rintro ⟨hc, hR, hC, hε, hΛ, hp⟩
    exact AnalyticLFunctionData.ext (funext fun n ↦ by simpa using hc n)
      (AnalyticLFunctionData.dual_conductor d) (by simpa using hR) (by simpa using hC)
      (by simpa using hε)
      (funext fun s ↦ by simpa [AnalyticLFunctionData.dual_completed_apply] using hΛ s)
      (Finsupp.ext fun s ↦ by simpa using hp s)

/-- Componentwise characterization of self-duality away from index zero. -/
theorem isSelfDualOffZero_iff_components (d : AnalyticLFunctionData) :
    IsSelfDualOffZero d ↔
      (∀ n, n ≠ 0 → conj (d.coeff n) = d.coeff n) ∧ d.gammaR.map conj = d.gammaR ∧
        d.gammaC.map conj = d.gammaC ∧ conj d.rootNumber = d.rootNumber ∧
        (∀ s, conj (d.completed (conj s)) = d.completed s) ∧
        (∀ s, d.polarOrder (conj s) = d.polarOrder s) := by
  rw [isSelfDualOffZero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hc, -, hR, hC, hε, hΛ, hp⟩
    exact ⟨fun n hn ↦ by simpa using hc n hn, by simpa using hR, by simpa using hC,
      by simpa using hε,
      fun s ↦ by simpa [AnalyticLFunctionData.dual_completed_apply] using congrFun hΛ s,
      fun s ↦ by simpa using DFunLike.congr_fun hp s⟩
  · rintro ⟨hc, hR, hC, hε, hΛ, hp⟩
    exact ⟨fun n hn ↦ by simpa using hc n hn, AnalyticLFunctionData.dual_conductor d,
      by simpa using hR, by simpa using hC, by simpa using hε,
      funext fun s ↦ by simpa [AnalyticLFunctionData.dual_completed_apply] using hΛ s,
      Finsupp.ext fun s ↦ by simpa using hp s⟩

section Projections

variable {d : AnalyticLFunctionData}

/-- The root number of a self-dual card is fixed by complex conjugation. -/
theorem IsSelfDualOffZero.conj_rootNumber (hsd : IsSelfDualOffZero d) :
    conj d.rootNumber = d.rootNumber :=
  ((isSelfDualOffZero_iff_components d).mp hsd).2.2.2.1

/-- The root number of a self-dual card has zero imaginary part. -/
theorem IsSelfDualOffZero.im_rootNumber (hsd : IsSelfDualOffZero d) : d.rootNumber.im = 0 :=
  Complex.conj_eq_iff_im.mp hsd.conj_rootNumber

/-- Schwarz reflection `conj (Λ (conj s)) = Λ s` for the completed function of a self-dual card. -/
theorem IsSelfDualOffZero.conj_completed_conj (hsd : IsSelfDualOffZero d) (s : ℂ) :
    conj (d.completed (conj s)) = d.completed s :=
  ((isSelfDualOffZero_iff_components d).mp hsd).2.2.2.2.1 s

/-- On the real axis, the completed function of a self-dual card is real-valued. -/
theorem IsSelfDualOffZero.im_completed_ofReal (hsd : IsSelfDualOffZero d) (σ : ℝ) :
    (d.completed σ).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using hsd.conj_completed_conj σ)

/-- Conjugation equivariance `γ (conj s) = conj (γ s)` for the gamma factor of a self-dual card. -/
theorem IsSelfDualOffZero.gammaFactor_conj (hsd : IsSelfDualOffZero d) (s : ℂ) :
    d.gammaFactor (conj s) = conj (d.gammaFactor s) := by
  have h : conj (d.gammaFactor (conj s)) = d.gammaFactor s := by
    rw [← AnalyticLFunctionData.gammaFactor_dual,
      AnalyticLFunctionData.EqOffZero.gammaFactor_eq hsd]
  simpa using congrArg conj h

/-- On the real axis, the archimedean gamma factor of a self-dual card is real-valued. -/
theorem IsSelfDualOffZero.im_gammaFactor_ofReal (hsd : IsSelfDualOffZero d) (σ : ℝ) :
    (d.gammaFactor σ).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (hsd.gammaFactor_conj σ).symm)

/-- The polar divisor of a self-dual card is invariant under complex conjugation. -/
theorem IsSelfDualOffZero.polarOrder_conj (hsd : IsSelfDualOffZero d) (s : ℂ) :
    d.polarOrder (conj s) = d.polarOrder s :=
  ((isSelfDualOffZero_iff_components d).mp hsd).2.2.2.2.2 s

end Projections

/-! ### Total polar multiplicity and the polar polynomial -/

/-- The **total polar multiplicity** $\Omega(d) = \sum_{p \in \mathbb{C}} \mathrm{ord}_p(d)$ of a
completed $L$-function card, counting recorded poles with multiplicity. -/
def totalPolarOrder (d : AnalyticLFunctionData) : ℕ := d.polarOrder.sum fun _ n ↦ n

/-- Definitional expansion of `PaperLib.LSeries.totalPolarOrder`. -/
theorem totalPolarOrder_def (d : AnalyticLFunctionData) :
    totalPolarOrder d = d.polarOrder.sum fun _ n ↦ n := (rfl)

/-- The total polar multiplicity vanishes if and only if the polar divisor is `0`. -/
@[simp]
theorem totalPolarOrder_eq_zero_iff (d : AnalyticLFunctionData) :
    totalPolarOrder d = 0 ↔ d.polarOrder = 0 := by
  rw [totalPolarOrder_def, Finsupp.sum, Finset.sum_eq_zero_iff]; simp [Finsupp.ext_iff]

/-- Passing to the dual card preserves the total polar multiplicity. -/
@[simp]
theorem totalPolarOrder_dual (d : AnalyticLFunctionData) :
    totalPolarOrder d.dual = totalPolarOrder d := by
  let e : ℂ ≃ ℂ := ⟨conj, conj, Complex.conj_conj, Complex.conj_conj⟩
  have hpol : d.dual.polarOrder = d.polarOrder.equivMapDomain e := by
    ext s; simp [e, Finsupp.equivMapDomain_apply]
  rw [totalPolarOrder_def, totalPolarOrder_def, hpol, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    (fun _ _ ↦ by simp [e, Finsupp.equivMapDomain_apply])
  · intro p hp; rw [Finsupp.mem_support_iff] at hp ⊢
    simpa [e, Finsupp.equivMapDomain_apply] using hp
  · intro q hq; refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    rw [Finsupp.mem_support_iff] at hq ⊢; simpa [e, Finsupp.equivMapDomain_apply] using hq

/-- The degree of `d.polarPolynomial` equals the total polar multiplicity `totalPolarOrder d`. -/
@[simp]
theorem natDegree_polarPolynomial_self_dual (d : AnalyticLFunctionData) :
    d.polarPolynomial.natDegree = totalPolarOrder d := by
  classical
  rw [AnalyticLFunctionData.polarPolynomial_def, totalPolarOrder_def, Finsupp.prod, Finsupp.sum,
    Polynomial.natDegree_prod_of_monic _ _ (fun p _ ↦ (monic_X_sub_C p).pow _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(monic_X_sub_C p).natDegree_pow, natDegree_X_sub_C, mul_one]

private theorem conj_polarPolynomial_eval_conj {d : AnalyticLFunctionData}
    (hsd : IsSelfDualOffZero d) (s : ℂ) :
    conj (d.polarPolynomial.eval (conj s)) = d.polarPolynomial.eval s := by
  classical
  rw [AnalyticLFunctionData.polarPolynomial_eval, AnalyticLFunctionData.polarPolynomial_eval,
    map_prod]
  refine Finset.prod_bij (fun p _ ↦ conj p) ?_
    (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h) ?_ (fun p _ ↦ by simp [hsd.polarOrder_conj])
  · intro p hp; rw [Finsupp.mem_support_iff] at hp ⊢; rwa [hsd.polarOrder_conj]
  · intro q hq; refine ⟨conj q, ?_, Complex.conj_conj q⟩
    rw [Finsupp.mem_support_iff] at hq ⊢; rwa [hsd.polarOrder_conj]

/-! ### Classical self-duality instances, sharp Dirichlet criteria, and witnesses -/

/-- `AnalyticLFunctionData` is a nontrivial type of completed $L$-function records. -/
scoped instance instNontrivialAnalyticLFunctionData : Nontrivial AnalyticLFunctionData := by
  refine ⟨⟨riemannZetaData, { riemannZetaData with rootNumber := -1 }, fun h ↦ ?_⟩⟩
  have hε := congrArg AnalyticLFunctionData.rootNumber h
  norm_num [riemannZetaData_rootNumber] at hε

/-- The Riemann zeta card is self-dual. -/
theorem riemannZetaData_isSelfDual : IsSelfDual riemannZetaData := riemannZetaData_dual

/-- The Riemann zeta card has total polar multiplicity `2` (simple poles at `0` and `1`). -/
@[simp]
theorem riemannZetaData_totalPolarOrder : totalPolarOrder riemannZetaData = 2 := by
  rw [totalPolarOrder_def, riemannZetaData_polarOrder,
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp

/-- A primitive Dirichlet card is self-dual away from index zero iff $\chi^{-1} = \chi$. -/
theorem dirichletData_isSelfDualOffZero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) : IsSelfDualOffZero (dirichletData χ hχ) ↔ χ⁻¹ = χ := by
  rw [isSelfDualOffZero_iff, dirichletData_dual]
  refine ⟨fun h ↦ MulChar.ext fun x ↦ ?_, fun hreal ↦ ?_⟩
  · let n : ℕ := (x : ZMod N).val + N
    have hn : n ≠ 0 := (Nat.add_pos_right _ (NeZero.pos N)).ne'
    have hcast : (n : ZMod N) = (x : ZMod N) := by simp [n]
    have hcoeff := h.coeff_eq n hn
    rwa [dirichletData_coeff_of_ne_zero _ _ hn, dirichletData_coeff_of_ne_zero _ _ hn,
      hcast] at hcoeff
  · rw [dirichletData_inv_of_inv_eq χ hχ hreal]

/-- A primitive Dirichlet character card is self-dual if and only if $\chi^{-1} = \chi$. -/
theorem dirichletData_isSelfDual_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) : IsSelfDual (dirichletData χ hχ) ↔ χ⁻¹ = χ := by
  rw [isSelfDual_iff_isSelfDualOffZero_and_conj_coeff_zero,
    dirichletData_isSelfDualOffZero_iff, dirichletData_coeff_zero, map_zero, and_iff_left rfl]

/-- A nonprincipal primitive Dirichlet character card has total polar multiplicity `0`. -/
theorem dirichletData_totalPolarOrder_of_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) : totalPolarOrder (dirichletData χ hχ) = 0 :=
  (totalPolarOrder_eq_zero_iff _).mpr
    (dirichletData_polarOrder_eq_zero χ hχ hne)

/-- Positive nonprincipal `[Nontrivial]` witness: `ZMod.χ₄` modulo `4` yields an entire,
nonprincipal, self-dual completed $L$-function card. -/
theorem exists_nontrivial_dirichletData_isSelfDual :
    ∃ χ : DirichletCharacter ℂ 4, ∃ hχ : χ.IsPrimitive,
      χ ≠ 1 ∧ IsSelfDual (dirichletData χ hχ) ∧ totalPolarOrder (dirichletData χ hχ) = 0 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have h1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have h13 : χ (1 : ℕ) ≠ χ (3 : ℕ) := by
    rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]; norm_num [h1, h3]
  have hχ : χ.IsPrimitive :=
    (DirichletCharacter.isPrimitive_def χ).mpr
      (DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three χ h13)
  have hne : χ ≠ 1 := fun h ↦ h13 <| by
    rw [h, MulChar.one_apply (by decide : IsUnit ((1 : ℕ) : ZMod 4)),
      MulChar.one_apply (by decide : IsUnit ((3 : ℕ) : ZMod 4))]
  refine ⟨χ, hχ, hne, ?_, dirichletData_totalPolarOrder_of_ne_one χ hχ hne⟩
  rw [dirichletData_isSelfDual_iff]; exact (ZMod.isQuadratic_χ₄.comp _).inv

/-- Negative `[Nontrivial]` witness: a primitive quartic Dirichlet character modulo `5` yields a
card that is neither self-dual nor self-dual away from index zero. -/
theorem exists_nontrivial_dirichletData_not_isSelfDualOffZero :
    ∃ χ : DirichletCharacter ℂ 5, ∃ hχ : χ.IsPrimitive,
      ¬ IsSelfDualOffZero (dirichletData χ hχ) ∧ ¬ IsSelfDual (dirichletData χ hχ) := by
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let χ : DirichletCharacter ℂ 5 := TauCeti.conreyCharacter 5 u
  have hu1 : u ≠ 1 := fun h ↦ by
    have hv : (u : ZMod 5) = 1 := congrArg Units.val h
    rw [ZMod.coe_unitOfCoprime] at hv; exact absurd hv (by decide)
  have huinv : u⁻¹ ≠ u := fun h ↦ by
    have hsq : ((u * u : (ZMod 5)ˣ) : ZMod 5) = 1 := congrArg Units.val (inv_eq_iff_mul_eq_one.mp h)
    rw [Units.val_mul, ZMod.coe_unitOfCoprime] at hsq; exact absurd hsq (by decide)
  have hne : χ ≠ 1 := fun h ↦
    hu1 ((TauCeti.conreyCharacter 5).injective (h.trans (map_one _).symm))
  have hχ : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    exact ((Nat.dvd_prime Nat.prime_five).mp χ.conductor_dvd_level).resolve_left
      (mt χ.eq_one_iff_conductor_eq_one.mpr hne)
  have hinv : χ⁻¹ ≠ χ := fun h ↦
    huinv ((TauCeti.conreyCharacter 5).injective ((map_inv _ u).trans h))
  exact ⟨χ, hχ, mt (dirichletData_isSelfDualOffZero_iff χ hχ).mp hinv,
    mt (dirichletData_isSelfDual_iff χ hχ).mp hinv⟩

/-- Separating witness: modifying only `coeff 0` of `riemannZetaData` to `I` produces a card that
is self-dual away from index zero (`IsSelfDualOffZero`) but not strictly self-dual (`IsSelfDual`).
-/
theorem exists_isSelfDualOffZero_not_isSelfDual :
    ∃ d : AnalyticLFunctionData, IsSelfDualOffZero d ∧ ¬ IsSelfDual d := by
  let d : AnalyticLFunctionData :=
    { riemannZetaData with coeff := Function.update riemannZetaData.coeff 0 I }
  have heq : d.EqOffZero riemannZetaData :=
    (AnalyticLFunctionData.eqOffZero_update_coeff_zero riemannZetaData I).symm
  refine ⟨d, (EqOffZero.isSelfDualOffZero_iff heq).mpr
    riemannZetaData_isSelfDual.isSelfDualOffZero, ?_⟩
  rw [isSelfDual_iff_isSelfDualOffZero_and_conj_coeff_zero]
  rintro ⟨-, h0⟩
  have hI : conj I = I := by simpa [d] using h0
  have him := congrArg Complex.im hI
  norm_num at him

/-! ### Root-number sign dichotomy and central functional equation -/

section SelfDualFunctionalEquation

variable {d : AnalyticLFunctionData}

/-- For a self-dual card satisfying the functional equation, the root number squares to `1`. -/
theorem rootNumber_sq_eq_one (hsd : IsSelfDualOffZero d) (hfe : d.HasFunctionalEquation) :
    d.rootNumber ^ 2 = 1 := by
  calc
    d.rootNumber ^ 2 = conj d.rootNumber * d.rootNumber := by rw [sq, hsd.conj_rootNumber]
    _ = (‖d.rootNumber‖ : ℂ) ^ 2 := Complex.conj_mul' d.rootNumber
    _ = 1 := by norm_num [hfe.norm_rootNumber]

/-- **Root-number sign dichotomy**: `d.rootNumber` is `1` or `-1` for a self-dual card with FE. -/
theorem rootNumber_eq_one_or_neg_one (hsd : IsSelfDualOffZero d) (hfe : d.HasFunctionalEquation) :
    d.rootNumber = 1 ∨ d.rootNumber = -1 :=
  sq_eq_one_iff.mp (rootNumber_sq_eq_one hsd hfe)

/-- For a self-dual card with a functional equation, `d.polarOrder (1 - s) = d.polarOrder s`. -/
theorem polarOrder_one_sub (hsd : IsSelfDualOffZero d) (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.polarOrder (1 - s) = d.polarOrder s := by
  have h := hfe.polarOrder_one_sub_conj (conj s)
  rwa [Complex.conj_conj, hsd.polarOrder_conj] at h

/-- Under `s ↦ 1 - s`, `d.polarPolynomial.eval` transforms with sign
`(-1) ^ totalPolarOrder d`. -/
theorem polarPolynomial_eval_one_sub (hsd : IsSelfDualOffZero d) (hfe : d.HasFunctionalEquation)
    (s : ℂ) :
    d.polarPolynomial.eval (1 - s) = (-1) ^ totalPolarOrder d * d.polarPolynomial.eval s := by
  classical
  have hsymm (p : ℂ) : d.polarOrder (1 - p) = d.polarOrder p := polarOrder_one_sub hsd hfe p
  have hfac (p : ℂ) : (1 - s - p) ^ d.polarOrder p =
      (-1 : ℂ) ^ d.polarOrder p * (s - (1 - p)) ^ d.polarOrder p := by
    rw [← mul_pow]; congr 1; ring
  rw [AnalyticLFunctionData.polarPolynomial_eval, AnalyticLFunctionData.polarPolynomial_eval]
  calc
    ∏ p ∈ d.polarOrder.support, (1 - s - p) ^ d.polarOrder p
        = (∏ p ∈ d.polarOrder.support, (-1 : ℂ) ^ d.polarOrder p) *
            ∏ p ∈ d.polarOrder.support, (s - (1 - p)) ^ d.polarOrder p := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun p _ ↦ hfac p
    _ = (-1 : ℂ) ^ totalPolarOrder d *
          ∏ q ∈ d.polarOrder.support, (s - q) ^ d.polarOrder q := by
      rw [Finset.prod_pow_eq_pow_sum, totalPolarOrder_def, Finsupp.sum]; congr 1
      refine Finset.prod_bij (fun p _ ↦ 1 - p) ?_ (fun _ _ _ _ h ↦ sub_right_injective h) ?_
        (fun p _ ↦ by rw [hsymm])
      · intro p hp; rw [Finsupp.mem_support_iff] at hp ⊢; rwa [hsymm]
      · intro q hq; refine ⟨1 - q, ?_, by ring⟩
        rw [Finsupp.mem_support_iff] at hq ⊢; rwa [hsymm]

/-- **Central functional equation off poles**: `Λ(1 - s) = ε · Λ(s)` when `d.polarOrder s = 0`. -/
theorem completed_one_sub (hsd : IsSelfDualOffZero d) (hfe : d.HasFunctionalEquation) {s : ℂ}
    (hs : d.polarOrder s = 0) : d.completed (1 - s) = d.rootNumber * d.completed s := by
  have hs1 : d.polarOrder (1 - s) = 0 := by rwa [polarOrder_one_sub hsd hfe]
  have hs1c : d.polarOrder (1 - conj (1 - s)) = 0 := by rwa [hfe.polarOrder_one_sub_conj]
  have heq := hfe.completed_eq (1 - s) hs1 hs1c
  rwa [sub_sub_cancel, AnalyticLFunctionData.EqOffZero.completed_eq hsd] at heq

/-- **Global functional equation of the entire completion**:
`Λ₀(1 - s) = (-1) ^ totalPolarOrder d * ε * Λ₀(s)` for every `s ∈ ℂ`. -/
theorem entireCompletion_one_sub (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - s) =
      (-1) ^ totalPolarOrder d * d.rootNumber * d.entireCompletion s := by
  let c : ℂ := (-1) ^ totalPolarOrder d * d.rootNumber
  have hc_sq : c * c = 1 := by
    calc
      c * c = ((-1 : ℂ) * (-1 : ℂ)) ^ totalPolarOrder d * (d.rootNumber ^ 2) := by
        dsimp [c]; rw [mul_pow, sq]; ring
      _ = 1 := by rw [rootNumber_sq_eq_one hsd hfe]; norm_num
  have hF : (fun z ↦ c * d.entireCompletion (1 - z)) = d.entireCompletion := by
    apply hM.entireCompletion_unique
    · exact continuous_const.mul
        (hM.differentiable_entireCompletion.continuous.comp (by fun_prop))
    · intro z hz
      have hz1 : d.polarOrder (1 - z) = 0 := by rwa [polarOrder_one_sub hsd hfe]
      rw [hM.entireCompletion_eq hz1, polarPolynomial_eval_one_sub hsd hfe z,
        completed_one_sub hsd hfe hz]
      calc
        c * (((-1 : ℂ) ^ totalPolarOrder d * d.polarPolynomial.eval z) *
            (d.rootNumber * d.completed z))
            = (c * c) * (d.polarPolynomial.eval z * d.completed z) := by dsimp [c]; ring
        _ = d.polarPolynomial.eval z * d.completed z := by rw [hc_sq, one_mul]
  simpa [c, sub_sub_cancel] using (congrFun hF (1 - s)).symm

/-- **Schwarz reflection of the entire completion**: `conj (Λ₀ (conj s)) = Λ₀ s` for all `s ∈ ℂ`. -/
theorem entireCompletion_conj (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (s : ℂ) : conj (d.entireCompletion (conj s)) = d.entireCompletion s := by
  have hF : (fun z ↦ conj (d.entireCompletion (conj z))) = d.entireCompletion := by
    apply hM.entireCompletion_unique
    · exact Complex.continuous_conj.comp
        (hM.differentiable_entireCompletion.continuous.comp Complex.continuous_conj)
    · intro z hz
      have hzc : d.polarOrder (conj z) = 0 := by rwa [hsd.polarOrder_conj]
      rw [hM.entireCompletion_eq hzc, map_mul, conj_polarPolynomial_eval_conj hsd,
        hsd.conj_completed_conj]
  exact congrFun hF s

/-- On the real axis, `d.entireCompletion` is real-valued for a self-dual card. -/
theorem im_entireCompletion_ofReal (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (σ : ℝ) : (d.entireCompletion σ).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using entireCompletion_conj hsd hM σ)

end SelfDualFunctionalEquation

/-! ### Iterated-derivative parity and central vanishing order parity -/

/-- Differentiating `z ↦ F (1 - z)` `k` times introduces the sign `(-1) ^ k` for entire `F`. -/
theorem iteratedDeriv_comp_one_sub {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∀ (k : ℕ) (s : ℂ),
      iteratedDeriv k (fun z ↦ F (1 - z)) s = (-1) ^ k * iteratedDeriv k F (1 - s)
  | 0, s => by simp
  | k + 1, s => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_comp_one_sub hF k)]
    have hk : Differentiable ℂ (iteratedDeriv k F) :=
      (hF.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp)
    have hd : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * iteratedDeriv k F (1 - w))
        ((-1 : ℂ) ^ k * (deriv (iteratedDeriv k F) (1 - s) * (-1))) s :=
      (((hk (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub (1 : ℂ)))).const_mul _
    rw [hd.deriv, ← iteratedDeriv_succ]; ring

/-- **Central iterated-derivative symmetry**: if entire `F : ℂ → ℂ` satisfies `F (1 - s) = c * F s`,
then `iteratedDeriv k F (1 / 2) = (-1) ^ k * c * iteratedDeriv k F (1 / 2)`. -/
theorem iteratedDeriv_half_of_one_sub_eq {F : ℂ → ℂ} {c : ℂ} (hF : Differentiable ℂ F)
    (hfe : ∀ s, F (1 - s) = c * F s) (k : ℕ) :
    iteratedDeriv k F (1 / 2) = (-1) ^ k * c * iteratedDeriv k F (1 / 2) := by
  have heq : iteratedDeriv k (fun z ↦ F (1 - z)) (1 / 2) =
      iteratedDeriv k (fun z ↦ c * F z) (1 / 2) := by rw [funext hfe]
  rw [iteratedDeriv_comp_one_sub hF k (1 / 2), iteratedDeriv_const_mul_field,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at heq
  calc
    iteratedDeriv k F (1 / 2)
        = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * iteratedDeriv k F (1 / 2)) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    _ = (-1 : ℂ) ^ k * c * iteratedDeriv k F (1 / 2) := by rw [heq, mul_assoc]

/-- Whenever `(-1) ^ k * c ≠ 1`, `iteratedDeriv k F (1 / 2) = 0` for entire `F` with
`F (1 - s) = c * F s`. -/
theorem iteratedDeriv_half_eq_zero_of_one_sub_eq {F : ℂ → ℂ} {c : ℂ} (hF : Differentiable ℂ F)
    (hfe : ∀ s, F (1 - s) = c * F s) {k : ℕ} (hc : (-1 : ℂ) ^ k * c ≠ 1) :
    iteratedDeriv k F (1 / 2) = 0 := by
  have h0 : (1 - (-1 : ℂ) ^ k * c) * iteratedDeriv k F (1 / 2) = 0 := by
    linear_combination iteratedDeriv_half_of_one_sub_eq hF hfe k
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc.symm)

/-- **General central vanishing order parity**: if entire `F : ℂ → ℂ` satisfies
`F (1 - s) = c * F s` and `analyticOrderAt F (1 / 2) ≠ ⊤`, then
`(-1) ^ analyticOrderNatAt F (1 / 2) = c`. -/
theorem neg_one_pow_analyticOrderNatAt_half_of_one_sub_eq {F : ℂ → ℂ} {c : ℂ}
    (hF : Differentiable ℂ F) (hfe : ∀ s, F (1 - s) = c * F s)
    (hnt : analyticOrderAt F (1 / 2) ≠ ⊤) :
    (-1 : ℂ) ^ analyticOrderNatAt F (1 / 2) = c := by
  set m := analyticOrderNatAt F (1 / 2)
  obtain ⟨g, hg_an, hg_ne, hFg⟩ := (hF.analyticAt (1 / 2)).analyticOrderAt_ne_top.mp hnt
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  have hcomp : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝 (1 / 2)) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ 1 - z) (1 / 2) := by fun_prop
    have ht := hc.tendsto; rwa [hhalf] at ht
  have hFg' : (fun z ↦ F (1 - z)) =ᶠ[𝓝 (1 / 2)] fun z ↦ (1 - z - 1 / 2) ^ m • g (1 - z) :=
    hFg.comp_tendsto hcomp
  have heq_ne : (fun z ↦ (-1 : ℂ) ^ m * g (1 - z)) =ᶠ[𝓝[≠] (1 / 2)] fun z ↦ c * g z := by
    filter_upwards [nhdsWithin_le_nhds hFg, nhdsWithin_le_nhds hFg', self_mem_nhdsWithin]
      with z hz1 hz2 hzne
    have hsub : 1 - z - (1 / 2 : ℂ) = (-1) * (z - 1 / 2) := by ring
    apply mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hzne))
    calc
      (z - 1 / 2) ^ m * ((-1 : ℂ) ^ m * g (1 - z))
          = (1 - z - 1 / 2) ^ m * g (1 - z) := by rw [hsub, mul_pow]; ring
      _ = F (1 - z) := by simpa only [smul_eq_mul] using hz2.symm
      _ = c * ((z - 1 / 2) ^ m * g z) := by rw [hfe z, hz1, smul_eq_mul]
      _ = (z - 1 / 2) ^ m * (c * g z) := by ring
  have hc1 : ContinuousAt (fun z : ℂ ↦ (-1 : ℂ) ^ m * g (1 - z)) (1 / 2) :=
    continuousAt_const.mul (hg_an.continuousAt.comp_of_eq (by fun_prop) hhalf)
  have hc2 : ContinuousAt (fun z : ℂ ↦ c * g z) (1 / 2) :=
    continuousAt_const.mul hg_an.continuousAt
  have heval : (-1 : ℂ) ^ m * g (1 - 1 / 2) = c * g (1 / 2) :=
    ((hc1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc2).mp heq_ne).eq_of_nhds
  rw [hhalf] at heval; exact mul_right_cancel₀ hg_ne heval

section CentralParity

variable {d : AnalyticLFunctionData}

/-- **Central iterated-derivative identity for the entire completion**:
`Λ₀^(k)(1 / 2) = (-1) ^ k * (-1) ^ totalPolarOrder d * ε * Λ₀^(k)(1 / 2)`. -/
theorem iteratedDeriv_entireCompletion_half (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (k : ℕ) :
    iteratedDeriv k d.entireCompletion (1 / 2) =
      (-1) ^ k * (-1) ^ totalPolarOrder d * d.rootNumber *
        iteratedDeriv k d.entireCompletion (1 / 2) := by
  simpa only [mul_assoc] using
    iteratedDeriv_half_of_one_sub_eq hM.differentiable_entireCompletion
      (entireCompletion_one_sub hsd hM hfe) k

/-- If `(-1) ^ k * (-1) ^ totalPolarOrder d * ε = -1`, then
`iteratedDeriv k d.entireCompletion (1 / 2) = 0`. -/
theorem iteratedDeriv_entireCompletion_half_eq_zero (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) {k : ℕ}
    (hsign : (-1 : ℂ) ^ k * (-1) ^ totalPolarOrder d * d.rootNumber = -1) :
    iteratedDeriv k d.entireCompletion (1 / 2) = 0 := by
  apply iteratedDeriv_half_eq_zero_of_one_sub_eq hM.differentiable_entireCompletion
    (entireCompletion_one_sub hsd hM hfe)
  rw [← mul_assoc, hsign]; norm_num

/-- **Forced central zero of the entire completion** when
`(-1) ^ totalPolarOrder d * d.rootNumber = -1`. -/
theorem entireCompletion_half_eq_zero (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hsign : (-1 : ℂ) ^ totalPolarOrder d * d.rootNumber = -1) :
    d.entireCompletion (1 / 2) = 0 := by
  simpa using iteratedDeriv_entireCompletion_half_eq_zero hsd hM hfe (k := 0) (by simpa)

/-- **Forced central zero of the completed function** when `d.polarOrder (1 / 2) = 0` and
`(-1) ^ totalPolarOrder d * d.rootNumber = -1`. -/
theorem completed_half_eq_zero (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hp : d.polarOrder (1 / 2) = 0)
    (hsign : (-1 : ℂ) ^ totalPolarOrder d * d.rootNumber = -1) : d.completed (1 / 2) = 0 := by
  have hz := entireCompletion_half_eq_zero hsd hM hfe hsign
  rw [hM.entireCompletion_eq hp] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mt (d.polarPolynomial_eval_eq_zero_iff (1 / 2)).mp (not_not.mpr hp))

/-- **Central vanishing order parity theorem**: when `analyticOrderAt d.entireCompletion (1/2) ≠ ⊤`,
`(-1) ^ analyticOrderNatAt d.entireCompletion (1 / 2) = (-1) ^ totalPolarOrder d * d.rootNumber`.
-/
theorem neg_one_pow_analyticOrderNatAt_entireCompletion_half (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hnt : analyticOrderAt d.entireCompletion (1 / 2) ≠ ⊤) :
    (-1 : ℂ) ^ analyticOrderNatAt d.entireCompletion (1 / 2) =
      (-1) ^ totalPolarOrder d * d.rootNumber :=
  neg_one_pow_analyticOrderNatAt_half_of_one_sub_eq hM.differentiable_entireCompletion
    (entireCompletion_one_sub hsd hM hfe) hnt

/-- For a pole-free (`d.polarOrder = 0`) self-dual card with `analyticOrderAt ... (1 / 2) ≠ ⊤`,
`(-1) ^ analyticOrderNatAt d.entireCompletion (1 / 2) = d.rootNumber`. -/
theorem neg_one_pow_analyticOrderNatAt_entireCompletion_half_of_polarOrder_eq_zero
    (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hp : d.polarOrder = 0)
    (hnt : analyticOrderAt d.entireCompletion (1 / 2) ≠ ⊤) :
    (-1 : ℂ) ^ analyticOrderNatAt d.entireCompletion (1 / 2) = d.rootNumber := by
  simpa [(totalPolarOrder_eq_zero_iff d).mpr hp] using
    neg_one_pow_analyticOrderNatAt_entireCompletion_half hsd hM hfe hnt

/-- **Odd central vanishing order characterization**: for a pole-free self-dual card with
non-identically-zero entire completion, the central order is odd iff `d.rootNumber = -1`. -/
theorem odd_analyticOrderNatAt_entireCompletion_half_iff (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (hp : d.polarOrder = 0)
    (hnt : analyticOrderAt d.entireCompletion (1 / 2) ≠ ⊤) :
    Odd (analyticOrderNatAt d.entireCompletion (1 / 2)) ↔ d.rootNumber = -1 := by
  have hpow :=
    neg_one_pow_analyticOrderNatAt_entireCompletion_half_of_polarOrder_eq_zero hsd hM hfe hp hnt
  refine ⟨fun hodd ↦ ?_, fun hε ↦ ?_⟩
  · rw [hodd.neg_one_pow] at hpow; exact hpow.symm
  · rw [hε] at hpow; by_contra hnot
    rw [(Nat.not_odd_iff_even.mp hnot).neg_one_pow] at hpow; norm_num at hpow

/-- **Even central vanishing order characterization**: for a pole-free self-dual card with
non-identically-zero entire completion, the central order is even iff `d.rootNumber = 1`. -/
theorem even_analyticOrderNatAt_entireCompletion_half_iff (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (hp : d.polarOrder = 0)
    (hnt : analyticOrderAt d.entireCompletion (1 / 2) ≠ ⊤) :
    Even (analyticOrderNatAt d.entireCompletion (1 / 2)) ↔ d.rootNumber = 1 := by
  rw [← Nat.not_odd_iff_even,
    odd_analyticOrderNatAt_entireCompletion_half_iff hsd hM hfe hp hnt]
  rcases rootNumber_eq_one_or_neg_one hsd hfe with h1 | h1 <;> norm_num [h1]

end CentralParity

/-- Concrete `[Nontrivial]` witness of a pole-free self-dual card with `rootNumber = -1`, simple
central zero (`analyticOrderNatAt = 1`), and forced vanishing at `1 / 2`. -/
theorem exists_isSelfDual_entire_rootNumber_neg_one_central_zero :
    ∃ d : AnalyticLFunctionData,
      IsSelfDual d ∧ d.HasMeromorphicContinuation ∧ d.HasFunctionalEquation ∧
        d.polarOrder = 0 ∧ d.rootNumber = -1 ∧
        analyticOrderAt d.entireCompletion (1 / 2) ≠ ⊤ ∧
        analyticOrderNatAt d.entireCompletion (1 / 2) = 1 ∧
        d.entireCompletion (1 / 2) = 0 ∧ d.completed (1 / 2) = 0 := by
  let d : AnalyticLFunctionData :=
    { coeff := fun n ↦ if n = 1 then 1 else 0
      conductor := 1, gammaR := {0}, gammaC := 0, rootNumber := -1
      completed := fun s ↦ s - 1 / 2, polarOrder := 0 }
  have hsd : IsSelfDual d := by
    rw [isSelfDual_iff_components]
    refine ⟨fun n ↦ ?_, by simp [d], by simp [d], by simp [d],
      fun s ↦ by simp [d, map_ofNat], fun _ ↦ by simp [d]⟩
    dsimp [d]; split_ifs <;> simp
  have hM : d.HasMeromorphicContinuation :=
    ⟨fun _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt,
      fun _ hp ↦ absurd rfl hp, fun _ _ ↦ analyticAt_id.sub analyticAt_const⟩
  have hfe : d.HasFunctionalEquation :=
    { norm_rootNumber := by simp [d]
      polarOrder_one_sub_conj := fun _ ↦ rfl
      completed_eq := fun s _ _ ↦ by
        simp only [d, AnalyticLFunctionData.dual_completed_apply, map_sub, map_one, map_div₀,
          map_ofNat, Complex.conj_conj]; ring }
  have hent : d.entireCompletion = fun s : ℂ ↦ (s - 1 / 2) ^ 1 := by
    symm; apply hM.entireCompletion_unique (by fun_prop)
    intro s _; simp [d, AnalyticLFunctionData.polarPolynomial_def]
  have hord : analyticOrderAt d.entireCompletion (1 / 2) = 1 := by
    rw [hent]; exact analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := (1 / 2 : ℂ)) (n := 1)
  have ht : totalPolarOrder d = 0 := (totalPolarOrder_eq_zero_iff d).mpr rfl
  have hsign : (-1 : ℂ) ^ totalPolarOrder d * d.rootNumber = -1 := by rw [ht]; norm_num [d]
  exact ⟨d, hsd, hM, hfe, rfl, rfl, by rw [hord]; exact ENat.one_ne_top,
    by rw [analyticOrderNatAt, hord]; rfl,
    entireCompletion_half_eq_zero hsd.isSelfDualOffZero hM hfe hsign,
    completed_half_eq_zero hsd.isSelfDualOffZero hM hfe rfl hsign⟩

/-! ### Generalized critical-line phase and Hardy Z-function -/

/-- **Branch-cut-free norm identity**: for unit-modulus `ε : ℂ`, `‖ε ^ (-(1 / 2 : ℂ))‖ = 1`. -/
theorem norm_cpow_neg_half_of_norm_eq_one {ε : ℂ} (hε : ‖ε‖ = 1) :
    ‖ε ^ (-(1 / 2 : ℂ))‖ = 1 := by
  have hexp : -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hexp, Complex.norm_cpow_real, hε, Real.one_rpow]

/-- **Branch-cut-free phase conjugation identity**: for every `ε : ℂ` with `‖ε‖ = 1` (including
`ε = -1`), `ε * (ε ^ (-(1 / 2 : ℂ))) = conj (ε ^ (-(1 / 2 : ℂ)))`. -/
theorem mul_cpow_neg_half_eq_conj_of_norm_eq_one {ε : ℂ} (hε : ‖ε‖ = 1) :
    ε * (ε ^ (-(1 / 2 : ℂ))) = conj (ε ^ (-(1 / 2 : ℂ))) := by
  set u : ℂ := ε ^ (-(1 / 2 : ℂ))
  have hnorm : ‖u‖ = 1 := norm_cpow_neg_half_of_norm_eq_one hε
  have hε0 : ε ≠ 0 := norm_ne_zero_iff.mp (hε.trans_ne one_ne_zero)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  apply mul_right_cancel₀ hu0
  calc
    (ε * u) * u = ε * ε⁻¹ := by rw [mul_assoc, Complex.cpow_neg_half_mul_self]
    _ = (‖u‖ : ℂ) ^ 2 := by rw [mul_inv_cancel₀ hε0]; norm_num [hnorm]
    _ = conj u * u := (Complex.conj_mul' u).symm

/-- At the branch-cut point `ε = -1`, `(-1) ^ (-(1 / 2 : ℂ)) = -I`. -/
theorem neg_one_cpow_neg_half : (-1 : ℂ) ^ (-(1 / 2 : ℂ)) = -I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  have h : ↑Real.pi * I * -(1 / 2 : ℂ) = (-(Real.pi / 2) : ℝ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I]; simp

/-- The **critical-line root-number phase** $\varepsilon^{-1/2}$ via the principal power. -/
noncomputable def rootPhase (d : AnalyticLFunctionData) : ℂ :=
  d.rootNumber ^ (-(1 / 2 : ℂ))

/-- Definitional expansion of `PaperLib.LSeries.rootPhase`. -/
theorem rootPhase_def (d : AnalyticLFunctionData) :
    rootPhase d = d.rootNumber ^ (-(1 / 2 : ℂ)) := (rfl)

/-- Under a functional equation, `rootPhase d` has norm `1`. -/
theorem HasFunctionalEquation.norm_rootPhase {d : AnalyticLFunctionData}
    (hfe : d.HasFunctionalEquation) : ‖rootPhase d‖ = 1 :=
  norm_cpow_neg_half_of_norm_eq_one hfe.norm_rootNumber

/-- Under a functional equation, `d.rootNumber * rootPhase d = conj (rootPhase d)`. -/
theorem HasFunctionalEquation.rootNumber_mul_rootPhase {d : AnalyticLFunctionData}
    (hfe : d.HasFunctionalEquation) : d.rootNumber * rootPhase d = conj (rootPhase d) :=
  mul_cpow_neg_half_eq_conj_of_norm_eq_one hfe.norm_rootNumber

/-- The **generalized Hardy $Z$-function** of a completed $L$-function card on the critical line
$s = 1/2 + it$, normalizing $\mathrm{Re}(\varepsilon^{-1/2}\Lambda(1/2 + it))$ by
$N^{1/4}\lvert\gamma(1/2 + it)\rvert$. -/
noncomputable def hardyZ (d : AnalyticLFunctionData) (t : ℝ) : ℝ :=
  (rootPhase d * d.completed (1 / 2 + t * I)).re /
    ((d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖)

/-- Definitional expansion of `PaperLib.LSeries.hardyZ`. -/
theorem hardyZ_def (d : AnalyticLFunctionData) (t : ℝ) :
    hardyZ d t =
      (rootPhase d * d.completed (1 / 2 + t * I)).re /
        ((d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖) := (rfl)

/-- Compared cards have identical generalized Hardy $Z$-functions. -/
theorem EqOffZero.hardyZ_eq {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    hardyZ d = hardyZ e := by
  funext t
  simp [hardyZ_def, rootPhase_def, h.rootNumber_eq, h.completed_eq, h.conductor_eq,
    h.gammaFactor_eq]

section CriticalLine

variable {d : AnalyticLFunctionData}

/-- **Critical-line reality (conjugation form)**: at every regular height `t`,
`conj (rootPhase d * d.completed (1 / 2 + t * I)) = rootPhase d * d.completed (1 / 2 + t * I)`. -/
theorem conj_rootPhase_mul_completed_criticalLine (hfe : d.HasFunctionalEquation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) :
    conj (rootPhase d * d.completed (1 / 2 + t * I)) =
      rootPhase d * d.completed (1 / 2 + t * I) := by
  have hc1 : 1 - conj ((1 : ℂ) / 2 + t * I) = (1 : ℂ) / 2 + t * I := by
    simp [Complex.ext_iff]; norm_num
  have hc2 : conj (1 - ((1 : ℂ) / 2 + t * I)) = (1 : ℂ) / 2 + t * I := by
    simp [Complex.ext_iff]; norm_num
  have heq := hfe.completed_eq (1 / 2 + t * I) hp (by rwa [hc1])
  rw [AnalyticLFunctionData.dual_completed_apply, hc2] at heq
  calc
    conj (rootPhase d * d.completed (1 / 2 + t * I))
        = (d.rootNumber * rootPhase d) * conj (d.completed (1 / 2 + t * I)) := by
      rw [map_mul, HasFunctionalEquation.rootNumber_mul_rootPhase hfe]
    _ = rootPhase d * (d.rootNumber * conj (d.completed (1 / 2 + t * I))) := by ring
    _ = rootPhase d * d.completed (1 / 2 + t * I) := by rw [← heq]

/-- **Critical-line reality (imaginary-part form)**: at every regular height `t`,
`(rootPhase d * d.completed (1 / 2 + t * I)).im = 0`. -/
theorem im_rootPhase_mul_completed_criticalLine (hfe : d.HasFunctionalEquation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) :
    (rootPhase d * d.completed (1 / 2 + t * I)).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_rootPhase_mul_completed_criticalLine hfe hp)

/-- Coercing `hardyZ d t` to `ℂ` removes the real-part projection at every regular height `t`. -/
theorem ofReal_hardyZ (hfe : d.HasFunctionalEquation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) :
    (hardyZ d t : ℂ) =
      (rootPhase d * d.completed (1 / 2 + t * I)) /
        (((d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖ : ℝ) : ℂ) := by
  rw [hardyZ_def, Complex.ofReal_div,
    Complex.conj_eq_iff_re.mp (conj_rootPhase_mul_completed_criticalLine hfe hp)]

/-- **Modulus of the generalized Hardy $Z$-function** at every regular height `t`. -/
theorem abs_hardyZ (hfe : d.HasFunctionalEquation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) :
    |hardyZ d t| =
      ‖d.completed (1 / 2 + t * I)‖ /
        ((d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖) := by
  have hre : |(rootPhase d * d.completed (1 / 2 + t * I)).re| =
      ‖d.completed (1 / 2 + t * I)‖ := by
    rw [Complex.abs_re_eq_norm.mpr (im_rootPhase_mul_completed_criticalLine hfe hp),
      norm_mul, HasFunctionalEquation.norm_rootPhase hfe, one_mul]
  have hden : 0 ≤ (d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖ := by
    positivity
  rw [hardyZ_def, abs_div, hre, abs_of_nonneg hden]

/-- **Zero-locus equivalence on the critical line** when `d.polarOrder (1 / 2 + t * I) = 0` and
`d.gammaFactor (1 / 2 + t * I) ≠ 0`. -/
theorem hardyZ_eq_zero_iff (hfe : d.HasFunctionalEquation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) (hγ : d.gammaFactor (1 / 2 + t * I) ≠ 0) :
    hardyZ d t = 0 ↔ d.completed (1 / 2 + t * I) = 0 := by
  have hden : (d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + t * I)‖ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.conductor.pos) _).ne'
      (norm_ne_zero_iff.mpr hγ)
  rw [← abs_eq_zero, abs_hardyZ hfe hp, div_eq_zero_iff, or_iff_left hden, norm_eq_zero]

/-- **Pointwise continuity of `hardyZ d`** at heights free of poles of `Λ` and zeros of `γ`. -/
theorem continuousAt_hardyZ (hM : d.HasMeromorphicContinuation) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) (hγ : d.gammaFactor (1 / 2 + t * I) ≠ 0) :
    ContinuousAt (hardyZ d) t := by
  have hline : Continuous (fun u : ℝ ↦ (1 : ℂ) / 2 + u * I) := by fun_prop
  have hΛ : ContinuousAt (fun u : ℝ ↦ d.completed (1 / 2 + u * I)) t :=
    ContinuousAt.comp (g := d.completed) (f := fun u : ℝ ↦ (1 : ℂ) / 2 + u * I)
      (hM.analyticAt _ hp).continuousAt hline.continuousAt
  have hΓ : ContinuousAt (fun u : ℝ ↦ d.gammaFactor (1 / 2 + u * I)) t :=
    ContinuousAt.comp (g := d.gammaFactor) (f := fun u : ℝ ↦ (1 : ℂ) / 2 + u * I)
      (d.analyticAt_gammaFactor hγ).continuousAt hline.continuousAt
  have hnum : ContinuousAt (fun u : ℝ ↦ (rootPhase d * d.completed (1 / 2 + u * I)).re) t :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hΛ)
  have hden : ContinuousAt
      (fun u : ℝ ↦ (d.conductor : ℝ) ^ (1 / 4 : ℝ) * ‖d.gammaFactor (1 / 2 + u * I)‖) t :=
    continuousAt_const.mul (continuous_norm.continuousAt.comp hΓ)
  exact hnum.div hden
    (mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.conductor.pos) _).ne'
      (norm_ne_zero_iff.mpr hγ))

/-- **Global continuity of `hardyZ d`** when the critical line has no poles of `Λ` or `γ⁻¹`. -/
theorem continuous_hardyZ (hM : d.HasMeromorphicContinuation)
    (hp : ∀ t : ℝ, d.polarOrder (1 / 2 + t * I) = 0)
    (hγ : ∀ t : ℝ, d.gammaFactor (1 / 2 + t * I) ≠ 0) :
    Continuous (hardyZ d) :=
  continuous_iff_continuousAt.mpr fun t ↦ continuousAt_hardyZ hM (hp t) (hγ t)

private lemma hardyZ_neg_of_rootNumber_ofReal (hsd : IsSelfDualOffZero d)
    (hfe : d.HasFunctionalEquation) {c : ℝ} (hε : d.rootNumber = c) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) : hardyZ d (-t) = c * hardyZ d t := by
  have h1 : (1 : ℂ) / 2 + (-t : ℝ) * I = 1 - ((1 : ℂ) / 2 + t * I) := by
    simp [Complex.ext_iff]; norm_num
  have h2 : (1 : ℂ) / 2 + (-t : ℝ) * I = conj ((1 : ℂ) / 2 + t * I) := by simp [Complex.ext_iff]
  have hnum : (rootPhase d * d.completed (1 / 2 + (-t : ℝ) * I)).re =
      c * (rootPhase d * d.completed (1 / 2 + t * I)).re := by
    rw [h1, completed_one_sub hsd hfe hp, hε]
    have hmul : rootPhase d * ((c : ℂ) * d.completed (1 / 2 + t * I)) =
        (c : ℂ) * (rootPhase d * d.completed (1 / 2 + t * I)) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hden : ‖d.gammaFactor (1 / 2 + (-t : ℝ) * I)‖ = ‖d.gammaFactor (1 / 2 + t * I)‖ := by
    rw [h2, hsd.gammaFactor_conj, norm_conj]
  rw [hardyZ_def, hardyZ_def, hnum, hden, mul_div_assoc]

/-- **Even parity of `hardyZ d`** for a self-dual card with `d.rootNumber = 1`. -/
theorem hardyZ_neg_of_rootNumber_eq_one (hsd : IsSelfDualOffZero d)
    (hfe : d.HasFunctionalEquation) (hε : d.rootNumber = 1) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) : hardyZ d (-t) = hardyZ d t := by
  simpa using hardyZ_neg_of_rootNumber_ofReal hsd hfe (c := 1) (by simpa using hε) hp

/-- **Odd parity of `hardyZ d`** for a self-dual card with `d.rootNumber = -1`. -/
theorem hardyZ_neg_of_rootNumber_eq_neg_one (hsd : IsSelfDualOffZero d)
    (hfe : d.HasFunctionalEquation) (hε : d.rootNumber = -1) {t : ℝ}
    (hp : d.polarOrder (1 / 2 + t * I) = 0) : hardyZ d (-t) = -hardyZ d t := by
  simpa using hardyZ_neg_of_rootNumber_ofReal hsd hfe (c := -1) (by simpa using hε) hp

end CriticalLine

/-! ### Specializations of the generalized Hardy Z-function to Riemann zeta and Dirichlet cards -/

/-- The critical-line root-number phase of `riemannZetaData` is `1`. -/
@[simp]
theorem riemannZetaData_rootPhase : rootPhase riemannZetaData = 1 := by
  simp [rootPhase_def]

/-- `hardyZ riemannZetaData` coincides identically with Mathlib's classical `_root_.hardyZ`. -/
@[simp]
theorem riemannZetaData_hardyZ : hardyZ riemannZetaData = _root_.hardyZ := by
  funext t; simp [hardyZ_def, _root_.hardyZ]

section DirichletHardyZ

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-- The critical-line root-number phase of a primitive Dirichlet card is `χ.rootNumber ^ (-1/2)`.
-/
@[simp]
theorem dirichletData_rootPhase :
    rootPhase (dirichletData χ hχ) = χ.rootNumber ^ (-(1 / 2 : ℂ)) := by
  rw [rootPhase_def, dirichletData_rootNumber]

private lemma dirichletData_polarOrder_criticalLine (t : ℝ) :
    (dirichletData χ hχ).polarOrder (1 / 2 + t * I) = 0 := by
  rw [dirichletData_polarOrder]
  split_ifs
  · rw [add_apply,
      Finsupp.single_eq_of_ne (by norm_num [Complex.ext_iff]),
      Finsupp.single_eq_of_ne (by norm_num [Complex.ext_iff]), add_zero]
  · rfl

/-- For every primitive Dirichlet character `χ`, `hardyZ (dirichletData χ hχ)` is continuous. -/
theorem continuous_dirichletData_hardyZ : Continuous (hardyZ (dirichletData χ hχ)) :=
  continuous_hardyZ (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_polarOrder_criticalLine χ hχ)
    (fun _ ↦ by rw [dirichletData_gammaFactor]; exact χ.gammaFactor_ne_zero_of_re_pos (by simp))

/-- On the critical line, `|hardyZ (dirichletData χ hχ) t| = ‖χ.LFunction (1 / 2 + t * I)‖`. -/
theorem abs_dirichletData_hardyZ (t : ℝ) :
    |hardyZ (dirichletData χ hχ) t| = ‖χ.LFunction (1 / 2 + t * I)‖ := by
  set s : ℂ := 1 / 2 + t * I
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpow : ‖(N : ℂ) ^ (s / 2)‖ = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hre : (s / 2).re = 1 / 4 := by simp [s]; norm_num
    rw [hre]
  have hγ : χ.gammaFactor s ≠ 0 := χ.gammaFactor_ne_zero_of_re_pos (by simp [s])
  have hL : χ.completedLFunction s = χ.LFunction s * χ.gammaFactor s := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl (by norm_num [s, Complex.ext_iff]))]
    exact (div_mul_cancel₀ _ hγ).symm
  have hden : (N : ℝ) ^ (1 / 4 : ℝ) * ‖χ.gammaFactor s‖ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hNpos _).ne' (norm_ne_zero_iff.mpr hγ)
  rw [abs_hardyZ (dirichletData_hasFunctionalEquation χ hχ)
      (dirichletData_polarOrder_criticalLine χ hχ t),
    dirichletData_completed, dirichletData_conductor, PNat.mk_coe, dirichletData_gammaFactor,
    norm_mul, hpow, hL, norm_mul]
  calc
    (N : ℝ) ^ (1 / 4 : ℝ) * (‖χ.LFunction s‖ * ‖χ.gammaFactor s‖) /
        ((N : ℝ) ^ (1 / 4 : ℝ) * ‖χ.gammaFactor s‖)
        = ‖χ.LFunction s‖ * (((N : ℝ) ^ (1 / 4 : ℝ) * ‖χ.gammaFactor s‖) /
            ((N : ℝ) ^ (1 / 4 : ℝ) * ‖χ.gammaFactor s‖)) := by ring
    _ = ‖χ.LFunction s‖ := by rw [div_self hden, mul_one]

/-- The real zeros of `hardyZ (dirichletData χ hχ)` are the critical-line zeros of `χ.LFunction`.
-/
theorem dirichletData_hardyZ_eq_zero_iff (t : ℝ) :
    hardyZ (dirichletData χ hχ) t = 0 ↔ χ.LFunction (1 / 2 + t * I) = 0 := by
  rw [← abs_eq_zero, abs_dirichletData_hardyZ, norm_eq_zero]

end DirichletHardyZ

end PaperLib.LSeries

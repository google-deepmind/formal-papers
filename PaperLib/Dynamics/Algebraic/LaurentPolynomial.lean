module

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Integer Multivariate Laurent Polynomials and Mahler Measure Lower Bounds

Algebraic and harmonic-analytic theory of integer multivariate Laurent polynomials
$R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}] =
\mathrm{AddMonoidAlgebra}\ \mathbb{Z}\ (\mathrm{Fin}\ d \to \mathbb{Z})$, unit-torus logarithmic
integrability, and the universal standard Lean axioms lower bound $1 \le M(f)$ for nonzero $f \in
R_d$.

## Main declarations

- `LaurentPolynomialZ`, `LaurentPolynomialZ.monomialZ`, `LaurentPolynomialZ.uMonomial`,
  `LaurentPolynomialZ.isDomain`, `LaurentPolynomialZ.isNoetherianRing`,
  `LaurentPolynomialZ.uniqueFactorizationMonoid`, `LaurentPolynomialZ.isUnit_iff`,
  `LaurentPolynomialZ.dvd_int_iff`: ring $R_d$, units, Noetherianity, and UFD structure.
- `LaurentPolynomialZ.evalComplex`, `LaurentPolynomialZ.complexVariety`,
  `LaurentPolynomialZ.unitTorus`, `LaurentPolynomialZ.unitCubeMeasure`,
  `LaurentPolynomialZ.unitTorusParam`, `LaurentPolynomialZ.mahlerMeasure`: complex evaluation,
  unit torus, probability Haar parameterization, and Mahler measure on $R_d$.
- `LaurentPolynomialZ.integrable_log_norm_evalComplex_unitTorusParam`,
  `LaurentPolynomialZ.one_le_mahlerMeasure`, `LaurentPolynomialZ.mahlerMeasure_le_l1Norm`,
  `LaurentPolynomialZ.abs_log_mahlerMeasure_eq_log`: torus log-integrability, the universal
  standard Lean axioms lower bound $1 \le M(f)$ for $f \ne 0$, and the $L^1$ upper bound.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology UnitAddTorus
open scoped BigOperators ENNReal NNReal

/-- The ring $R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$ of integer Laurent polynomials
in $d$ commuting variables. -/
abbrev LaurentPolynomialZ (d : ℕ) : Type := AddMonoidAlgebra ℤ (Fin d → ℤ)

namespace LaurentPolynomialZ

section CoreRing
variable {d : ℕ}

variable (d) in
/-- The monomial $c u^m \in R_d$ with exponent $m \in \mathbb{Z}^d$ and $c \in \mathbb{Z}$. -/
noncomputable def monomialZ (m : Fin d → ℤ) (c : ℤ) : LaurentPolynomialZ d :=
  AddMonoidAlgebra.single m c

variable (d) in
/-- The monic monomial $u^m \in R_d$ with exponent $m \in \mathbb{Z}^d$. -/
noncomputable def uMonomial (m : Fin d → ℤ) : LaurentPolynomialZ d := monomialZ d m 1

lemma monomialZ_def (m : Fin d → ℤ) (c : ℤ) : monomialZ d m c = AddMonoidAlgebra.single m c := rfl

lemma uMonomial_def (m : Fin d → ℤ) : uMonomial d m = monomialZ d m 1 := rfl

lemma intCast_eq_monomialZ (n : ℤ) : (n : LaurentPolynomialZ d) = monomialZ d 0 n := rfl

@[simp] lemma monomialZ_zero_right (m : Fin d → ℤ) : monomialZ d m 0 = 0 := by simp [monomialZ]

@[simp] lemma monomialZ_add (m : Fin d → ℤ) (c₁ c₂ : ℤ) :
    monomialZ d m (c₁ + c₂) = monomialZ d m c₁ + monomialZ d m c₂ := by simp [monomialZ]

@[simp] lemma monomialZ_neg (m : Fin d → ℤ) (c : ℤ) :
    monomialZ d m (-c) = -monomialZ d m c := by simp [monomialZ]

@[simp] lemma monomialZ_mul (m₁ m₂ : Fin d → ℤ) (c₁ c₂ : ℤ) :
    monomialZ d m₁ c₁ * monomialZ d m₂ c₂ = monomialZ d (m₁ + m₂) (c₁ * c₂) := by simp [monomialZ]

@[simp] lemma monomialZ_eq_zero_iff (m : Fin d → ℤ) (c : ℤ) :
    monomialZ d m c = 0 ↔ c = 0 := by simp [monomialZ]

@[simp] lemma uMonomial_zero : uMonomial d 0 = 1 := AddMonoidAlgebra.one_def.symm

@[simp] lemma uMonomial_mul (m₁ m₂ : Fin d → ℤ) :
    uMonomial d m₁ * uMonomial d m₂ = uMonomial d (m₁ + m₂) := by simp [uMonomial]

lemma uMonomial_mul_neg (m : Fin d → ℤ) : uMonomial d m * uMonomial d (-m) = 1 := by
  rw [uMonomial_mul, add_neg_cancel, uMonomial_zero]

lemma uMonomial_neg_mul (m : Fin d → ℤ) : uMonomial d (-m) * uMonomial d m = 1 := by
  rw [uMonomial_mul, neg_add_cancel, uMonomial_zero]

@[simp] lemma uMonomial_ne_zero (m : Fin d → ℤ) : uMonomial d m ≠ 0 := by simp [uMonomial]

variable (d) in
/-- Every monic monomial $u^m$ packaged as a unit of $R_d$. -/
noncomputable def uMonomialUnit (m : Fin d → ℤ) : (LaurentPolynomialZ d)ˣ :=
  ⟨uMonomial d m, uMonomial d (-m), uMonomial_mul_neg m, uMonomial_neg_mul m⟩

@[simp] lemma coe_uMonomialUnit (m : Fin d → ℤ) :
    (uMonomialUnit d m : LaurentPolynomialZ d) = uMonomial d m := rfl

@[simp] lemma coe_inv_uMonomialUnit (m : Fin d → ℤ) :
    (↑(uMonomialUnit d m)⁻¹ : LaurentPolynomialZ d) = uMonomial d (-m) := rfl

variable (d) in
/-- The group homomorphism $\mathbb{Z}^d \to R_d^\times$ sending $m \mapsto u^m$. -/
noncomputable def uMonomialUnitsHom : Multiplicative (Fin d → ℤ) →* (LaurentPolynomialZ d)ˣ where
  toFun x := uMonomialUnit d (Multiplicative.toAdd x)
  map_one' := by ext; simp [toAdd_one]
  map_mul' x y := by ext; simp [toAdd_mul]

@[simp] lemma uMonomialUnitsHom_apply (m : Fin d → ℤ) :
    uMonomialUnitsHom d (Multiplicative.ofAdd m) = uMonomialUnit d m := rfl

private theorem twoUniqueSums_pi_int (n : ℕ) : TwoUniqueSums (Fin n → ℤ) :=
  TwoUniqueSums.of_injective_addHom ⟨Finsupp.equivFunOnFinite.symm, fun _ _ ↦ by ext; rfl⟩
    Finsupp.equivFunOnFinite.symm.injective inferInstance

variable (d) in
/-- The Laurent polynomial ring $R_d$ is an integral domain. -/
theorem isDomain : IsDomain (LaurentPolynomialZ d) := by
  have : TwoUniqueSums (Fin d → ℤ) := twoUniqueSums_pi_int d; infer_instance

variable (d) in
/-- Hilbert's Basis Theorem for integer Laurent polynomials: $R_d$ is a Noetherian ring. -/
theorem isNoetherianRing : IsNoetherianRing (LaurentPolynomialZ d) := by
  have : AddMonoid.FG (Fin d → ℤ) :=
    AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  have : Algebra.FiniteType ℤ (LaurentPolynomialZ d) := inferInstance
  exact Algebra.FiniteType.isNoetherianRing ℤ (LaurentPolynomialZ d)

/-- A module over $R_d$ is Noetherian if and only if it is finitely generated. -/
theorem isNoetherian_iff_moduleFinite {M : Type*} [AddCommGroup M]
    [Module (LaurentPolynomialZ d) M] :
    IsNoetherian (LaurentPolynomialZ d) M ↔ Module.Finite (LaurentPolynomialZ d) M := by
  have : IsNoetherianRing (LaurentPolynomialZ d) := isNoetherianRing d
  exact ⟨fun _ ↦ inferInstance,
    fun _ ↦ isNoetherian_of_isNoetherianRing_of_finite (LaurentPolynomialZ d) M⟩
end CoreRing

section UFDAndUnits
/-- Coordinate splitting $(m_0, \mathrm{tail}(m))$ on $\mathbb{Z}^{d + 1}$. -/
def finSuccAddEquiv (d : ℕ) : (Fin (d + 1) → ℤ) ≃+ ℤ × (Fin d → ℤ) :=
  ⟨⟨fun m ↦ (m 0, Fin.tail m), fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail,
    fun ⟨_, _⟩ ↦ by simp [Fin.tail_cons]⟩, fun _ _ ↦ Prod.ext rfl (by ext i; rfl)⟩

@[simp] lemma finSuccAddEquiv_apply (d : ℕ) (m : Fin (d + 1) → ℤ) :
    finSuccAddEquiv d m = (m 0, Fin.tail m) := rfl

@[simp] lemma finSuccAddEquiv_symm_apply (d : ℕ) (p : ℤ × (Fin d → ℤ)) :
    (finSuccAddEquiv d).symm p = Fin.cons p.1 p.2 := rfl

/-- Recursive isomorphism $R_{d + 1} \simeq R_d[X, X^{-1}]$. -/
noncomputable def laurentSuccRingEquiv (d : ℕ) :
    LaurentPolynomialZ (d + 1) ≃+* LaurentPolynomial (LaurentPolynomialZ d) :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℤ (finSuccAddEquiv d)).trans AddMonoidAlgebra.curryRingEquiv

@[simp] lemma laurentSuccRingEquiv_monomialZ (d : ℕ) (m : Fin (d + 1) → ℤ) (c : ℤ) :
    laurentSuccRingEquiv d (monomialZ (d + 1) m c) =
      AddMonoidAlgebra.single (m 0) (monomialZ d (Fin.tail m) c) := by
  simp [laurentSuccRingEquiv, monomialZ, finSuccAddEquiv]

@[simp] lemma laurentSuccRingEquiv_coeff_coeff (d : ℕ) (f : LaurentPolynomialZ (d + 1))
    (m : Fin (d + 1) → ℤ) :
    ((laurentSuccRingEquiv d f).coeff (m 0)).coeff (Fin.tail m) = f.coeff m := by
  simp [laurentSuccRingEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv, finSuccAddEquiv]

variable (d) in
/-- The multivariate integer Laurent polynomial ring $R_d$ is a unique factorization domain. -/
theorem uniqueFactorizationMonoid : UniqueFactorizationMonoid (LaurentPolynomialZ d) := by
  induction d with
  | zero =>
    exact (AddMonoidAlgebra.uniqueRingEquiv (R := ℤ) (Fin 0 → ℤ)).symm.toMulEquiv
      |>.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    have : IsDomain (LaurentPolynomialZ n) := isDomain n
    have : UniqueFactorizationMonoid (LaurentPolynomialZ n) := ih
    exact (laurentSuccRingEquiv n).symm.toMulEquiv.uniqueFactorizationMonoid
      (UniqueFactorizationMonoid.of_isLocalization (M := Polynomial (LaurentPolynomialZ n))
        (Submonoid.powers Polynomial.X) (LaurentPolynomial (LaurentPolynomialZ n)))

private lemma eq_single_of_card_support_eq_one {A ι : Type*} [Semiring A]
    {f : AddMonoidAlgebra A ι} (hcard : f.coeff.support.card = 1) :
    ∃ m : ι, f.coeff m ≠ 0 ∧ f = AddMonoidAlgebra.single m (f.coeff m) := by
  classical
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  refine ⟨m, Finsupp.mem_support_iff.mp (hm ▸ Finset.mem_singleton_self m),
    AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs with hmk
  · rw [hmk]
  · exact Finsupp.notMem_support_iff.mp (by rw [hm]; simp [hmk])

private lemma single_factor_of_mul_eq_single {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}
    {f g : AddMonoidAlgebra A (Fin n → ℤ)} {m : Fin n → ℤ} {a : A} (ha : a ≠ 0)
    (hfg : f * g = AddMonoidAlgebra.single m a) :
    ∃ (m₁ m₂ : Fin n → ℤ) (a₁ a₂ : A), m₁ + m₂ = m ∧ a₁ * a₂ = a ∧
      f = AddMonoidAlgebra.single m₁ a₁ ∧ g = AddMonoidAlgebra.single m₂ a₂ := by
  classical
  have hpos : ∀ {h₁ h₂ : AddMonoidAlgebra A (Fin n → ℤ)},
      h₁ * h₂ = AddMonoidAlgebra.single m a → 0 < h₁.coeff.support.card := fun hh ↦
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr fun h0 ↦ ha (by
      simpa [AddMonoidAlgebra.coeff_eq_zero.mp h0] using
        (congr_arg (fun p : AddMonoidAlgebra A (Fin n → ℤ) ↦ p.coeff m) hh).symm))
  have hle : f.coeff.support.card * g.coeff.support.card ≤ 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hu₁, hu₂⟩ :=
      (twoUniqueSums_pi_int n).uniqueAdd_of_one_lt_card hlt
    have hmem : ∀ p ∈ f.coeff.support ×ˢ g.coeff.support,
        UniqueAdd f.coeff.support g.coeff.support p.1 p.2 → m = p.1 + p.2 := fun p hp hu ↦ by
      rw [Finset.mem_product] at hp
      have hc : (f * g).coeff (p.1 + p.2) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hp.1) (Finsupp.mem_support_iff.mp hp.2)
      rw [hfg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
      by_contra h'; simp [Ne.symm h'] at hc
    rw [Finset.mem_product] at hp₂
    have heq := (hmem p₁ hp₁ hu₁).symm.trans (hmem p₂ (Finset.mem_product.mpr hp₂) hu₂)
    exact hne (Prod.ext (hu₁ hp₂.1 hp₂.2 heq.symm).1.symm (hu₁ hp₂.1 hp₂.2 heq.symm).2.symm)
  obtain ⟨m₁, _, hf_eq⟩ := eq_single_of_card_support_eq_one
    (by nlinarith [hpos hfg, hpos (mul_comm f g ▸ hfg)] : f.coeff.support.card = 1)
  obtain ⟨m₂, _, hg_eq⟩ := eq_single_of_card_support_eq_one
    (by nlinarith [hpos hfg, hpos (mul_comm f g ▸ hfg)] : g.coeff.support.card = 1)
  rw [hf_eq, hg_eq, AddMonoidAlgebra.single_mul_single] at hfg
  have hc := congr_arg (fun p : AddMonoidAlgebra A (Fin n → ℤ) ↦ p.coeff m) hfg
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at hc
  have hmeq : m₁ + m₂ = m := by
    by_contra h; simp only [Ne.symm h, ↓reduceIte] at hc; exact ha hc.symm
  simp only [hmeq.symm, ↓reduceIte] at hc
  exact ⟨m₁, m₂, f.coeff m₁, g.coeff m₂, hmeq, hc, hf_eq, hg_eq⟩

/-- The units of $R_d$ are precisely the signed monomials $\pm u^m$. -/
theorem isUnit_iff {d : ℕ} {f : LaurentPolynomialZ d} :
    IsUnit f ↔ ∃ (ε : ℤ) (m : Fin d → ℤ), (ε = 1 ∨ ε = -1) ∧ f = monomialZ d m ε := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨ε, m, hε, hf⟩ ↦ ?_⟩
  · subst hu
    obtain ⟨m₁, _, a₁, a₂, _, ha, hf, _⟩ := single_factor_of_mul_eq_single one_ne_zero
      (show (u : LaurentPolynomialZ d) * (↑u⁻¹ : LaurentPolynomialZ d) =
        AddMonoidAlgebra.single (0 : Fin d → ℤ) (1 : ℤ) by rw [Units.mul_inv]; rfl)
    exact ⟨a₁, m₁, Int.isUnit_iff.mp (IsUnit.of_mul_eq_one a₂ ha), hf⟩
  · rcases hε with rfl | rfl
    · exact hf ▸ (uMonomialUnit d m).isUnit
    · rw [hf, monomialZ_neg]; exact (uMonomialUnit d m).isUnit.neg

/-- For a nonzero integer $n \in \mathbb{Z}$, $f \in R_d$ divides $n$ in $R_d$ if and only if
$f = k u^m$ for some divisor $k \mid n$ and exponent $m \in \mathbb{Z}^d$. -/
theorem dvd_int_iff {d : ℕ} {f : LaurentPolynomialZ d} {n : ℤ} (hn : n ≠ 0) :
    f ∣ (n : LaurentPolynomialZ d) ↔ ∃ (k : ℤ) (m : Fin d → ℤ), k ∣ n ∧ f = monomialZ d m k := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨k, m, ⟨l, hl⟩, hf⟩ ↦ ?_⟩
  · obtain ⟨m₁, _, a₁, a₂, _, ha, hf, _⟩ := single_factor_of_mul_eq_single hn
      (show f * g = AddMonoidAlgebra.single (0 : Fin d → ℤ) n by rw [← hg]; rfl)
    exact ⟨a₁, m₁, ⟨a₂, ha.symm⟩, hf⟩
  · exact ⟨monomialZ d (-m) l,
      by rw [hf, monomialZ_mul, add_neg_cancel, ← hl, intCast_eq_monomialZ]⟩
end UFDAndUnits

section ComplexEvaluation
variable {d : ℕ} {R : Type*} [CommRing R]

/-- The multiplicative homomorphism $\mathbb{Z}^d \to R$ sending $m \mapsto \prod_i c_i^{m_i}$. -/
def monomialEvalHom (c : Fin d → Rˣ) : Multiplicative (Fin d → ℤ) →* R where
  toFun m := ∏ i : Fin d, ↑(c i ^ Multiplicative.toAdd m i)
  map_one' := by simp [toAdd_one]
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]

@[simp] lemma monomialEvalHom_ofAdd (c : Fin d → Rˣ) (m : Fin d → ℤ) :
    monomialEvalHom c (Multiplicative.ofAdd m) = ∏ i : Fin d, ↑(c i ^ m i) := rfl

/-- The evaluation ring homomorphism $R_d \to R$ at a tuple of units $c \in (R^\times)^d$. -/
noncomputable def evalUnitsHom (c : Fin d → Rˣ) : LaurentPolynomialZ d →+* R :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R) (monomialEvalHom c) (fun _ _ ↦ Commute.all _ _)

@[simp] lemma evalUnitsHom_monomialZ (c : Fin d → Rˣ) (m : Fin d → ℤ) (a : ℤ) :
    evalUnitsHom c (monomialZ d m a) = (a : R) * ∏ i : Fin d, ↑(c i ^ m i) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ m a

@[simp] lemma evalUnitsHom_uMonomial (c : Fin d → Rˣ) (m : Fin d → ℤ) :
    evalUnitsHom c (uMonomial d m) = ∏ i : Fin d, ↑(c i ^ m i) := by simp [uMonomial]

/-- Complex evaluation as a ring homomorphism $R_d \to \mathbb{C}$ at $c \in (\mathbb{C}^\times)^d$.
-/
noncomputable def evalComplexHom (c : Fin d → ℂˣ) : LaurentPolynomialZ d →+* ℂ := evalUnitsHom c

/-- Evaluation of an integer Laurent polynomial $f \in R_d$ at $c \in (\mathbb{C}^\times)^d$. -/
noncomputable def evalComplex (f : LaurentPolynomialZ d) (c : Fin d → ℂˣ) : ℂ := evalComplexHom c f

lemma evalComplex_def (f : LaurentPolynomialZ d) (c : Fin d → ℂˣ) :
    evalComplex f c = evalComplexHom c f := rfl

@[simp] lemma evalComplexHom_apply (c : Fin d → ℂˣ) (f : LaurentPolynomialZ d) :
    evalComplexHom c f = evalComplex f c := rfl

@[simp] lemma evalComplex_monomialZ (m : Fin d → ℤ) (a : ℤ) (c : Fin d → ℂˣ) :
    evalComplex (monomialZ d m a) c = (a : ℂ) * ∏ i : Fin d, (c i : ℂ) ^ (m i) := by
  rw [evalComplex_def, evalComplexHom, evalUnitsHom_monomialZ]; simp

@[simp] lemma evalComplex_uMonomial (m : Fin d → ℤ) (c : Fin d → ℂˣ) :
    evalComplex (uMonomial d m) c = ∏ i : Fin d, (c i : ℂ) ^ (m i) := by simp [uMonomial]

@[simp] lemma evalComplex_zero (c : Fin d → ℂˣ) :
    evalComplex (0 : LaurentPolynomialZ d) c = 0 := map_zero (evalComplexHom c)

@[simp] lemma evalComplex_one (c : Fin d → ℂˣ) :
    evalComplex (1 : LaurentPolynomialZ d) c = 1 := map_one (evalComplexHom c)

@[simp] lemma evalComplex_add (f g : LaurentPolynomialZ d) (c : Fin d → ℂˣ) :
    evalComplex (f + g) c = evalComplex f c + evalComplex g c := map_add (evalComplexHom c) f g

@[simp] lemma evalComplex_sub (f g : LaurentPolynomialZ d) (c : Fin d → ℂˣ) :
    evalComplex (f - g) c = evalComplex f c - evalComplex g c := map_sub (evalComplexHom c) f g

@[simp] lemma evalComplex_mul (f g : LaurentPolynomialZ d) (c : Fin d → ℂˣ) :
    evalComplex (f * g) c = evalComplex f c * evalComplex g c := map_mul (evalComplexHom c) f g

/-- The complex variety $V_{\mathbb{C}}(f) = \{c \in (\mathbb{C}^\times)^d : f(c) = 0\}$. -/
def complexVariety (f : LaurentPolynomialZ d) : Set (Fin d → ℂˣ) := {c | evalComplex f c = 0}

@[simp] lemma mem_complexVariety_iff {f : LaurentPolynomialZ d} {c : Fin d → ℂˣ} :
    c ∈ complexVariety f ↔ evalComplex f c = 0 := Iff.rfl

variable (d) in
/-- The $d$-dimensional unit torus $U^d = \{c \in (\mathbb{C}^\times)^d : \forall i, \|c_i\| = 1\}$.
-/
def unitTorus : Set (Fin d → ℂˣ) := {c | ∀ i : Fin d, ‖(c i : ℂ)‖ = 1}

@[simp] lemma mem_unitTorus_iff {c : Fin d → ℂˣ} :
    c ∈ unitTorus d ↔ ∀ i : Fin d, ‖(c i : ℂ)‖ = 1 := Iff.rfl

/-- For any exponent $m \in \mathbb{Z}^d$ and nonzero $k \in \mathbb{Z}$,
$V_{\mathbb{C}}(k u^m) = \varnothing$. -/
theorem complexVariety_monomialZ_eq_empty (m : Fin d → ℤ) {k : ℤ} (hk : k ≠ 0) :
    complexVariety (monomialZ d m k) = ∅ := by
  ext c; simp only [mem_complexVariety_iff, evalComplex_monomialZ, mul_eq_zero, Int.cast_eq_zero,
    hk, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Set.mem_empty_iff_false,
    iff_false, not_exists]
  exact fun i ↦ zpow_ne_zero (m i) (Units.ne_zero (c i))
end ComplexEvaluation

section MahlerMeasure

/-- The Lebesgue probability measure on $(0, 1]^d \subset \mathbb{R}^d$. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)

private lemma isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact Measure.pi.instIsProbabilityMeasure _

/-- The unit-torus parametrization
$\theta \mapsto (e^{2\pi i \theta_1}, \dots, e^{2\pi i \theta_d}) \in (\mathbb{C}^\times)^d$. -/
noncomputable def unitTorusParam {d : ℕ} (θ : Fin d → ℝ) : Fin d → ℂˣ :=
  fun i ↦ Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * θ i)) (Complex.exp_ne_zero _)

@[simp] lemma norm_unitTorusParam {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) :
    ‖(unitTorusParam θ i : ℂ)‖ = 1 := by
  simp only [unitTorusParam, Units.val_mk0]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(θ i) = ↑(2 * Real.pi * θ i) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma unitTorusParam_mem_unitTorus {d : ℕ} (θ : Fin d → ℝ) :
    unitTorusParam θ ∈ unitTorus d := fun i ↦ norm_unitTorusParam θ i

private lemma norm_prod_unitTorusParam {d : ℕ} (θ : Fin d → ℝ) (m : Fin d → ℤ) :
    ∏ i : Fin d, ‖(unitTorusParam θ i : ℂ) ^ m i‖ = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [norm_zpow, norm_unitTorusParam, one_zpow]

/-- The Mahler measure
$M(f) = \exp\bigl(\int_{(0, 1]^d} \log \|f(e^{2\pi i \theta})\| \, d\theta\bigr)$ for nonzero
$f \in R_d$, with $M(0) = 0$. -/
noncomputable def mahlerMeasure {d : ℕ} (f : LaurentPolynomialZ d) : ℝ :=
  if f = 0 then 0
  else Real.exp (∫ θ : Fin d → ℝ,
    Real.log ‖evalComplex f (unitTorusParam θ)‖ ∂(unitCubeMeasure d))

/-- Definitional unfolding of `LaurentPolynomialZ.mahlerMeasure`. -/
theorem mahlerMeasure_def {d : ℕ} (f : LaurentPolynomialZ d) :
    mahlerMeasure f =
      if f = 0 then 0
      else Real.exp (∫ θ : Fin d → ℝ,
        Real.log ‖evalComplex f (unitTorusParam θ)‖ ∂(unitCubeMeasure d)) := rfl

@[simp] lemma mahlerMeasure_zero (d : ℕ) : mahlerMeasure (0 : LaurentPolynomialZ d) = 0 := by
  simp [mahlerMeasure]

lemma mahlerMeasure_pos_of_ne_zero {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    0 < mahlerMeasure f := by simp only [mahlerMeasure, hf, ↓reduceIte]; exact Real.exp_pos _

lemma mahlerMeasure_nonneg {d : ℕ} (f : LaurentPolynomialZ d) : 0 ≤ mahlerMeasure f := by
  by_cases hf : f = 0 <;> [simp [hf]; exact (mahlerMeasure_pos_of_ne_zero hf).le]

/-- The Mahler measure is invariant under multiplication by monic monomials $u^m$. -/
@[simp] lemma mahlerMeasure_uMonomial_mul {d : ℕ} (m : Fin d → ℤ) (f : LaurentPolynomialZ d) :
    mahlerMeasure (uMonomial d m * f) = mahlerMeasure f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hne : uMonomial d m * f ≠ 0 := fun h0 ↦ hf <| by
      simpa [← mul_assoc, uMonomial_neg_mul] using congrArg (uMonomial d (-m) * ·) h0
    simp only [mahlerMeasure, hne, hf, ↓reduceIte]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
    rw [evalComplex_mul, norm_mul, evalComplex_uMonomial, norm_prod,
      norm_prod_unitTorusParam, one_mul]

/-- The Mahler measure of a nonzero monomial $k u^m$ equals $|k|$. -/
theorem mahlerMeasure_monomialZ {d : ℕ} {k : ℤ} (hk : k ≠ 0) (m : Fin d → ℤ) :
    mahlerMeasure (monomialZ d m k) = |(k : ℝ)| := by
  have : IsProbabilityMeasure (unitCubeMeasure d) := isProbabilityMeasure_unitCubeMeasure d
  have hne : monomialZ d m k ≠ 0 := by simp [hk]
  simp only [mahlerMeasure, hne, ↓reduceIte]
  have hnorm : ∀ θ : Fin d → ℝ, ‖evalComplex (monomialZ d m k) (unitTorusParam θ)‖ = |(k : ℝ)| :=
    fun θ ↦ by
      rw [evalComplex_monomialZ, norm_mul, Complex.norm_intCast, norm_prod,
        norm_prod_unitTorusParam, mul_one]
  simp_rw [hnorm]
  rw [integral_const, probReal_univ, one_smul, Real.exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr hk))]

@[simp] lemma mahlerMeasure_one (d : ℕ) : mahlerMeasure (1 : LaurentPolynomialZ d) = 1 := by
  rw [show (1 : LaurentPolynomialZ d) = monomialZ d 0 1 by rw [← uMonomial_zero, uMonomial_def]]
  simpa using mahlerMeasure_monomialZ (d := d) one_ne_zero 0

private lemma exists_nonneg_shift {d : ℕ} (f : LaurentPolynomialZ d) :
    ∃ k : Fin d → ℤ, ∀ m ∈ (uMonomial d k * f).coeff.support, ∀ i : Fin d, 0 ≤ m i := by
  classical
  let K : ℕ := f.coeff.support.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).natAbs
  let k : Fin d → ℤ := fun _ ↦ (K : ℤ)
  have hcoeff : ∀ (h : LaurentPolynomialZ d) (m : Fin d → ℤ),
      (uMonomial d k * h).coeff m = h.coeff (m - k) := fun h m ↦ by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ih₁ ih₂ =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
        add_apply, ih₁, ih₂]
    | single m' c =>
      change (monomialZ d k 1 * monomialZ d m' c).coeff m = (monomialZ d m' c).coeff (m - k)
      rw [monomialZ_mul, one_mul, monomialZ_def, monomialZ_def, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (funext fun j ↦ by have := congrFun h1 j; dsimp at this ⊢; omega)
      · exfalso; exact h1 (funext fun j ↦ by have := congrFun h2 j; dsimp at this ⊢; omega)
      · rfl
  refine ⟨k, fun m hm i ↦ ?_⟩
  have hmem : m - k ∈ f.coeff.support :=
    Finsupp.mem_support_iff.mpr (hcoeff f m ▸ Finsupp.mem_support_iff.mp hm)
  have hle : ((m - k) i).natAbs ≤ K :=
    (Finset.le_sup (f := fun j : Fin d ↦ ((m - k) j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun r ↦ Finset.univ.sup fun j : Fin d ↦ (r j).natAbs) hmem)
  have habs : |(m - k) i| ≤ (K : ℤ) := by
    rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle
  have := (abs_le.mp habs).1
  change 0 ≤ m i; dsimp [k] at this; omega

private noncomputable def toMvPolynomialZ {d : ℕ} (g : LaurentPolynomialZ d) :
    MvPolynomial (Fin d) ℤ :=
  g.coeff.sum fun m c ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c

private lemma coeff_toMvPolynomialZ_of_nonneg {d : ℕ} {g : LaurentPolynomialZ d}
    (hsupp : ∀ m ∈ g.coeff.support, ∀ i : Fin d, 0 ≤ m i) (α : Fin d →₀ ℕ) :
    (toMvPolynomialZ g).coeff α = g.coeff (fun i ↦ (α i : ℤ)) := by
  classical
  dsimp only [toMvPolynomialZ]
  rw [Finsupp.sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let m₀ : Fin d → ℤ := fun i ↦ (α i : ℤ)
  by_cases hm₀ : m₀ ∈ g.coeff.support
  · rw [Finset.sum_eq_single m₀]
    · have heq : (Finsupp.equivFunOnFinite.symm fun i ↦ (m₀ i).toNat) = α := by
        ext i; simp [m₀]
      simp only [heq, ↓reduceIte]; rfl
    · intro m hm hne
      have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) ≠ α := fun heq ↦ hne <| by
        ext i
        have hi := hsupp m hm i
        have hαi : (m i).toNat = α i := by
          simpa using congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
        dsimp [m₀]; omega
      simp [hne'.symm]
    · intro hnot; exact absurd hm₀ hnot
  · rw [Finset.sum_eq_zero fun m hm ↦ ?_, Finsupp.notMem_support_iff.mp hm₀]
    have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) ≠ α := fun heq ↦ hm₀ <| by
      suffices m = m₀ by rwa [← this]
      ext i
      have hi := hsupp m hm i
      have hαi : (m i).toNat = α i := by
        simpa using congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
      dsimp [m₀]; omega
    simp [hne'.symm]

private lemma toMvPolynomialZ_ne_zero {d : ℕ} {g : LaurentPolynomialZ d} (hg : g ≠ 0)
    (hsupp : ∀ m ∈ g.coeff.support, ∀ i : Fin d, 0 ≤ m i) :
    MvPolynomial.map (Int.castRingHom ℂ) (toMvPolynomialZ g) ≠ 0 := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
    fun h0 ↦ hg (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat
  intro hzero
  have hc := congrArg (fun P : MvPolynomial (Fin d) ℂ ↦ P.coeff α) hzero
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, zero_apply,
    coeff_toMvPolynomialZ_of_nonneg hsupp α] at hc
  have hm_eq : (fun i ↦ (α i : ℤ)) = m := by
    ext i; have := hsupp m hm i; simp [α]; omega
  rw [hm_eq, map_eq_zero_iff _ Int.cast_injective] at hc
  exact Finsupp.mem_support_iff.mp hm hc

private lemma toUnitAddTorus_toMvPolynomialZ {d : ℕ} {g : LaurentPolynomialZ d}
    (hsupp : ∀ m ∈ g.coeff.support, ∀ i : Fin d, 0 ≤ m i) (θ : Fin d → ℝ) :
    MvPolynomial.toUnitAddTorus (Fin d)
        (MvPolynomial.map (Int.castRingHom ℂ) (toMvPolynomialZ g))
        (fun i ↦ (θ i : UnitAddCircle)) =
      evalComplex g (unitTorusParam θ) := by
  classical
  have heval_sum : ∀ h : LaurentPolynomialZ d,
      evalComplex h (unitTorusParam θ) =
        h.coeff.sum fun m c ↦ (c : ℂ) * ∏ i : Fin d, (unitTorusParam θ i : ℂ) ^ m i := fun h ↦ by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ihp ihq =>
      rw [evalComplex_add, ihp, ihq, AddMonoidAlgebra.coeff_add]
      exact (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)).symm
    | single m a =>
      change evalComplex (monomialZ d m a) _ = _
      rw [evalComplex_monomialZ, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
  rw [MvPolynomial.toUnitAddTorus_apply, toMvPolynomialZ, Finsupp.sum, map_sum, map_sum,
    heval_sum g, Finsupp.sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Int.coe_castRingHom]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := hsupp m hm i
  have hfourier : AddCircle.fourier 1 (θ i : UnitAddCircle) = (unitTorusParam θ i : ℂ) := by
    rw [AddCircle.fourier_coe_apply]
    simp only [unitTorusParam, Units.val_mk0, Int.cast_one, mul_one, Complex.ofReal_one, div_one]
  have hexp : ((Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i : ℤ) = m i := by
    have : (Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i = (m i).toNat := rfl
    rw [this, Int.toNat_of_nonneg hi]
  rw [hfourier, ← zpow_natCast, hexp]

private lemma measurePreserving_coe_unitCubeMeasure (d : ℕ) :
    MeasurePreserving (fun (θ : Fin d → ℝ) (i : Fin d) ↦ (θ i : UnitAddCircle))
      (unitCubeMeasure d) (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : ∀ i : Fin d, MeasurePreserving (fun x : ℝ ↦ (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) (volume : Measure UnitAddCircle) := fun _ ↦ by
    simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0
  simpa only [unitCubeMeasure, volume_pi] using
    measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1))
      (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) h1

/-- **Torus log-integrability for integer Laurent polynomials**: for every $d \in \mathbb{N}$ and
nonzero $f \in R_d$, $\theta \mapsto \log \|f(e^{2\pi i \theta})\|$ is integrable against
`unitCubeMeasure d`. -/
theorem integrable_log_norm_evalComplex_unitTorusParam {d : ℕ} {f : LaurentPolynomialZ d}
    (hf : f ≠ 0) :
    Integrable (fun θ : Fin d → ℝ ↦ Real.log ‖evalComplex f (unitTorusParam θ)‖)
      (unitCubeMeasure d) := by
  obtain ⟨k, hsupp⟩ := exists_nonneg_shift f
  let g := uMonomial d k * f
  have hg : g ≠ 0 := fun h0 ↦ hf <| by
    simpa [g, ← mul_assoc, uMonomial_neg_mul] using congrArg (uMonomial d (-k) * ·) h0
  let P : MvPolynomial (Fin d) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (toMvPolynomialZ g)
  have hP : P ≠ 0 := toMvPolynomialZ_ne_zero hg hsupp
  have hint_torus := MvPolynomial.integrable_log_norm_toUnitAddTorus hP
  have hmp := measurePreserving_coe_unitCubeMeasure d
  have hint_pull : Integrable
      ((fun ϑ : UnitAddTorus (Fin d) ↦ Real.log ‖MvPolynomial.toUnitAddTorus (Fin d) P ϑ‖) ∘
        fun (θ : Fin d → ℝ) (i : Fin d) ↦ (θ i : UnitAddCircle))
      (unitCubeMeasure d) :=
    hmp.integrable_comp (Real.measurable_log.comp
      (MvPolynomial.toUnitAddTorus (Fin d) P).continuous.norm.measurable).aestronglyMeasurable
      |>.mpr hint_torus
  refine hint_pull.congr (Eventually.of_forall fun θ ↦ ?_)
  change Real.log ‖MvPolynomial.toUnitAddTorus (Fin d) P (fun i ↦ (θ i : UnitAddCircle))‖ =
    Real.log ‖evalComplex f (unitTorusParam θ)‖
  rw [toUnitAddTorus_toMvPolynomialZ hsupp θ, evalComplex_mul, norm_mul, evalComplex_uMonomial,
    norm_prod, norm_prod_unitTorusParam, one_mul]

private lemma finSuccEquiv_map_intCast (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.map (Int.castRingHom ℂ) P) =
      Polynomial.map (MvPolynomial.map (Int.castRingHom ℂ)) (MvPolynomial.finSuccEquiv ℤ n P) := by
  ext i m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff]

private lemma logMahlerMeasure_nonneg_of_int :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ),
      MvPolynomial.map (Int.castRingHom ℂ) P ≠ 0 →
        0 ≤ (MvPolynomial.map (Int.castRingHom ℂ) P).logMahlerMeasure := by
  intro n; induction n with
  | zero =>
    intro P hP
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
    rw [MvPolynomial.map_C, Int.coe_castRingHom, MvPolynomial.logMahlerMeasure_C,
      Complex.norm_intCast]
    have hc : c ≠ 0 := fun h0 ↦ hP (by simp [h0])
    exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs hc)
  | succ n ih =>
    intro P hP
    set Qℤ : Polynomial (MvPolynomial (Fin n) ℤ) := MvPolynomial.finSuccEquiv ℤ n P
    set PC : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.map (Int.castRingHom ℂ) P
    set QC : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n PC
    have hQC_eq : QC = Polynomial.map (MvPolynomial.map (Int.castRingHom ℂ)) Qℤ :=
      finSuccEquiv_map_intCast n P
    have hQC_ne : QC ≠ 0 := by simpa [QC] using hP
    have hA_inj : Function.Injective
        (MvPolynomial.map (Int.castRingHom ℂ) :
          MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℂ) :=
      MvPolynomial.map_injective _ Int.cast_injective
    have hlc_eq : QC.leadingCoeff = MvPolynomial.map (Int.castRingHom ℂ) Qℤ.leadingCoeff := by
      rw [hQC_eq, Polynomial.leadingCoeff_map_of_injective hA_inj]
    have hAC_ne : QC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQC_ne
    have hih : 0 ≤ QC.leadingCoeff.logMahlerMeasure := by
      rw [hlc_eq]; exact ih Qℤ.leadingCoeff (hlc_eq ▸ hAC_ne)
    rw [MvPolynomial.logMahlerMeasure_eq_integral_finSuccEquiv hP]
    refine hih.trans ?_
    rw [MvPolynomial.logMahlerMeasure_def]
    refine integral_mono_ae
      (MvPolynomial.integrable_log_norm_toUnitAddTorus hAC_ne)
      (MvPolynomial.integrable_logMahlerMeasure_map_finSuccEquiv hP) ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hAC_ne)] with ϑ' hϑ'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hϑ'
    set q : Polynomial ℂ :=
      Polynomial.map (MvPolynomial.eval fun j ↦ AddCircle.fourier 1 (ϑ' j)) QC with hq_def
    have hq_lc : q.leadingCoeff = MvPolynomial.toUnitAddTorus (Fin n) QC.leadingCoeff ϑ' := by
      rw [MvPolynomial.toUnitAddTorus_apply]
      exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _
        (by rwa [← MvPolynomial.toUnitAddTorus_apply])
    change Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) QC.leadingCoeff ϑ'‖ ≤ q.logMahlerMeasure
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log (norm_pos_iff.mpr hϑ') (hq_lc ▸ q.leadingCoeff_le_mahlerMeasure)

/-- **Universal Mahler measure lower bound**: for every $d \in \mathbb{N}$ and nonzero integer
Laurent polynomial $f \in R_d \setminus \{0\}$, $1 \le M(f)$. -/
theorem one_le_mahlerMeasure {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    1 ≤ mahlerMeasure f := by
  obtain ⟨k, hsupp⟩ := exists_nonneg_shift f
  let g := uMonomial d k * f
  have hg : g ≠ 0 := fun h0 ↦ hf <| by
    simpa [g, ← mul_assoc, uMonomial_neg_mul] using congrArg (uMonomial d (-k) * ·) h0
  rw [← mahlerMeasure_uMonomial_mul k f]
  change 1 ≤ mahlerMeasure g
  simp only [mahlerMeasure, hg, ↓reduceIte, Real.one_le_exp_iff]
  let P : MvPolynomial (Fin d) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (toMvPolynomialZ g)
  have hP : P ≠ 0 := toMvPolynomialZ_ne_zero hg hsupp
  have hmp := measurePreserving_coe_unitCubeMeasure d
  have heq_int : (∫ θ : Fin d → ℝ, Real.log ‖evalComplex g (unitTorusParam θ)‖
      ∂(unitCubeMeasure d)) = P.logMahlerMeasure := by
    have hcongr : ∀ θ : Fin d → ℝ, Real.log ‖evalComplex g (unitTorusParam θ)‖ =
        Real.log ‖MvPolynomial.toUnitAddTorus (Fin d) P (fun i ↦ (θ i : UnitAddCircle))‖ :=
      fun θ ↦ by dsimp [P]; rw [toUnitAddTorus_toMvPolynomialZ hsupp θ]
    simp_rw [hcongr]
    have haesm : AEStronglyMeasurable
        (fun ϑ : UnitAddTorus (Fin d) ↦ Real.log ‖MvPolynomial.toUnitAddTorus (Fin d) P ϑ‖)
        (Measure.map (fun (θ : Fin d → ℝ) (i : Fin d) ↦ (θ i : UnitAddCircle))
          (unitCubeMeasure d)) := by
      rw [hmp.map_eq]
      exact (Real.measurable_log.comp
        (MvPolynomial.toUnitAddTorus (Fin d) P).continuous.norm.measurable).aestronglyMeasurable
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable haesm
    rw [hmp.map_eq] at hmap
    rw [← hmap, MvPolynomial.logMahlerMeasure_def]
  rw [heq_int]
  exact logMahlerMeasure_nonneg_of_int d (toMvPolynomialZ g) hP

/-- Since $M(f) \ge 1$ for $f \ne 0$ and $\log M(0) = \log 0 = 0$, $|\log M(f)| = \log M(f)$ holds
for every $f \in R_d$. -/
@[simp] theorem abs_log_mahlerMeasure_eq_log {d : ℕ} (f : LaurentPolynomialZ d) :
    |Real.log (mahlerMeasure f)| = Real.log (mahlerMeasure f) := by
  by_cases hf : f = 0
  · simp [hf]
  · exact abs_of_nonneg (Real.log_nonneg (one_le_mahlerMeasure hf))

/-- The Mahler measure of any $f \in R_d$ is bounded above by its $\ell^1$-norm
$\sum_{m \in \mathrm{supp}(f)} |f_m|$. -/
theorem mahlerMeasure_le_l1Norm {d : ℕ} (f : LaurentPolynomialZ d) :
    mahlerMeasure f ≤ ∑ m ∈ f.coeff.support, |(f.coeff m : ℝ)| := by
  classical
  have : IsProbabilityMeasure (unitCubeMeasure d) := isProbabilityMeasure_unitCubeMeasure d
  have heval : ∀ (f : LaurentPolynomialZ d) (c : Fin d → ℂˣ),
      evalComplex f c = f.coeff.sum fun m a ↦ (a : ℂ) * ∏ i : Fin d, (c i : ℂ) ^ m i := fun f c ↦
    by induction f using AddMonoidAlgebra.induction_linear with
       | zero => simp
       | add g h ihg ihh =>
         rw [evalComplex_add, ihg, ihh, AddMonoidAlgebra.coeff_add]
         exact (Finsupp.sum_add_index' (f := g.coeff) (g := h.coeff)
           (h := fun m a ↦ (a : ℂ) * ∏ i : Fin d, (c i : ℂ) ^ m i)
           (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)).symm
       | single m a =>
         change evalComplex (monomialZ d m a) c = _
         rw [evalComplex_monomialZ, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index
           (h := fun (k : Fin d → ℤ) (b : ℤ) ↦ (b : ℂ) * ∏ i : Fin d, (c i : ℂ) ^ k i) (by simp)]
  by_cases hf : f = 0
  · simp [hf]
  · set L1 : ℝ := ∑ m ∈ f.coeff.support, |(f.coeff m : ℝ)|
    have hL1 : 1 ≤ L1 := by
      obtain ⟨m₀, hm₀⟩ :=
        Finsupp.support_nonempty_iff.mpr fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0)
      exact (by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hm₀) :
          (1 : ℝ) ≤ |(f.coeff m₀ : ℝ)|).trans
        (Finset.single_le_sum (f := fun m ↦ |(f.coeff m : ℝ)|) (fun _ _ ↦ abs_nonneg _) hm₀)
    simp only [mahlerMeasure, hf, ↓reduceIte]
    have hint := integrable_log_norm_evalComplex_unitTorusParam hf
    have hpt : ∀ θ : Fin d → ℝ, Real.log ‖evalComplex f (unitTorusParam θ)‖ ≤ Real.log L1 :=
      fun θ ↦ by
        have hnorm : ‖evalComplex f (unitTorusParam θ)‖ ≤ L1 := by
          rw [heval, Finsupp.sum]
          refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, Complex.norm_intCast, norm_prod, norm_prod_unitTorusParam, mul_one]
        by_cases hz : ‖evalComplex f (unitTorusParam θ)‖ = 0
        · rw [hz, Real.log_zero]; exact Real.log_nonneg hL1
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hnorm
    exact (Real.exp_le_exp.mpr <| (integral_mono hint (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])).trans_eq
        (Real.exp_log (lt_of_lt_of_le one_pos hL1))

end MahlerMeasure

end LaurentPolynomialZ


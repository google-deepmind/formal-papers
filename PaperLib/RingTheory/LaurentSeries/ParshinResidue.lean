module

public import PaperLib.RingTheory.LaurentSeries.Units
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Univariate Residues, Iterated Laurent Series, and Parshin Constant-Term Theory

Theory of constant terms and Cauchy residues on `R⸨X⸩` and `IteratedLaurentRing R n =
R((x₁))⋯((xₙ))`: univariate polynomial Laurent units, preconnected-spectrum lifting, iterated
constant terms/residues with explicit order-dependence examples, Parshin admissibility
`IsAdmissibleMvPoly` (with `ZMod 6` counterexample), and binomial/Parshin cell identities.
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries

universe u

namespace LaurentSeries
section Univariate
variable {R : Type*}

/-- The constant term `f.coeff 0` of a formal Laurent series `f : R⸨X⸩`. -/
def constTerm [Zero R] (f : R⸨X⸩) : R := f.coeff 0

theorem constTerm_def [Zero R] (f : R⸨X⸩) : constTerm f = f.coeff 0 := rfl

/-- The Cauchy residue `f.coeff (-1)` of a formal Laurent series `f : R⸨X⸩`. -/
def residue [Zero R] (f : R⸨X⸩) : R := f.coeff (-1)

theorem residue_def [Zero R] (f : R⸨X⸩) : residue f = f.coeff (-1) := rfl

@[simp, grind =] theorem constTerm_zero [Zero R] : constTerm (0 : R⸨X⸩) = 0 := coeff_zero

@[simp, grind =] theorem residue_zero [Zero R] : residue (0 : R⸨X⸩) = 0 := coeff_zero

@[simp, grind =] theorem constTerm_single [Zero R] (n : ℤ) (r : R) :
    constTerm (single n r) = if n = 0 then r else 0 := by simp [constTerm, coeff_single, eq_comm]

@[simp, grind =] theorem residue_single [Zero R] (n : ℤ) (r : R) :
    residue (single n r) = if n = -1 then r else 0 := by simp [residue, coeff_single, eq_comm]
section
variable [AddCommMonoid R] (f g : R⸨X⸩)
@[simp, grind =] theorem constTerm_add : constTerm (f + g) = constTerm f + constTerm g := coeff_add

@[simp, grind =] theorem residue_add : residue (f + g) = residue f + residue g := coeff_add

@[simp, grind =] theorem constTerm_one [One R] : constTerm (1 : R⸨X⸩) = 1 := by simp [constTerm]

@[simp, grind =] theorem residue_one [One R] : residue (1 : R⸨X⸩) = 0 := by simp [residue]
end
section
variable [AddCommGroup R] (f g : R⸨X⸩)
@[simp, grind =] theorem constTerm_neg : constTerm (-f) = -constTerm f := coeff_neg

@[simp, grind =] theorem residue_neg : residue (-f) = -residue f := coeff_neg

@[simp, grind =] theorem constTerm_sub : constTerm (f - g) = constTerm f - constTerm g := coeff_sub

@[simp, grind =] theorem residue_sub : residue (f - g) = residue f - residue g := coeff_sub
end
section
variable [Semiring R] (a : R) (f : R⸨X⸩) (g : R⟦X⟧)
@[simp, grind =] theorem constTerm_smul : constTerm (a • f) = a • constTerm f := coeff_smul

@[simp, grind =] theorem residue_smul : residue (a • f) = a • residue f := coeff_smul

theorem constTerm_C : constTerm (C a : R⸨X⸩) = a := by simp [constTerm]

theorem residue_C : residue (C a : R⸨X⸩) = 0 := by simp [residue]

@[simp, grind =] theorem constTerm_ofPowerSeries :
    constTerm (g : R⸨X⸩) = PowerSeries.constantCoeff g := by
  simpa [constTerm] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) g 0

@[simp, grind =] theorem residue_ofPowerSeries : residue (g : R⸨X⸩) = 0 := by
  simp [residue, PowerSeries.coeff_coe]

theorem constTerm_C_mul : constTerm (C a * f) = a * constTerm f := by
  simp [constTerm]
end
theorem residue_derivative [Ring R] (f : R⸨X⸩) :
    residue (derivative R f) = 0 := by simp [residue_def]

/-- Cauchy integral relation `constTerm f = residue (X⁻¹ * f)` for any `f : R⸨X⸩`. -/
theorem constTerm_eq_residue_mul [Semiring R] (f : R⸨X⸩) :
    constTerm f = residue (single (-1 : ℤ) (1 : R) * f) := by
  simp [constTerm_def, residue_def, coeff_single_mul]

/-- Cauchy residue formula `f.coeff n = residue (X^{-n-1} * f)` for all `n : ℤ`. -/
theorem coeff_eq_residue_mul [Semiring R] (f : R⸨X⸩) (n : ℤ) :
    f.coeff n = residue (single (-n - 1 : ℤ) (1 : R) * f) := by
  rw [residue_def, coeff_single_mul, one_mul]; congr 1; ring
end Univariate

section PolynomialUnits
open Polynomial
variable {R : Type*} [CommRing R]

/-- A polynomial `g : R[X]` embeds as a unit of `R⸨X⸩` whenever `g.coeff k` is a unit and all
`g.coeff j` (`j < k`) are nilpotent in `R`. -/
theorem isUnit_coe_polynomial_of_isUnit_coeff_of_forall_lt_isNilpotent {g : R[X]} {k : ℕ}
    (hu : IsUnit (g.coeff k)) (hnil : ∀ j < k, IsNilpotent (g.coeff j)) :
    IsUnit ((g : R⟦X⟧) : R⸨X⸩) := by
  refine isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := (k : ℤ))
    (by simpa [PowerSeries.coeff_coe, show ¬(k : ℤ) < 0 by omega] using hu) fun m hm ↦ ?_
  by_cases hm0 : m < 0
  · simp [PowerSeries.coeff_coe, hm0, IsNilpotent.zero]
  · simpa [PowerSeries.coeff_coe, hm0] using hnil m.natAbs (by omega)

/-- Over a commutative ring with preconnected prime spectrum, `g : R[X]` maps to a unit of `R⸨X⸩`
iff some `g.coeff k` is a unit and all lower coefficients are nilpotent. -/
theorem isUnit_coe_polynomial_iff [PreconnectedSpace (PrimeSpectrum R)] {g : R[X]} :
    IsUnit ((g : R⟦X⟧) : R⸨X⸩) ↔
      ∃ k : ℕ, IsUnit (g.coeff k) ∧ ∀ j < k, IsNilpotent (g.coeff j) := by
  refine ⟨fun hu ↦ ?_, fun ⟨_, hu, hnil⟩ ↦
    isUnit_coe_polynomial_of_isUnit_coeff_of_forall_lt_isNilpotent hu hnil⟩
  obtain ⟨n, hnu, hnil⟩ := isUnit_iff_exists_isUnit_coeff_forall_lt_isNilpotent.mp hu
  by_cases hn : n < 0
  · have h0 : IsUnit (0 : R) := by simpa [PowerSeries.coeff_coe, hn] using hnu
    have _ : Subsingleton R :=
      subsingleton_of_zero_eq_one (h0.mul_val_inv.symm.trans (zero_mul _)).symm
    exact ⟨0, isUnit_of_subsingleton _, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  · exact ⟨n.natAbs, by simpa [PowerSeries.coeff_coe, hn] using hnu, fun j hj ↦ by
      simpa [PowerSeries.coeff_coe, show ¬(j : ℤ) < 0 by omega] using hnil j (by omega)⟩

/-- Polynomial obtained by dividing `g : R[X]` by `X ^ g.natTrailingDegree`. -/
noncomputable def divXPow (g : R[X]) : R[X] :=
  ∑ d ∈ g.support, Polynomial.monomial (d - g.natTrailingDegree) (g.coeff d)

@[simp, grind =] theorem coeff_divXPow (g : R[X]) (k : ℕ) :
    (divXPow g).coeff k = g.coeff (k + g.natTrailingDegree) := by
  classical
  have hge : ∀ d ∈ g.support, g.natTrailingDegree ≤ d := fun d hd ↦ not_lt.mp fun hlt ↦
    Polynomial.mem_support_iff.mp hd (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt)
  rw [divXPow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (k + g.natTrailingDegree)
    (fun d hd hne ↦ by simp [show d - g.natTrailingDegree ≠ k by have := hge d hd; omega])
    (fun hk ↦ by simp [Polynomial.notMem_support_iff.mp hk])]; simp

/-- Factorization `X ^ g.natTrailingDegree * divXPow g = g` for every `g : R[X]`. -/
theorem X_pow_natTrailingDegree_mul_divXPow (g : R[X]) :
    Polynomial.X ^ g.natTrailingDegree * divXPow g = g := by
  ext n; rw [Polynomial.coeff_X_pow_mul']; split_ifs with hn
  · rw [coeff_divXPow, Nat.sub_add_cancel hn]
  · exact (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hn)).symm

/-- For `h = X ^ n * u` with `IsUnit (u.coeff 0)`, `h` maps to a unit of `R⸨X⸩`. -/
theorem isUnit_coe_polynomial_X_pow_mul {n : ℕ} {u : R[X]} (hu : IsUnit (u.coeff 0)) :
    IsUnit (((Polynomial.X ^ n * u : R[X]) : R⟦X⟧) : R⸨X⸩) :=
  isUnit_coe_polynomial_of_isUnit_coeff_of_forall_lt_isNilpotent (k := n)
    (by simpa [Polynomial.coeff_X_pow_mul'] using hu)
    fun j hj ↦ by simp [Polynomial.coeff_X_pow_mul', hj.not_ge, IsNilpotent.zero]

/-- Over a field `K`, every nonzero polynomial `h : K[X]` embeds as a unit of `K⸨X⸩`. -/
theorem isUnit_coe_polynomial_of_ne_zero {K : Type*} [Field K] {h : K[X]} (hh : h ≠ 0) :
    IsUnit ((h : K⟦X⟧) : K⸨X⸩) := by
  rw [← X_pow_natTrailingDegree_mul_divXPow h]; refine isUnit_coe_polynomial_X_pow_mul ?_
  rw [coeff_divXPow, zero_add]; exact Ne.isUnit (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hh)

private theorem eq_zero_of_isIdempotentElem_of_forall_isNilpotent {e : R⸨X⸩}
    (he : IsIdempotentElem e) (hnil : ∀ m : ℤ, IsNilpotent (e.coeff m)) : e = 0 := by
  obtain ⟨u, hu⟩ : IsUnit (1 - e) := isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := 0)
    (by simpa [sub_eq_add_neg] using
      (hnil 0).neg.isUnit_add_left_of_commute isUnit_one (Commute.all _ _))
    fun m hm ↦ by simpa [HahnSeries.coeff_one, hm.ne] using (hnil m).neg
  simpa [mul_assoc] using congrArg (· * (u⁻¹ : R⸨X⸩ˣ).val) (show e * u.val = 0 from
    hu.symm ▸ he.mul_one_sub_self)

/-- Over `R` with preconnected prime spectrum, the only idempotents of `R⸨X⸩` are `0` and `1`. -/
theorem isIdempotentElem_eq_zero_or_one [PreconnectedSpace (PrimeSpectrum R)] {e : R⸨X⸩}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let supp : R⸨X⸩ → Set (PrimeSpectrum R) :=
    fun x ↦ ⋃ m : ℤ, (PrimeSpectrum.basicOpen (x.coeff m) : Set (PrimeSpectrum R))
  have hopen : ∀ x : R⸨X⸩, IsOpen (supp x) :=
    fun _ ↦ isOpen_iUnion fun _ ↦ PrimeSpectrum.isOpen_basicOpen
  have hcover : supp e ∪ supp (1 - e) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    by_contra hnot; exact p.isPrime.one_notMem <| by
      simpa using p.asIdeal.add_mem (by_contra fun h ↦ hnot (Or.inl (Set.mem_iUnion.mpr ⟨0, h⟩)))
        (by_contra fun h ↦ hnot (Or.inr (Set.mem_iUnion.mpr ⟨0, h⟩)))
  have hdisj : Disjoint (supp e) (supp (1 - e)) := Set.disjoint_left.mpr fun p hpU hpV ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hpU; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hpV
    let _ : IsDomain (R ⧸ p.asIdeal) := let _ := p.isPrime; Ideal.Quotient.isDomain p.asIdeal
    let q := mapRingHom (Γ := ℤ) (Ideal.Quotient.mk p.asIdeal)
    have hne : ∀ {x : R⸨X⸩} {k : ℤ}, x.coeff k ∉ p.asIdeal → q x ≠ 0 := fun {x k} hk h0 ↦
      hk <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
        simpa [q, coeff_mapRingHom] using congrArg (fun y : (R ⧸ p.asIdeal)⸨X⸩ ↦ y.coeff k) h0
    exact (mul_eq_zero.mp (by rw [← map_mul, he.mul_one_sub_self, map_zero] :
      q e * q (1 - e) = 0)).elim (hne hm) (hne hn)
  have hzero : ∀ {x : R⸨X⸩}, IsIdempotentElem x → supp x = ∅ → x = 0 := fun {x} hx hempty ↦
    eq_zero_of_isIdempotentElem_of_forall_isNilpotent hx fun m ↦
      nilpotent_iff_mem_prime.mpr fun I hI ↦ by_contra fun hnot ↦
        Set.eq_empty_iff_forall_notMem.mp hempty ⟨I, hI⟩ (Set.mem_iUnion.mpr ⟨m, hnot⟩)
  rcases isClopen_iff.mp ⟨by
    rw [show supp e = (supp (1 - e))ᶜ from Set.ext fun p ↦ ⟨fun h ↦ Set.disjoint_left.mp hdisj h,
      fun hp ↦ (hcover ▸ Set.mem_univ p).resolve_right hp⟩]
    exact isClosed_compl_iff.mpr (hopen (1 - e)), hopen e⟩ with hU0 | hU1
  · exact Or.inl (hzero he hU0)
  · exact Or.inr (sub_eq_zero.mp (hzero he.one_sub (Set.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ Set.disjoint_left.mp hdisj (hU1 ▸ Set.mem_univ p) hp))).symm

/-- `PrimeSpectrum R⸨X⸩` is preconnected whenever `PrimeSpectrum R` is preconnected. -/
instance instPreconnectedSpacePrimeSpectrum [PreconnectedSpace (PrimeSpectrum R)] :
    PreconnectedSpace (PrimeSpectrum R⸨X⸩) := by
  rw [preconnectedSpace_iff_clopen]; intro s hs
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  rcases isIdempotentElem_eq_zero_or_one he with rfl | rfl <;> simp
end PolynomialUnits

section IteratedLaurent

section ExplicitBase
variable (R : Type u) [CommRing R]
/-- Recursive carrier-and-`CommRing` pair defining `IteratedLaurentRing R n`. -/
@[reducible] noncomputable def iteratedLaurentPair : (n : ℕ) → Σ T : Type u, CommRing T
  | 0 => ⟨R, inferInstance⟩
  | n + 1 => let p := iteratedLaurentPair n; let _ := p.2; ⟨p.1⸨X⸩, inferInstance⟩

/-- Iterated formal Laurent series ring `IteratedLaurentRing R n = R((x₁))⋯((xₙ))`. -/
@[reducible] def IteratedLaurentRing (n : ℕ) : Type u := (iteratedLaurentPair R n).1

noncomputable instance instCommRingIteratedLaurentRing (n : ℕ) :
    CommRing (IteratedLaurentRing R n) := (iteratedLaurentPair R n).2

instance instNontrivialIteratedLaurentRing [Nontrivial R] :
    ∀ n : ℕ, Nontrivial (IteratedLaurentRing R n)
  | 0 => inferInstance
  | n + 1 => let _ := instNontrivialIteratedLaurentRing n; inferInstanceAs (Nontrivial _⸨X⸩)

instance instIsDomainIteratedLaurentRing [IsDomain R] :
    ∀ n : ℕ, IsDomain (IteratedLaurentRing R n)
  | 0 => inferInstance
  | n + 1 => let _ := instIsDomainIteratedLaurentRing n; inferInstanceAs (IsDomain _⸨X⸩)

instance instPreconnectedSpacePrimeSpectrumIteratedLaurentRing
    [PreconnectedSpace (PrimeSpectrum R)] :
    ∀ n : ℕ, PreconnectedSpace (PrimeSpectrum (IteratedLaurentRing R n))
  | 0 => inferInstance
  | n + 1 => let _ := instPreconnectedSpacePrimeSpectrumIteratedLaurentRing n
      inferInstanceAs (PreconnectedSpace (PrimeSpectrum _⸨X⸩))

/-- Canonical constant ring embedding `R →+* IteratedLaurentRing R n`. -/
noncomputable def iteratedC : ∀ n : ℕ, R →+* IteratedLaurentRing R n
  | 0 => RingHom.id R
  | n + 1 => (C : IteratedLaurentRing R n →+* IteratedLaurentRing R (n + 1)).comp (iteratedC n)

/-- The `i`-th coordinate variable `xᵢ` bundled as a unit of `IteratedLaurentRing R n`. -/
noncomputable def iteratedVarUnit : ∀ {n : ℕ}, Fin n → (IteratedLaurentRing R n)ˣ
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.lastCases (singleUnit (IteratedLaurentRing R n) 1)
      (fun j ↦ constUnit (iteratedVarUnit j)) i

/-- The `i`-th coordinate variable `xᵢ` in `IteratedLaurentRing R n`. -/
noncomputable def iteratedVar (n : ℕ) (i : Fin n) : IteratedLaurentRing R n :=
  (iteratedVarUnit R i : (IteratedLaurentRing R n)ˣ)

/-- Canonical ring homomorphism `R[x₀, …, x_{n-1}] →+* IteratedLaurentRing R n`. -/
noncomputable def mvPolynomialToIteratedLaurent (n : ℕ) :
    MvPolynomial (Fin n) R →+* IteratedLaurentRing R n :=
  MvPolynomial.eval₂Hom (iteratedC R n) (iteratedVar R n)
end ExplicitBase

variable {R : Type u} [CommRing R]
theorem iteratedC_zero (r : R) : iteratedC R 0 r = r := rfl

theorem iteratedC_succ (n : ℕ) (r : R) :
    iteratedC R (n + 1) r = (C (iteratedC R n r) : IteratedLaurentRing R (n + 1)) := rfl

@[simp, grind =] theorem iteratedVar_last (n : ℕ) :
    iteratedVar R (n + 1) (Fin.last n) = (single 1 1 : IteratedLaurentRing R (n + 1)) := by
  simp [iteratedVar, iteratedVarUnit]

@[simp, grind =] theorem iteratedVar_castSucc (n : ℕ) (j : Fin n) :
    iteratedVar R (n + 1) j.castSucc = (C (iteratedVar R n j) : IteratedLaurentRing R (n + 1)) := by
  simp [iteratedVar, iteratedVarUnit]

/-- Every coordinate variable `iteratedVar R n i` is a unit of `IteratedLaurentRing R n`. -/
theorem isUnit_iteratedVar (n : ℕ) (i : Fin n) : IsUnit (iteratedVar R n i) :=
  (iteratedVarUnit R i).isUnit

/-- The Laurent monomial `r * x₀^{I 0} ⋯ x_{n-1}^{I (n-1)}` in `IteratedLaurentRing R n`. -/
noncomputable def iteratedMonomial : ∀ {n : ℕ}, (Fin n → ℤ) → R → IteratedLaurentRing R n
  | 0, _, r => r
  | _ + 1, I, r => single (I (Fin.last _)) (iteratedMonomial (I ∘ Fin.castSucc) r)

@[simp, grind =] theorem iteratedMonomial_zero_vars (I : Fin 0 → ℤ) (r : R) :
    iteratedMonomial I r = r := rfl

@[simp, grind =] theorem iteratedMonomial_succ {n : ℕ} (I : Fin (n + 1) → ℤ) (r : R) :
    iteratedMonomial I r = (single (I (Fin.last n)) (iteratedMonomial (I ∘ Fin.castSucc) r) :
      IteratedLaurentRing R (n + 1)) := rfl

/-- Multiplication of Laurent monomials adds exponents and multiplies coefficients. -/
theorem iteratedMonomial_mul : ∀ {n : ℕ} (I₁ I₂ : Fin n → ℤ) (r₁ r₂ : R),
      iteratedMonomial I₁ r₁ * iteratedMonomial I₂ r₂ = iteratedMonomial (I₁ + I₂) (r₁ * r₂)
  | 0, _, _, _, _ => rfl
  | _ + 1, I₁, I₂, r₁, r₂ => by
    change single (I₁ (Fin.last _)) _ * single (I₂ (Fin.last _)) _ = _
    rw [single_mul_single, iteratedMonomial_mul]; rfl

/-- Multi-index coefficient extraction `IteratedLaurentRing R n →+ R`. -/
noncomputable def iteratedCoeff : ∀ {n : ℕ}, (Fin n → ℤ) → IteratedLaurentRing R n →+ R
  | 0, _ => AddMonoidHom.id R
  | n + 1, I => (iteratedCoeff (n := n) (I ∘ Fin.castSucc)).comp
      (HahnSeries.coeff.addMonoidHom (I (Fin.last n)))

theorem iteratedCoeff_zero_vars (I : Fin 0 → ℤ) (f : IteratedLaurentRing R 0) :
    iteratedCoeff I f = f := rfl

theorem iteratedCoeff_succ {n : ℕ} (I : Fin (n + 1) → ℤ)
    (f : IteratedLaurentRing R (n + 1)) : iteratedCoeff I f =
      iteratedCoeff (I ∘ Fin.castSucc) ((f : (IteratedLaurentRing R n)⸨X⸩).coeff
        (I (Fin.last n))) := rfl

/-- Iterated constant term `IteratedLaurentRing R n →+ R` extracting `[xₙ⁰] ⋯ [x₁⁰]`. -/
noncomputable def iteratedConstTerm : ∀ {n : ℕ}, IteratedLaurentRing R n →+ R
  | 0 => AddMonoidHom.id R
  | n + 1 => (iteratedConstTerm (n := n)).comp (HahnSeries.coeff.addMonoidHom 0)

theorem iteratedConstTerm_zero_vars (f : IteratedLaurentRing R 0) :
    iteratedConstTerm f = f := rfl

theorem iteratedConstTerm_succ {n : ℕ} (f : IteratedLaurentRing R (n + 1)) :
    iteratedConstTerm f = iteratedConstTerm (constTerm (f : (IteratedLaurentRing R n)⸨X⸩)) := rfl

/-- Iterated Cauchy residue `IteratedLaurentRing R n →+ R` extracting `[xₙ⁻¹] ⋯ [x₁⁻¹]`. -/
noncomputable def iteratedResidue : ∀ {n : ℕ}, IteratedLaurentRing R n →+ R
  | 0 => AddMonoidHom.id R
  | n + 1 => (iteratedResidue (n := n)).comp (HahnSeries.coeff.addMonoidHom (-1))

theorem iteratedResidue_zero_vars (f : IteratedLaurentRing R 0) :
    iteratedResidue f = f := rfl

theorem iteratedResidue_succ {n : ℕ} (f : IteratedLaurentRing R (n + 1)) :
    iteratedResidue f = iteratedResidue (residue (f : (IteratedLaurentRing R n)⸨X⸩)) := rfl

/-- `iteratedConstTerm` equals multi-index coefficient extraction at `0`. -/
theorem iteratedConstTerm_eq_iteratedCoeff_zero :
    ∀ {n : ℕ} (f : IteratedLaurentRing R n), iteratedConstTerm f = iteratedCoeff 0 f
  | 0, _ => rfl
  | n + 1, _ => iteratedConstTerm_eq_iteratedCoeff_zero (n := n) _

/-- `iteratedResidue` equals multi-index coefficient extraction at `(-1, …, -1)`. -/
theorem iteratedResidue_eq_iteratedCoeff :
    ∀ {n : ℕ} (f : IteratedLaurentRing R n), iteratedResidue f = iteratedCoeff (fun _ ↦ -1) f
  | 0, _ => rfl
  | n + 1, _ => iteratedResidue_eq_iteratedCoeff (n := n) _

@[simp, grind =] theorem iteratedCoeff_iteratedMonomial :
    ∀ {n : ℕ} (I J : Fin n → ℤ) (r : R),
      iteratedCoeff J (iteratedMonomial I r) = if I = J then r else 0
  | 0, I, J, _ => by simp [Subsingleton.elim I J]; rfl
  | n + 1, I, J, r => by
    rw [iteratedCoeff_succ, iteratedMonomial_succ, coeff_single]
    by_cases hlast : J (Fin.last n) = I (Fin.last n)
    · simp only [hlast, ↓reduceIte, iteratedCoeff_iteratedMonomial]
      by_cases hcast : I ∘ Fin.castSucc = J ∘ Fin.castSucc
      · simp [show I = J from funext fun i ↦ Fin.lastCases hlast.symm (congrFun hcast) i]
      · simp [hcast, show I ≠ J from fun h ↦ hcast (by rw [h])]
    · simp [hlast, show I ≠ J from fun h ↦ hlast (congrFun h (Fin.last n)).symm]

/-- Multivariable Cauchy residue formula expressing any coefficient as an iterated residue. -/
theorem iteratedCoeff_eq_iteratedResidue_mul :
    ∀ {n : ℕ} (f : IteratedLaurentRing R n) (I : Fin n → ℤ),
      iteratedCoeff I f = iteratedResidue (iteratedMonomial (fun i ↦ -I i - 1) 1 * f)
  | 0, f, _ => (one_mul f).symm
  | n + 1, f, I => by
    rw [iteratedCoeff_succ, iteratedResidue_succ, iteratedMonomial_succ, residue_def,
      coeff_single_mul, show (-1 : ℤ) - (-I (Fin.last n) - 1) = I (Fin.last n) by ring]
    exact iteratedCoeff_eq_iteratedResidue_mul _ (I ∘ Fin.castSucc)

/-- Multivariable Cauchy integral relation `iteratedConstTerm f = iteratedResidue (f * ∏ xᵢ⁻¹)`. -/
theorem iteratedConstTerm_eq_iteratedResidue_div_prod {n : ℕ} (f : IteratedLaurentRing R n) :
    iteratedConstTerm f =
      iteratedResidue (f * ∏ i : Fin n, (((iteratedVarUnit R i)⁻¹ : (IteratedLaurentRing R n)ˣ) :
        IteratedLaurentRing R n)) := by
  have hprod : ∀ {k : ℕ}, (∏ i : Fin k, (((iteratedVarUnit R i)⁻¹ : (IteratedLaurentRing R k)ˣ) :
      IteratedLaurentRing R k)) = iteratedMonomial (fun _ ↦ -1) 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, iteratedMonomial_succ,
        show (((iteratedVarUnit R (Fin.last k))⁻¹ : (IteratedLaurentRing R (k + 1))ˣ) :
          IteratedLaurentRing R (k + 1)) = single (-1 : ℤ) (1 : IteratedLaurentRing R k) by
          rw [show iteratedVarUnit R (Fin.last k) = singleUnit _ 1 by simp [iteratedVarUnit],
            inv_singleUnit, val_singleUnit],
        show (∏ i : Fin k, (((iteratedVarUnit R i.castSucc)⁻¹ : (IteratedLaurentRing R (k + 1))ˣ) :
          IteratedLaurentRing R (k + 1))) = C (iteratedMonomial (fun _ ↦ -1) 1) by
          rw [← ih, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
            simp [iteratedVarUnit, constUnit_def]]
      change single 0 _ * single (-1) 1 = _; rw [single_mul_single, zero_add, mul_one]; rfl
  rw [hprod, mul_comm, iteratedConstTerm_eq_iteratedCoeff_zero,
    iteratedCoeff_eq_iteratedResidue_mul]; congr 2

@[simp, grind =] theorem mvPolynomialToIteratedLaurent_C (n : ℕ) (r : R) :
    mvPolynomialToIteratedLaurent R n (MvPolynomial.C r) = iteratedC R n r :=
  MvPolynomial.eval₂Hom_C _ _ r

@[simp, grind =] theorem mvPolynomialToIteratedLaurent_X (n : ℕ) (i : Fin n) :
    mvPolynomialToIteratedLaurent R n (MvPolynomial.X i) = iteratedVar R n i :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- Image of a multivariate polynomial monomial in `IteratedLaurentRing R n`. -/
theorem mvPolynomialToIteratedLaurent_monomial {n : ℕ} (d : Fin n →₀ ℕ) (r : R) :
    mvPolynomialToIteratedLaurent R n (MvPolynomial.monomial d r) =
      iteratedMonomial (fun i ↦ (d i : ℤ)) r := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), map_mul, mvPolynomialToIteratedLaurent_C, map_prod]
  simp only [map_pow, mvPolynomialToIteratedLaurent_X]
  suffices h : ∀ {k : ℕ} (e : Fin k → ℕ),
      iteratedC R k r * ∏ i : Fin k, iteratedVar R k i ^ e i =
        iteratedMonomial (fun i ↦ (e i : ℤ)) r from h d
  intro k; induction k with
  | zero => intro _; simp [iteratedMonomial_zero_vars]; rfl
  | succ k ih =>
    intro e; rw [Fin.prod_univ_castSucc, iteratedC_succ, iteratedVar_last, single_pow, one_pow,
      show (∏ i : Fin k, iteratedVar R (k + 1) i.castSucc ^ e i.castSucc) =
        C (∏ i : Fin k, iteratedVar R k i ^ (e ∘ Fin.castSucc) i) by
        rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [iteratedVar_castSucc, map_pow]; rfl,
      ← mul_assoc, ← map_mul, ih (e ∘ Fin.castSucc)]
    change single 0 _ * single (e (Fin.last k) • (1 : ℤ)) 1 = _
    rw [single_mul_single, zero_add, mul_one, nsmul_eq_mul, mul_one, iteratedMonomial_succ]; rfl

/-- Multi-index coefficient extraction on embedded polynomials recovers polynomial coefficients. -/
theorem iteratedCoeff_mvPolynomialToIteratedLaurent {n : ℕ} (f : MvPolynomial (Fin n) R)
    (d : Fin n →₀ ℕ) :
    iteratedCoeff (fun i ↦ (d i : ℤ)) (mvPolynomialToIteratedLaurent R n f) = f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [mvPolynomialToIteratedLaurent_monomial, iteratedCoeff_iteratedMonomial,
      MvPolynomial.coeff_monomial]
    simp [show ((fun i ↦ (e i : ℤ)) = (fun i ↦ (d i : ℤ))) ↔ d = e from
      ⟨fun h ↦ Finsupp.ext fun i ↦ Int.ofNat.inj (congrFun h.symm i), fun h ↦ by subst h; rfl⟩]
  | add p q hp hq =>
    rw [map_add, map_add, show (p + q).coeff d = p.coeff d + q.coeff d from rfl, hp, hq]

/-- The canonical embedding `R[x₀, …, x_{n-1}] →+* IteratedLaurentRing R n` is injective. -/
theorem mvPolynomialToIteratedLaurent_injective (n : ℕ) :
    Function.Injective (mvPolynomialToIteratedLaurent R n) := fun f g h ↦ by
  ext d; rw [← iteratedCoeff_mvPolynomialToIteratedLaurent f d,
    ← iteratedCoeff_mvPolynomialToIteratedLaurent g d, h]

@[simp, grind =] theorem iteratedConstTerm_mvPolynomialToIteratedLaurent {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    iteratedConstTerm (mvPolynomialToIteratedLaurent R n f) = MvPolynomial.constantCoeff f := by
  rw [iteratedConstTerm_eq_iteratedCoeff_zero, MvPolynomial.constantCoeff_eq]
  exact iteratedCoeff_mvPolynomialToIteratedLaurent f 0

section TwoVariableOrderDependence
private theorem iteratedVar_two_zero :
    iteratedVar R 2 0 = (single (0 : ℤ) (single (1 : ℤ) (1 : R) : IteratedLaurentRing R 1) :
      IteratedLaurentRing R 2) := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, iteratedVar_castSucc,
    show (0 : Fin 1) = Fin.last 0 from rfl, iteratedVar_last]; rfl

/-- The expansion `∑_{k ≥ 0} x^{-k-1} y^k` of `(x - y)⁻¹` in `R((x))((y))`. -/
noncomputable def invXSubY : IteratedLaurentRing R 2 :=
  HahnSeries.ofSuppBddBelow
    (fun k : ℤ ↦ if 0 ≤ k then (single (-k - 1) (1 : R) : IteratedLaurentRing R 1) else 0)
    ⟨0, fun k hk ↦ by_contra fun hlt ↦ hk (by simp [show ¬(0 ≤ k) by omega])⟩

/-- The swapped expansion `-∑_{k ≥ 0} y^{-k-1} x^k` of `(x - y)⁻¹` in `R((y))((x))`. -/
noncomputable def invXSubYSwap : IteratedLaurentRing R 2 := -invXSubY

@[simp, grind =] theorem coeff_invXSubY (k : ℤ) :
    (invXSubY (R := R) : (IteratedLaurentRing R 1)⸨X⸩).coeff k =
      if 0 ≤ k then (single (-k - 1) (1 : R) : IteratedLaurentRing R 1) else 0 := rfl

@[simp, grind =] theorem coeff_invXSubYSwap (k : ℤ) :
    (invXSubYSwap (R := R) : (IteratedLaurentRing R 1)⸨X⸩).coeff k =
      if 0 ≤ k then -(single (-k - 1) (1 : R) : IteratedLaurentRing R 1) else 0 := by
  rw [invXSubYSwap, coeff_neg, coeff_invXSubY]; split_ifs <;> simp

/-- Verification `(x - y) * invXSubY = 1` in `R((x))((y))`. -/
theorem x_sub_y_mul_invXSubY : (iteratedVar R 2 0 - iteratedVar R 2 1) * invXSubY (R := R) = 1 := by
  rw [iteratedVar_two_zero, show iteratedVar R 2 1 = single 1 1 from iteratedVar_last 1, sub_mul]
  ext k; rw [coeff_sub, coeff_single_mul, coeff_single_mul, sub_zero, one_mul, coeff_invXSubY,
    coeff_invXSubY, coeff_one]
  by_cases hk0 : k = 0
  · subst hk0; simp [single_mul_single]
  · by_cases hkpos : 0 < k
    · simp only [hk0, ↓reduceIte, show 0 ≤ k by omega, show 0 ≤ k - 1 by omega, single_mul_single,
        one_mul, show (1 : ℤ) + (-k - 1) = -(k - 1) - 1 by ring, sub_self]
    · simp only [hk0, show ¬0 ≤ k by omega, show ¬0 ≤ k - 1 by omega, ↓reduceIte, mul_zero,
        sub_self]

/-- Verification `(x - y) * invXSubYSwap = 1` in `R((y))((x))` (where `x = x₁`, `y = x₀`). -/
theorem x_sub_y_mul_invXSubYSwap :
    (iteratedVar R 2 1 - iteratedVar R 2 0) * invXSubYSwap (R := R) = 1 := by
  rw [invXSubYSwap, mul_neg, ← neg_mul, neg_sub]; exact x_sub_y_mul_invXSubY

theorem iteratedConstTerm_invXSubY :
    iteratedConstTerm (invXSubY (R := R)) = 0 := by
  rw [iteratedConstTerm_succ, constTerm_def, coeff_invXSubY, ite_eq_left le_rfl,
    iteratedConstTerm_succ, constTerm_single]; simp

theorem iteratedConstTerm_invXSubYSwap :
    iteratedConstTerm (invXSubYSwap (R := R)) = 0 := by
  rw [invXSubYSwap, map_neg, iteratedConstTerm_invXSubY, neg_zero]

@[simp, grind =] theorem residue_constTerm_invXSubY :
    residue (constTerm (invXSubY (R := R) : (IteratedLaurentRing R 1)⸨X⸩)) = 1 := by
  simp [constTerm_def, residue_def]

@[simp, grind =] theorem residue_constTerm_invXSubYSwap :
    residue (constTerm (invXSubYSwap (R := R) : (IteratedLaurentRing R 1)⸨X⸩)) = -1 := by
  simp [constTerm_def, residue_def]

theorem iteratedConstTerm_x_mul_invXSubY :
    iteratedConstTerm (iteratedVar R 2 0 * invXSubY (R := R)) = 1 := by
  rw [iteratedVar_two_zero, iteratedConstTerm_succ, constTerm_def, coeff_single_mul, sub_zero,
    coeff_invXSubY, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), single_mul_single,
    iteratedConstTerm_succ, constTerm_single]; simp; rfl

theorem iteratedConstTerm_x_mul_invXSubYSwap :
    iteratedConstTerm (iteratedVar R 2 1 * invXSubYSwap (R := R)) = 0 := by
  rw [show iteratedVar R 2 1 = single 1 1 from iteratedVar_last 1, iteratedConstTerm_succ,
    constTerm_def, coeff_single_mul]; simp

/-- In `R((x))((y))`, the iterated constant term of `(x + y)/(x - y)` equals `1`. -/
theorem iteratedConstTerm_add_mul_invXSubY :
    iteratedConstTerm ((iteratedVar R 2 0 + iteratedVar R 2 1) * invXSubY (R := R)) = 1 := by
  rw [add_mul, map_add, iteratedConstTerm_x_mul_invXSubY,
    show iteratedVar R 2 1 = single 1 1 from iteratedVar_last 1, iteratedConstTerm_succ,
    constTerm_def, coeff_single_mul]; simp

/-- In `R((y))((x))`, the iterated constant term of `(x + y)/(x - y)` equals `-1` (distinct from
`1` whenever `(2 : R) ≠ 0`, demonstrating order-dependence of iterated constant terms). -/
theorem iteratedConstTerm_add_mul_invXSubYSwap :
    iteratedConstTerm ((iteratedVar R 2 1 + iteratedVar R 2 0) * invXSubYSwap (R := R)) = -1 := by
  rw [add_mul, map_add, iteratedConstTerm_x_mul_invXSubYSwap, zero_add, invXSubYSwap, mul_neg,
    map_neg, iteratedConstTerm_x_mul_invXSubY]
end TwoVariableOrderDependence
end IteratedLaurent
end LaurentSeries

namespace MvPolynomial
open LaurentSeries
variable {R : Type u}
/-- Bijection `Fin (n + 1) ≃ Option (Fin n)` sending `Fin.last n ↦ none`, `j.castSucc ↦ some j`. -/
def finLastOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun := Option.elim' (Fin.last n) Fin.castSucc
  left_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv o := by cases o <;> simp

/-- Equivalence `R[x₀, …, xₙ] ≃ₐ[R] (R[x₀, …, x_{n-1}])[xₙ]` peeling off `Fin.last n`. -/
noncomputable def finSuccLastEquiv (R : Type u) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (finLastOptionEquiv n)).trans (optionEquivLeft R (Fin n))

@[simp, grind =] theorem finSuccLastEquiv_X_last [CommSemiring R] (n : ℕ) :
    finSuccLastEquiv R n (X (Fin.last n)) = Polynomial.X := by
  simp [finSuccLastEquiv, finLastOptionEquiv]

@[simp, grind =] theorem finSuccLastEquiv_X_castSucc [CommSemiring R] (n : ℕ) (j : Fin n) :
    finSuccLastEquiv R n (X j.castSucc) = Polynomial.C (X j) := by
  simp [finSuccLastEquiv, finLastOptionEquiv]

@[simp, grind =] theorem finSuccLastEquiv_C [CommSemiring R] (n : ℕ) (r : R) :
    finSuccLastEquiv R n (C r) = Polynomial.C (C r) := by simp [finSuccLastEquiv]
section
variable [CommRing R]
/-- Embedding `f : R[x₀, …, xₙ]` into `IteratedLaurentRing R (n + 1)` equals viewing
`finSuccLastEquiv R n f` as a univariate polynomial over `IteratedLaurentRing R n`. -/
theorem mvPolynomialToIteratedLaurent_succ_eq_polynomial {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : mvPolynomialToIteratedLaurent R (n + 1) f =
      (((Polynomial.map (mvPolynomialToIteratedLaurent R n) (finSuccLastEquiv R n f) :
          Polynomial (IteratedLaurentRing R n)) : PowerSeries (IteratedLaurentRing R n)) :
        IteratedLaurentRing R (n + 1)) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [mvPolynomialToIteratedLaurent_C, finSuccLastEquiv_C, Polynomial.map_C,
      mvPolynomialToIteratedLaurent_C, Polynomial.coe_C, ofPowerSeries_C]; rfl
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.coe_mul, map_mul, hp]; congr 1
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [mvPolynomialToIteratedLaurent_X, finSuccLastEquiv_X_last, Polynomial.map_X,
        Polynomial.coe_X, ofPowerSeries_X, iteratedVar_last]
    · rw [mvPolynomialToIteratedLaurent_X, finSuccLastEquiv_X_castSucc, Polynomial.map_C,
        mvPolynomialToIteratedLaurent_X, Polynomial.coe_C, ofPowerSeries_C, iteratedVar_castSucc]

/-- Recursive Parshin admissibility predicate on `MvPolynomial (Fin n) R`. -/
def IsAdmissibleMvPoly : ∀ {n : ℕ}, MvPolynomial (Fin n) R → Prop
  | 0, g => IsUnit (constantCoeff g)
  | n + 1, g => ∃ k : ℕ, IsAdmissibleMvPoly ((finSuccLastEquiv R n g).coeff k) ∧
      ∀ j < k, IsNilpotent ((finSuccLastEquiv R n g).coeff j)

@[simp, grind =] theorem isAdmissibleMvPoly_zero_iff (g : MvPolynomial (Fin 0) R) :
    IsAdmissibleMvPoly g ↔ IsUnit (constantCoeff g) := Iff.rfl

@[simp, grind =] theorem isAdmissibleMvPoly_succ_iff {n : ℕ} (g : MvPolynomial (Fin (n + 1)) R) :
    IsAdmissibleMvPoly g ↔ ∃ k : ℕ, IsAdmissibleMvPoly ((finSuccLastEquiv R n g).coeff k) ∧
      ∀ j < k, IsNilpotent ((finSuccLastEquiv R n g).coeff j) := Iff.rfl

private theorem mvPolynomialToIteratedLaurent_zero_eq_constantCoeff (g : MvPolynomial (Fin 0) R) :
    mvPolynomialToIteratedLaurent R 0 g = constantCoeff g := by
  induction g using MvPolynomial.induction_on with
  | C _ => rw [mvPolynomialToIteratedLaurent_C, iteratedC_zero, constantCoeff_C]
  | add _ _ hp hq => simp [hp, hq] | mul_X _ i => exact Fin.elim0 i

/-- Every Parshin-admissible polynomial over `R` maps to a unit in `IteratedLaurentRing R n`. -/
theorem isUnit_mvPolynomialToIteratedLaurent_of_isAdmissibleMvPoly :
    ∀ {n : ℕ} {g : MvPolynomial (Fin n) R},
      IsAdmissibleMvPoly g → IsUnit (mvPolynomialToIteratedLaurent R n g)
  | 0, _, hg => by rwa [mvPolynomialToIteratedLaurent_zero_eq_constantCoeff]
  | n + 1, g, ⟨k, hk, hnil⟩ => by
    rw [mvPolynomialToIteratedLaurent_succ_eq_polynomial]
    exact isUnit_coe_polynomial_of_isUnit_coeff_of_forall_lt_isNilpotent (k := k)
      (by rw [Polynomial.coeff_map]
          exact isUnit_mvPolynomialToIteratedLaurent_of_isAdmissibleMvPoly hk)
      fun j hj ↦ by rw [Polynomial.coeff_map]; exact (hnil j hj).map _

/-- Over `R` with preconnected prime spectrum, every polynomial mapping to a unit in
`IteratedLaurentRing R n` is Parshin-admissible. -/
theorem isAdmissibleMvPoly_of_isUnit_mvPolynomialToIteratedLaurent
    [PreconnectedSpace (PrimeSpectrum R)] : ∀ {n : ℕ} {g : MvPolynomial (Fin n) R},
      IsUnit (mvPolynomialToIteratedLaurent R n g) → IsAdmissibleMvPoly g
  | 0, _, hg => by
    rwa [isAdmissibleMvPoly_zero_iff, ← mvPolynomialToIteratedLaurent_zero_eq_constantCoeff]
  | n + 1, g, hg => by
    rw [mvPolynomialToIteratedLaurent_succ_eq_polynomial, isUnit_coe_polynomial_iff] at hg
    obtain ⟨k, hku, hknil⟩ := hg
    refine ⟨k, isAdmissibleMvPoly_of_isUnit_mvPolynomialToIteratedLaurent
      (by rwa [Polynomial.coeff_map] at hku), fun j hj ↦ ?_⟩
    obtain ⟨m, hm⟩ := by have h := hknil j hj; rwa [Polynomial.coeff_map] at h
    exact ⟨m, mvPolynomialToIteratedLaurent_injective n (by rwa [map_pow, map_zero])⟩

/-- Sharp Parshin admissibility equivalence over any commutative ring `R` with preconnected prime
spectrum (including every integral domain). -/
theorem isUnit_mvPolynomialToIteratedLaurent_iff [PreconnectedSpace (PrimeSpectrum R)] {n : ℕ}
    (g : MvPolynomial (Fin n) R) :
    IsUnit (mvPolynomialToIteratedLaurent R n g) ↔ IsAdmissibleMvPoly g :=
  ⟨isAdmissibleMvPoly_of_isUnit_mvPolynomialToIteratedLaurent,
    isUnit_mvPolynomialToIteratedLaurent_of_isAdmissibleMvPoly⟩

/-- Over any commutative ring `R`, a polynomial with unit constant term is Parshin-admissible. -/
theorem isAdmissibleMvPoly_of_isUnit_constantCoeff :
    ∀ {n : ℕ} {g : MvPolynomial (Fin n) R}, IsUnit (constantCoeff g) → IsAdmissibleMvPoly g
  | 0, _, hg => hg
  | n + 1, g, hg => by
    have h0 : ∀ f : MvPolynomial (Fin (n + 1)) R,
        constantCoeff ((finSuccLastEquiv R n f).coeff 0) = constantCoeff f := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C _ => simp | add _ _ hp hq => simp [hp, hq]
      | mul_X _ i _ => refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
    exact ⟨0, isAdmissibleMvPoly_of_isUnit_constantCoeff (h0 g ▸ hg),
      fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
end
/-- Over `ℤ`, the variable `X 0` is Parshin-admissible while the constant `2` is not. -/
theorem isAdmissibleMvPoly_witnesses_int :
    IsAdmissibleMvPoly (X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ∧
      ¬ IsAdmissibleMvPoly (C (2 : ℤ) : MvPolynomial (Fin 1) ℤ) := by
  refine ⟨⟨1, ?_, fun j hj ↦ ?_⟩, fun ⟨k, hk, _⟩ ↦ ?_⟩
  · rw [show (0 : Fin 1) = Fin.last 0 from rfl, finSuccLastEquiv_X_last]; simp
  · rw [show j = 0 by omega, show (0 : Fin 1) = Fin.last 0 from rfl, finSuccLastEquiv_X_last]; simp
  · rw [finSuccLastEquiv_C, Polynomial.coeff_C, isAdmissibleMvPoly_zero_iff] at hk
    split_ifs at hk
    · rw [constantCoeff_C] at hk; exact (by decide : ¬ IsUnit (2 : ℤ)) hk
    · simp at hk

/-- Counterexample to unrestricted necessity over reducible rings: over `ZMod 6`, `2 + 3 X₀`
embeds as a unit of `(ZMod 6)⸨X⸩` with inverse `2 + 3 X₀⁻¹`. -/
theorem isUnit_zmod6_two_add_three_X :
    IsUnit (mvPolynomialToIteratedLaurent (ZMod 6) 1 (C (2 : ZMod 6) + C 3 * X 0)) := by
  rw [show mvPolynomialToIteratedLaurent (ZMod 6) 1 (C (2 : ZMod 6) + C 3 * X 0) =
      (single 0 (2 : ZMod 6) + single 1 3 : IteratedLaurentRing (ZMod 6) 1) by
    rw [map_add, map_mul, mvPolynomialToIteratedLaurent_C, mvPolynomialToIteratedLaurent_C,
      mvPolynomialToIteratedLaurent_X, show (0 : Fin 1) = Fin.last 0 from rfl, iteratedVar_last]
    change single 0 2 + single 0 3 * single 1 1 = _; rw [single_mul_single, zero_add, mul_one]]
  refine isUnit_iff_exists_inv.mpr ⟨(single 0 (2 : ZMod 6) + single (-1) 3 :
    IteratedLaurentRing (ZMod 6) 1), ?_⟩
  rw [add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
    single_mul_single, zero_add, add_neg_cancel, show (2 : ZMod 6) * 2 = 4 by decide,
    show (2 : ZMod 6) * 3 = 0 by decide, show (3 : ZMod 6) * 2 = 0 by decide,
    show (3 : ZMod 6) * 3 = 3 by decide, map_zero, map_zero, add_zero, zero_add, ← single_add,
    show (4 : ZMod 6) + 3 = 1 by decide, single_zero_one]

/-- Over `ZMod 6`, `2 + 3 X₀` is not Parshin-admissible. -/
theorem not_isAdmissibleMvPoly_zmod6_two_add_three_X :
    ¬ IsAdmissibleMvPoly (C (2 : ZMod 6) + C 3 * X (0 : Fin 1)) := by
  rintro ⟨k, hk, _⟩
  let q : Polynomial (MvPolynomial (Fin 0) (ZMod 6)) :=
    Polynomial.C (C 2) + Polynomial.C (C 3) * Polynomial.X
  rw [show finSuccLastEquiv (ZMod 6) 0 (C (2 : ZMod 6) + C 3 * X 0) = q by
    rw [map_add, map_mul, finSuccLastEquiv_C, finSuccLastEquiv_C,
      show (0 : Fin 1) = Fin.last 0 from rfl, finSuccLastEquiv_X_last]] at hk
  rcases k with _ | _ | k
  · exact (by decide : ¬ IsUnit (2 : ZMod 6)) (by simpa [q] using hk)
  · exact (by decide : ¬ IsUnit (3 : ZMod 6)) (by simpa [q] using hk)
  · exact (by decide : ¬ IsUnit (0 : ZMod 6)) (by simpa [q, Polynomial.coeff_mul_X] using hk)
end MvPolynomial
namespace LaurentSeries
section BinomialAndParshin

private noncomputable abbrev uZPow {M : Type*} [Monoid M] (u : Mˣ) (z : ℤ) : M := (u ^ z : Mˣ)

private theorem uZPow_add {M : Type*} [Monoid M] (u : Mˣ) (a b : ℤ) :
    uZPow u (a + b) = uZPow u a * uZPow u b := by rw [uZPow, zpow_add, Units.val_mul]

private theorem uZPow_neg_one_eq {M : Type*} [CommMonoid M] (u : Mˣ) {v : M}
    (h : (u : M) * v = 1) : uZPow u (-1) = v := by
  rw [uZPow, zpow_neg_one, ← mul_one (u⁻¹ : Mˣ).val, ← h, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

private theorem intCast_ringChoose_neg_one {R : Type*} [CommRing R] (k : ℕ) :
    ((Ring.choose (-1 : ℤ) k : ℤ) : R) = (-1 : R) ^ k := by
  rw [Ring.choose_neg, show (1 : ℤ) + (k : ℤ) - 1 = (k : ℤ) by ring, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, Units.smul_def, smul_eq_mul, mul_one, Int.cast_negOnePow_natCast]

private theorem coeff_one_sub_single_one_pow {A : Type*} [CommRing A] (q : A) (m : ℕ) (a : ℤ) :
    ((1 - single (1 : ℤ) q) ^ m).coeff a =
      if 0 ≤ a then (Nat.choose m a.toNat : A) * (-q) ^ a.toNat else 0 := by
  rw [show (1 - single (1 : ℤ) q : A⸨X⸩) ^ m = ((PowerSeries.rescale (-q)
      (((1 + Polynomial.X : Polynomial A) ^ m : Polynomial A) : A⟦X⟧) : A⟦X⟧) : A⸨X⸩) by
    rw [Polynomial.coe_pow, map_pow, map_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, map_add, map_one, PowerSeries.rescale_X, map_add, map_one, map_mul,
      ofPowerSeries_C, ofPowerSeries_X]
    change (1 - single 1 q) ^ m = (1 + single 0 (-q) * single 1 1) ^ m
    rw [single_mul_single, zero_add, mul_one, single_neg, sub_eq_add_neg], PowerSeries.coeff_coe]
  by_cases ha : 0 ≤ a
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ (h ha).elim),
      Int.natAbs_natCast, Int.toNat_natCast, PowerSeries.coeff_rescale, Polynomial.coeff_coe,
      Polynomial.coeff_one_add_X_pow, mul_comm]
  · simp [ha, not_le.mp ha]

section UnivariateBinomial
variable {R : Type*} [CommRing R]

/-- Explicit formal Laurent series `(1 - c X)^{-(k+1)} = ∑_{n ≥ 0} Nat.choose (k + n) k * c^n X^n`
in `R⸨X⸩`. -/
noncomputable def invOneSubCMulXPow (c : R) (k : ℕ) : R⸨X⸩ :=
  ((PowerSeries.rescale c (PowerSeries.invOneSubPow R (k + 1) : R⟦X⟧) : R⟦X⟧) : R⸨X⸩)

@[simp, grind =] theorem coeff_invOneSubCMulXPow_nat (c : R) (k n : ℕ) :
    (invOneSubCMulXPow c k).coeff (n : ℤ) = c ^ n * (Nat.choose (k + n) k : R) := by
  rw [invOneSubCMulXPow, ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]

@[simp, grind =] theorem coeff_invOneSubCMulXPow_neg (c : R) (k : ℕ) {m : ℤ} (hm : m < 0) :
    (invOneSubCMulXPow c k).coeff m = 0 := by simp [invOneSubCMulXPow, PowerSeries.coeff_coe, hm]

/-- Verification `(1 - c X)^(k + 1) * invOneSubCMulXPow c k = 1` in `R⸨X⸩`. -/
theorem one_sub_C_mul_X_pow_mul_invOneSubCMulXPow (c : R) (k : ℕ) :
    (1 - single (1 : ℤ) c) ^ (k + 1) * invOneSubCMulXPow c k = 1 := by
  rw [show (1 - single (1 : ℤ) c : R⸨X⸩) = ((PowerSeries.rescale c (1 - PowerSeries.X : R⟦X⟧) :
      R⟦X⟧) : R⸨X⸩) by
    rw [map_sub, map_one, PowerSeries.rescale_X, map_sub, map_one, map_mul, ofPowerSeries_C,
      ofPowerSeries_X]
    change 1 - single 1 c = 1 - single 0 c * single 1 1; rw [single_mul_single, zero_add, mul_one],
    invOneSubCMulXPow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_comm,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, map_one, map_one]

/-- Explicit formal Laurent series `(X⁻¹ - c)^{-(k+1)} = X^{k+1} * (1 - c X)^{-(k+1)}` in `R⸨X⸩`. -/
noncomputable def invXInvSubCPow (c : R) (k : ℕ) : R⸨X⸩ :=
  single ((k + 1 : ℕ) : ℤ) 1 * invOneSubCMulXPow c k

/-- Verification `(X⁻¹ - c)^(k + 1) * invXInvSubCPow c k = 1` in `R⸨X⸩`. -/
theorem X_inv_sub_C_pow_mul_invXInvSubCPow (c : R) (k : ℕ) :
    (single (-1 : ℤ) (1 : R) - C c) ^ (k + 1) * invXInvSubCPow c k = 1 := by
  rw [show (single (-1 : ℤ) (1 : R) - C c : R⸨X⸩) = single (-1 : ℤ) 1 * (1 - single 1 c) by
      rw [mul_sub, mul_one, single_mul_single, neg_add_cancel, one_mul]; rfl,
    mul_pow, single_pow, one_pow, invXInvSubCPow, mul_mul_mul_comm, single_mul_single,
    one_mul, one_sub_C_mul_X_pow_mul_invOneSubCMulXPow,
    show (k + 1) • (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = 0 by simp, single_zero_one, one_mul]

@[simp, grind =] theorem constTerm_invOneSubCMulXPow_mul_single_neg (c : R) (k r : ℕ) :
    constTerm (invOneSubCMulXPow c k * single (-(r : ℤ)) 1) =
      c ^ r * (Nat.choose (k + r) k : R) := by
  rw [constTerm_def, mul_comm, coeff_single_mul, zero_sub, neg_neg, one_mul,
    coeff_invOneSubCMulXPow_nat]

/-- Constant term of `(X - c)^{-1} * X^{-(r-1)}` in `R⸨X⸩` for a unit `c : Rˣ` and `r ≥ 1`. -/
theorem constTerm_inv_X_sub_C_mul_single (c : Rˣ) {r : ℕ} (hr : 1 ≤ r) :
    constTerm (C (-((c⁻¹ : Rˣ) : R)) * invOneSubCMulXPow ((c⁻¹ : Rˣ) : R) 0 *
        single (1 - (r : ℤ)) 1) =
      ((Ring.choose (-1 : ℤ) (r - 1) : ℤ) : R) * ((((-c : Rˣ) ^ (-(r : ℤ)) : Rˣ) : R)) := by
  rw [constTerm_def, mul_assoc, C_mul_eq_smul, coeff_smul, smul_eq_mul,
    mul_comm (invOneSubCMulXPow _ 0), coeff_single_mul, zero_sub, neg_sub, one_mul,
    show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, coeff_invOneSubCMulXPow_nat, zero_add,
    Nat.choose_zero_right, Nat.cast_one, mul_one, intCast_ringChoose_neg_one,
    show ((((-c : Rˣ) ^ (-(r : ℤ)) : Rˣ) : R)) = (-1 : R) ^ r * ((c⁻¹ : Rˣ) : R) ^ r by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        show (-c : Rˣ)⁻¹ = (-1 : Rˣ) * c⁻¹ by ext; simp, Units.val_mul, mul_pow]; simp,
    show (-1 : R) ^ r * ((c⁻¹ : Rˣ) : R) ^ r =
      (-1 : R) ^ (r - 1) * (-1 : R) * (((c⁻¹ : Rˣ) : R) ^ (r - 1) * ((c⁻¹ : Rˣ) : R)) by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [pow_succ, pow_succ]]
  have hsq : (-1 : R) ^ (r - 1) * (-1 : R) ^ (r - 1) = 1 := by rw [← mul_pow]; simp
  linear_combination (-((c⁻¹ : Rˣ) : R) ^ (r - 1) * ((c⁻¹ : Rˣ) : R)) * hsq.symm

/-- Exact binomial constant-term formula for `(X - c)^{m-1} * X^{1-r}` in `R⸨X⸩` for `m ≥ 1`,
`r ≥ 1`, and any unit `c : Rˣ`. -/
theorem constTerm_X_sub_C_pow_mul_single (c : Rˣ) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    constTerm ((single (1 : ℤ) (1 : R) - C (c : R)) ^ (m - 1) * single (1 - (r : ℤ)) 1) =
      ((Ring.choose ((m : ℤ) - 1) (r - 1) : ℤ) : R) *
        ((((-c : Rˣ) ^ ((m : ℤ) - (r : ℤ)) : Rˣ) : R)) := by
  rw [show (single (1 : ℤ) (1 : R) - C (c : R)) ^ (m - 1) =
      C ((-(c : R)) ^ (m - 1)) * (1 - single (1 : ℤ) ((c⁻¹ : Rˣ) : R)) ^ (m - 1) by
    rw [map_pow, ← mul_pow]; congr 1
    rw [mul_sub, mul_one, C_apply, C_apply, single_mul_single, zero_add, neg_mul, Units.mul_inv,
      single_neg, single_neg]; abel, mul_assoc, constTerm_C_mul, constTerm_def,
    mul_comm ((1 - single (1 : ℤ) ((c⁻¹ : Rˣ) : R)) ^ (m - 1)), coeff_single_mul, zero_sub,
    neg_sub, one_mul, coeff_one_sub_single_one_pow,
    ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), show ((r : ℤ) - 1).toNat = r - 1 by omega,
    show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast, Int.cast_natCast]
  by_cases hrm : r ≤ m
  · rw [show (m : ℤ) - (r : ℤ) = ((m - r : ℕ) : ℤ) by omega, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_neg, show (-(c : R)) ^ (m - r) =
        (-(c : R)) ^ (m - 1) * (-((c⁻¹ : Rˣ) : R)) ^ (r - 1) by
      rw [show m - 1 = (m - r) + (r - 1) by omega, pow_add, mul_assoc, ← mul_pow]; simp]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero, zero_mul]
end UnivariateBinomial

section ParshinCellPartition
variable {R : Type u} [CommRing R]

/-- For `i ≠ j` and a unit `c : Rˣ`, `xᵢ - c xⱼ` is invertible in `IteratedLaurentRing R k`. -/
theorem isUnit_iteratedVar_sub : ∀ {k : ℕ} (c : Rˣ) {i j : Fin k}, i ≠ j →
      IsUnit (iteratedVar R k i - iteratedC R k (c : R) * iteratedVar R k j)
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, c, i, j, hij => by
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' =>
        rw [iteratedVar_last, iteratedC_succ, iteratedVar_castSucc, ← map_mul]
        refine isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := 0) ?_ fun m hm ↦ ?_
        · rw [coeff_sub, coeff_single_of_ne (by omega), C_apply, coeff_single_same, zero_sub]
          exact ((Units.map (iteratedC R k).toMonoidHom c * iteratedVarUnit R j').isUnit).neg
        · rw [coeff_sub, coeff_single_of_ne (by omega), C_apply, coeff_single_of_ne hm.ne,
            sub_self]; exact IsNilpotent.zero
    | cast i' => induction j using Fin.lastCases with
      | last =>
        rw [iteratedVar_castSucc, iteratedVar_last, iteratedC_succ]
        refine isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := 0) ?_ fun m hm ↦ ?_
        · rw [coeff_sub, C_apply, coeff_single_same, C_mul_eq_smul, coeff_smul,
            coeff_single_of_ne (by omega), smul_zero, sub_zero]; exact isUnit_iteratedVar k i'
        · rw [coeff_sub, C_apply, coeff_single_of_ne hm.ne, C_mul_eq_smul, coeff_smul,
            coeff_single_of_ne (by omega), smul_zero, sub_zero]; exact IsNilpotent.zero
      | cast j' =>
        rw [iteratedVar_castSucc, iteratedVar_castSucc, iteratedC_succ, ← map_mul, ← map_sub]
        exact (isUnit_iteratedVar_sub c fun h ↦ hij (congrArg Fin.castSucc h)).map C

/-- For `i ≠ j` and a unit `c : Rˣ`, `xᵢ - c xⱼ` bundled as a unit of `IteratedLaurentRing R n`. -/
noncomputable def iteratedVarSubUnit {n : ℕ} (c : Rˣ) {i j : Fin n} (hij : i ≠ j) :
    (IteratedLaurentRing R n)ˣ := (isUnit_iteratedVar_sub c hij).unit

@[simp, grind =] theorem val_iteratedVarSubUnit {n : ℕ} (c : Rˣ) {i j : Fin n} (hij : i ≠ j) :
    ((iteratedVarSubUnit c hij : (IteratedLaurentRing R n)ˣ) : IteratedLaurentRing R n) =
      iteratedVar R n i - iteratedC R n (c : R) * iteratedVar R n j := IsUnit.unit_spec _

/-- The `j`-th Parshin cell `{m ∈ S | m j = 0 ∧ ∀ i < j, r i ≤ m i}`. -/
def parshinCell {n : ℕ} (S : Finset (Fin n → ℕ)) (r : Fin n → ℕ) (j : Fin n) :
    Finset (Fin n → ℕ) := S.filter fun m ↦ m j = 0 ∧ ∀ i < j, r i ≤ m i

@[simp, grind =] theorem mem_parshinCell {n : ℕ} {S : Finset (Fin n → ℕ)} {r : Fin n → ℕ}
    {j : Fin n} {m : Fin n → ℕ} :
    m ∈ parshinCell S r j ↔ m ∈ S ∧ m j = 0 ∧ ∀ i < j, r i ≤ m i := by simp [parshinCell]

/-- Whenever `r i ≥ 1` for all `i`, the Parshin cells `parshinCell S r j` are pairwise disjoint. -/
theorem pairwise_disjoint_parshinCell {n : ℕ} (S : Finset (Fin n → ℕ)) {r : Fin n → ℕ}
    (hr : ∀ i, 1 ≤ r i) : Pairwise fun j₁ j₂ : Fin n ↦
      Disjoint (parshinCell S r j₁) (parshinCell S r j₂) := fun j₁ j₂ hne ↦
  Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
    rw [mem_parshinCell] at hm₁ hm₂; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hm₂.2.2 j₁ hlt; have := hr j₁; omega
    · have := hm₁.2.2 j₂ hgt; have := hr j₂; omega

/-- The union of `parshinCell S r j` over `j : Fin n` equals the boundary subset of `S`. -/
theorem biUnion_parshinCell {n : ℕ} (S : Finset (Fin n → ℕ)) (r : Fin n → ℕ) :
    Finset.univ.biUnion (parshinCell S r) = S.filter fun m ↦
      (∃ j : Fin n, m j = 0) ∧ ∀ i : Fin n, (∀ k ≤ i, m k ≠ 0) → r i ≤ m i := by
  ext m; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_parshinCell,
    Finset.mem_filter]
  refine ⟨fun ⟨j, hmS, hmj, hlt⟩ ↦
      ⟨hmS, ⟨j, hmj⟩, fun i hi ↦ hlt i (lt_of_not_ge fun hge ↦ hi j hge hmj)⟩,
    fun ⟨hmS, ⟨j₀, hj₀⟩, hpre⟩ ↦ ?_⟩
  classical
  let Z := Finset.univ.filter fun i : Fin n ↦ m i = 0
  have hZ : Z.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  exact ⟨Z.min' hZ, hmS, (Finset.mem_filter.mp (Finset.min'_mem Z hZ)).2, fun i hij ↦
    hpre i fun k hki hmk ↦ not_lt_of_ge
      ((Finset.min'_le Z k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩)).trans hki) hij⟩

/-- The rational summand `∏_{i ≠ j} (xᵢ - (pᵢ pⱼ⁻¹) xⱼ)^{mᵢ - 1} xᵢ^{1 - rᵢ} * xⱼ^{-rⱼ}` in
`IteratedLaurentRing R n`. -/
noncomputable def parshinConeTerm {n : ℕ} (p : Fin n → Rˣ) (r m : Fin n → ℕ) (j : Fin n) :
    IteratedLaurentRing R n :=
  ∏ i : Fin n, if h : i = j then ((iteratedVarUnit R j ^ (-(r j : ℤ)) :
      (IteratedLaurentRing R n)ˣ) : IteratedLaurentRing R n)
    else ((iteratedVarSubUnit (p i * (p j)⁻¹) h ^ ((m i : ℤ) - 1) :
      (IteratedLaurentRing R n)ˣ) : IteratedLaurentRing R n) *
      ((iteratedVarUnit R i ^ (1 - (r i : ℤ)) : (IteratedLaurentRing R n)ˣ) :
        IteratedLaurentRing R n)

private noncomputable def parshinBinomTerm (c : Rˣ) (m r : ℕ) : R :=
  ((Ring.choose ((m : ℤ) - 1) (r - 1) : ℤ) : R) * uZPow c ((m : ℤ) - (r : ℤ))

private noncomputable def parshinInnerFactor {k : ℕ} (c : Rˣ) (i : Fin k) (m r : ℕ) :
    IteratedLaurentRing R (k + 1) :=
  uZPow (iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last i)) ((m : ℤ) - 1) *
    uZPow (iteratedVarUnit R i.castSucc) (1 - (r : ℤ))

private noncomputable def parshinProd {k : ℕ} (p : Fin k → Rˣ) (r m : Fin k → ℕ) (j : Fin k)
    (e : ℤ) : IteratedLaurentRing R k :=
  ∏ i : Fin k, if h : i = j then uZPow (iteratedVarUnit R j) e
    else uZPow (iteratedVarSubUnit (p i * (p j)⁻¹) h) ((m i : ℤ) - 1) *
      uZPow (iteratedVarUnit R i) (1 - (r i : ℤ))

private theorem uZPow_iteratedVarUnit_castSucc {k : ℕ} (i : Fin k) (z : ℤ) :
    uZPow (iteratedVarUnit R (n := k + 1) i.castSucc) z = C (uZPow (iteratedVarUnit R i) z) := by
  rw [uZPow, show iteratedVarUnit R (n := k + 1) i.castSucc = constUnit (iteratedVarUnit R i) by
    simp [iteratedVarUnit], ← map_zpow, constUnit_def, Units.coe_map]; rfl

private theorem uZPow_iteratedVarUnit_last {k : ℕ} (z : ℤ) :
    uZPow (iteratedVarUnit R (n := k + 1) (Fin.last k)) z =
      (single z (1 : IteratedLaurentRing R k) : IteratedLaurentRing R (k + 1)) := by
  rw [uZPow, show iteratedVarUnit R (n := k + 1) (Fin.last k) =
    singleUnit (IteratedLaurentRing R k) 1 by simp [iteratedVarUnit],
    singleUnit_zpow, val_singleUnit, mul_one]

private theorem iteratedConstTerm_iteratedC_mul : ∀ {l : ℕ} (c : R) (f : IteratedLaurentRing R l),
      iteratedConstTerm (iteratedC R l c * f) = c * iteratedConstTerm f
  | 0, _, _ => rfl
  | l + 1, c, f => by
    rw [iteratedC_succ, iteratedConstTerm_succ, constTerm_C_mul,
      iteratedConstTerm_iteratedC_mul, iteratedConstTerm_succ]

private theorem constTerm_last_parshin_factor {k : ℕ} (c : Rˣ) (j : Fin k) (m_last : ℕ)
    {r_last : ℕ} (hr : 1 ≤ r_last) :
    constTerm ((uZPow (iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last j).symm)
          ((m_last : ℤ) - 1) * uZPow (iteratedVarUnit R (Fin.last k)) (1 - (r_last : ℤ)) :
        (IteratedLaurentRing R k)⸨X⸩)) =
      iteratedC R k (parshinBinomTerm (-c) m_last r_last) *
        uZPow (iteratedVarUnit R j) ((m_last : ℤ) - (r_last : ℤ)) := by
  let a : (IteratedLaurentRing R k)ˣ :=
    Units.map (iteratedC R k).toMonoidHom c * iteratedVarUnit R j
  have hbase : ((iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last j).symm :
      (IteratedLaurentRing R (k + 1))ˣ) : (IteratedLaurentRing R k)⸨X⸩) = single 1 1 - C a.val := by
    rw [val_iteratedVarSubUnit, iteratedVar_last, iteratedC_succ, iteratedVar_castSucc, ← map_mul]
    rfl
  have hneg_a : uZPow (-a) ((m_last : ℤ) - (r_last : ℤ)) =
      iteratedC R k (uZPow (-c) ((m_last : ℤ) - (r_last : ℤ))) *
        uZPow (iteratedVarUnit R j) ((m_last : ℤ) - (r_last : ℤ)) := by
    rw [uZPow, show (-a : (IteratedLaurentRing R k)ˣ) =
      Units.map (iteratedC R k).toMonoidHom (-c) * iteratedVarUnit R j by ext; simp [a],
      mul_zpow, Units.val_mul, ← map_zpow]; rfl
  rw [uZPow_iteratedVarUnit_last, parshinBinomTerm]
  rcases Nat.eq_zero_or_pos m_last with rfl | hmpos
  · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring,
      show uZPow (iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last j).symm) (-1) =
        C (-(a⁻¹ : (IteratedLaurentRing R k)ˣ).val) * invOneSubCMulXPow (a⁻¹ : _).val 0 from
      uZPow_neg_one_eq _ (by
        rw [hbase, ← mul_assoc, show (single (1 : ℤ) (1 : IteratedLaurentRing R k) - C a.val) *
            C (-(a⁻¹ : (IteratedLaurentRing R k)ˣ).val) = 1 - single 1 (a⁻¹ : _).val by
          rw [sub_mul, ← map_mul, show a.val * -(a⁻¹ : (IteratedLaurentRing R k)ˣ).val = -1 by simp,
            show (C (-1 : IteratedLaurentRing R k) : (IteratedLaurentRing R k)⸨X⸩) = -1 by simp,
            sub_neg_eq_add, add_comm]
          change 1 + single 1 1 * single 0 _ = 1 - single 1 _
          rw [single_mul_single, add_zero, one_mul, single_neg, sub_eq_add_neg]]
        simpa using one_sub_C_mul_X_pow_mul_invOneSubCMulXPow (a⁻¹ : _).val 0),
      constTerm_inv_X_sub_C_mul_single a hr, map_mul, map_intCast, mul_assoc]
    simp only [Nat.cast_zero, zero_sub] at hneg_a ⊢; exact congrArg (_ * ·) hneg_a
  · rw [show (m_last : ℤ) - 1 = ((m_last - 1 : ℕ) : ℤ) by omega, uZPow, zpow_natCast,
      Units.val_pow_eq_pow_val, hbase, constTerm_X_sub_C_pow_mul_single a hmpos hr, map_mul,
      map_intCast, mul_assoc, show ((m_last - 1 : ℕ) : ℤ) = (m_last : ℤ) - 1 by omega]
    exact congrArg (_ * ·) hneg_a

private theorem coeff_inner_parshin_factor {k : ℕ} (c : Rˣ) (i : Fin k) (m r : ℕ) (a : ℤ) :
    ((parshinInnerFactor c i m r : (IteratedLaurentRing R k)⸨X⸩).coeff a) =
      if 0 ≤ a then iteratedC R k (((Ring.choose ((m : ℤ) - 1) a.toNat : ℤ) : R) *
        (-(c : R)) ^ a.toNat) * uZPow (iteratedVarUnit R i) ((m : ℤ) - (r : ℤ) - a) else 0 := by
  let cA : IteratedLaurentRing R k := iteratedC R k (c : R)
  let xi : (IteratedLaurentRing R k)ˣ := iteratedVarUnit R i
  let q : IteratedLaurentRing R k := cA * (xi⁻¹ : _).val
  let tail : (IteratedLaurentRing R k)⸨X⸩ :=
    if m = 0 then invOneSubCMulXPow q 0 else (1 - single (1 : ℤ) q) ^ (m - 1)
  have hsub : ((iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last i) :
      (IteratedLaurentRing R (k + 1))ˣ) : (IteratedLaurentRing R k)⸨X⸩) =
      C xi.val * (1 - single 1 q) := by
    rw [val_iteratedVarSubUnit, iteratedVar_castSucc, iteratedVar_last, iteratedC_succ, mul_sub,
      mul_one]; congr 1; change single 0 cA * single 1 1 = single 0 xi.val * single 1 q
    rw [single_mul_single, single_mul_single, zero_add, mul_one]; congr 1; simp [q, mul_comm]
  have hcomb : (parshinInnerFactor c i m r : (IteratedLaurentRing R k)⸨X⸩) =
      C (uZPow xi ((m : ℤ) - (r : ℤ))) * tail := by
    rw [parshinInnerFactor, show uZPow (iteratedVarSubUnit (n := k + 1) c (Fin.castSucc_ne_last i))
        ((m : ℤ) - 1) = C (uZPow xi ((m : ℤ) - 1)) * tail by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [Nat.cast_zero, zero_sub, show tail = invOneSubCMulXPow q 0 by simp [tail]]
        refine uZPow_neg_one_eq _ ?_; rw [hsub, uZPow, zpow_neg_one, mul_mul_mul_comm, ← map_mul,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
        simpa using one_sub_C_mul_X_pow_mul_invOneSubCMulXPow q 0
      · rw [show tail = (1 - single 1 q) ^ (m - 1) by simp [tail, hmpos.ne'],
          show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, uZPow, uZPow, zpow_natCast, zpow_natCast,
          Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hsub, mul_pow, ← map_pow],
      uZPow_iteratedVarUnit_castSucc, mul_right_comm, ← map_mul, ← uZPow_add,
      show ((m : ℤ) - 1) + (1 - (r : ℤ)) = (m : ℤ) - (r : ℤ) by ring]
  have htail : tail.coeff a = if 0 ≤ a then
      ((Ring.choose ((m : ℤ) - 1) a.toNat : ℤ) : IteratedLaurentRing R k) * (-q) ^ a.toNat
    else 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [show tail = invOneSubCMulXPow q 0 by simp [tail]]; by_cases ha : 0 ≤ a
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha; simp [intCast_ringChoose_neg_one, ← mul_pow]
      · simp [ha, coeff_invOneSubCMulXPow_neg _ _ (not_le.mp ha)]
    · rw [show tail = (1 - single 1 q) ^ (m - 1) by simp [tail, hmpos.ne'],
        coeff_one_sub_single_one_pow, show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
        Ring.choose_natCast, Int.cast_natCast]
  rw [hcomb, C_mul_eq_smul, coeff_smul, smul_eq_mul, htail]; by_cases ha : 0 ≤ a
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, map_mul, map_intCast, map_pow,
      map_neg, show (-q) ^ n = (-cA) ^ n * uZPow xi (-(n : ℤ)) by
        rw [show -q = (-cA) * (xi⁻¹ : _).val by simp [q, neg_mul], mul_pow,
          ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg],
      show (m : ℤ) - (r : ℤ) - (n : ℤ) = ((m : ℤ) - (r : ℤ)) + (-(n : ℤ)) by ring, uZPow_add]
    change uZPow xi _ * (_ * (_ * uZPow xi _)) = _ * (-cA) ^ n * (uZPow xi _ * uZPow xi _); ring
  · simp [ha]

private theorem mapRingHom_C_parshinInnerFactor {l : ℕ} (c : Rˣ) (i : Fin l) (m r : ℕ) :
    parshinInnerFactor c i.castSucc m r = mapRingHom (C : IteratedLaurentRing R l →+*
      IteratedLaurentRing R (l + 1)) (parshinInnerFactor c i m r) := by
  let Cmap : IteratedLaurentRing R l →+* IteratedLaurentRing R (l + 1) := C
  have hms : ∀ (n : ℤ) (a : IteratedLaurentRing R l), (single n (Cmap a) :
      (IteratedLaurentRing R (l + 1))⸨X⸩) = mapRingHom Cmap (single n a) := fun n a ↦
    HahnSeries.ext (funext fun t ↦ by
      rw [coeff_mapRingHom, coeff_single, coeff_single]; split_ifs <;> simp)
  rw [parshinInnerFactor, parshinInnerFactor, map_mul]; congr 1
  · rw [uZPow, show iteratedVarSubUnit (n := l + 2) c (Fin.castSucc_ne_last i.castSucc) =
        Units.map (mapRingHom Cmap).toMonoidHom
          (iteratedVarSubUnit (n := l + 1) c (Fin.castSucc_ne_last i)) by
      ext1; change _ = mapRingHom Cmap _
      rw [val_iteratedVarSubUnit, val_iteratedVarSubUnit, iteratedVar_castSucc,
        iteratedVar_castSucc, iteratedVar_last, iteratedVar_last, iteratedC_succ, iteratedC_succ]
      change single 0 (Cmap _) - single 0 (Cmap _) * single 1 1 =
        mapRingHom Cmap (single 0 _ - single 0 _ * single 1 1)
      rw [single_mul_single, single_mul_single, zero_add, mul_one, mul_one, map_sub, hms, hms],
      ← map_zpow]; rfl
  · rw [uZPow_iteratedVarUnit_castSucc, uZPow_iteratedVarUnit_castSucc]; exact hms 0 _

private theorem constTerm_coeff_parshinInnerFactor_last {l : ℕ} (c : Rˣ) (m : ℕ) {r : ℕ}
    (hr : 1 ≤ r) (b : ℤ) : constTerm ((parshinInnerFactor c (Fin.last l) m r :
      (IteratedLaurentRing R (l + 1))⸨X⸩).coeff b) =
      if r ≤ m ∧ b = (m : ℤ) - (r : ℤ) then iteratedC R l (parshinBinomTerm (-c) m r) else 0 := by
  rw [coeff_inner_parshin_factor]; by_cases hb : 0 ≤ b
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hb).elim), iteratedC_succ, constTerm_C_mul,
      uZPow_iteratedVarUnit_last, constTerm_single]
    by_cases hbd : (m : ℤ) - (r : ℤ) - b = 0
    · have hrm : r ≤ m := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hbd).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hrm, by omega⟩).elim), mul_one,
        show b.toNat = m - r by omega, parshinBinomTerm, uZPow]; congr 2
      · rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast,
          Ring.choose_natCast, show m - r = m - 1 - (r - 1) by omega, Nat.choose_symm (by omega)]
      · rw [show (m : ℤ) - (r : ℤ) = ((m - r : ℕ) : ℤ) by omega, zpow_natCast,
          Units.val_pow_eq_pow_val, Units.val_neg]
    · simp [hbd, show ¬(r ≤ m ∧ b = (m : ℤ) - (r : ℤ)) by omega]
  · simp [hb, show ¬(r ≤ m ∧ b = (m : ℤ) - (r : ℤ)) by omega]

private theorem iteratedConstTerm_coeff_prod_inner_factors :
    ∀ {l : ℕ} (c : Fin l → Rˣ) (r m : Fin l → ℕ), (∀ i, 1 ≤ r i) → ∀ a : ℤ,
      iteratedConstTerm ((∏ i : Fin l, parshinInnerFactor (c i) i (m i) (r i) :
          (IteratedLaurentRing R l)⸨X⸩).coeff a) =
        if (∀ i : Fin l, r i ≤ m i) ∧ a = ∑ i : Fin l, ((m i : ℤ) - (r i : ℤ)) then
          ∏ i : Fin l, parshinBinomTerm (-c i) (m i) (r i)
        else 0
  | 0, _, _, _, _, a => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one, Finset.sum_empty,
      IsEmpty.forall_iff, true_and]; by_cases ha : a = 0 <;> simp [ha]; rfl
  | l + 1, c, r, m, hr, a => by
    rw [Fin.prod_univ_castSucc]
    let Cmap : IteratedLaurentRing R l →+* IteratedLaurentRing R (l + 1) := C
    let P : (IteratedLaurentRing R l)⸨X⸩ :=
      ∏ i : Fin l, parshinInnerFactor (c i.castSucc) i (m i.castSucc) (r i.castSucc)
    set d : ℤ := (m (Fin.last l) : ℤ) - (r (Fin.last l) : ℤ)
    have hterm : ∀ x : ℤ × ℤ, ((mapRingHom Cmap P).coeff x.1 *
        (parshinInnerFactor (c (Fin.last l)) (Fin.last l) (m (Fin.last l)) (r (Fin.last l)) :
          (IteratedLaurentRing R (l + 1))⸨X⸩).coeff x.2).coeff 0 =
        P.coeff x.1 * (if r (Fin.last l) ≤ m (Fin.last l) ∧ x.2 = d then
          iteratedC R l (parshinBinomTerm (-c (Fin.last l)) (m (Fin.last l)) (r (Fin.last l)))
        else 0) := fun x ↦ by
      rw [coeff_mapRingHom, ← constTerm_def, show Cmap (P.coeff x.1) = C (P.coeff x.1) from rfl,
        constTerm_C_mul, constTerm_coeff_parshinInnerFactor_last (l := l) _ _ (hr (Fin.last l))]
    rw [show (∏ i : Fin l, parshinInnerFactor (c i.castSucc) i.castSucc (m i.castSucc)
        (r i.castSucc)) = mapRingHom Cmap P by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ mapRingHom_C_parshinInnerFactor _ _ _ _,
      coeff_mul, iteratedConstTerm_succ, constTerm_def, coeff_sum]
    by_cases hrm : r (Fin.last l) ≤ m (Fin.last l)
    · rw [Finset.sum_eq_single (a - d, d) (fun x hx hne ↦ by
          rw [Finset.mem_antidiagonal] at hx
          rw [hterm, ite_eq_right_iff.mpr fun h ↦ (hne (Prod.ext (by omega) h.2)).elim, mul_zero])
        (fun hmem ↦ by
          simp only [Finset.mem_antidiagonal, mem_support, not_and_or, not_not, sub_add_cancel,
            not_true_eq_false, or_false] at hmem; rcases hmem with h | h <;> simp [h]),
        hterm, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hrm, rfl⟩).elim), mul_comm,
        iteratedConstTerm_iteratedC_mul]
      change _ * iteratedConstTerm ((∏ i : Fin l, parshinInnerFactor ((c ∘ Fin.castSucc) i) i
        ((m ∘ Fin.castSucc) i) ((r ∘ Fin.castSucc) i) : (IteratedLaurentRing R l)⸨X⸩).coeff
          (a - d)) = _
      rw [iteratedConstTerm_coeff_prod_inner_factors (c ∘ Fin.castSucc) (r ∘ Fin.castSucc)
        (m ∘ Fin.castSucc) (fun i ↦ hr i.castSucc) (a - d), mul_ite, mul_zero]
      exact ite_congr (propext (by
        rw [Fin.forall_iff_castSucc, Fin.sum_univ_castSucc]; simp only [Function.comp_apply]
        exact ⟨fun ⟨h, hs⟩ ↦ ⟨⟨hrm, h⟩, by linarith⟩, fun ⟨⟨_, h⟩, hs⟩ ↦ ⟨h, by linarith⟩⟩))
        (fun _ ↦ by rw [Fin.prod_univ_castSucc, mul_comm]; rfl) (fun _ ↦ rfl)
    · rw [Finset.sum_eq_zero fun x _ ↦ by rw [hterm]; simp [hrm], map_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ (hrm (h.1 (Fin.last l))).elim).symm

private theorem parshin_binomial_sign_simplification {n : ℕ} (p : Fin n → Rˣ)
    (r m : Fin n → ℕ) (j : Fin n) (hmj : m j = 0) (hrj : 1 ≤ r j)
    (hsum : ∑ i : Fin n, m i = ∑ i : Fin n, r i) :
    (∏ i ∈ Finset.univ.erase j, parshinBinomTerm (-(p i * (p j)⁻¹)) (m i) (r i)) =
      -(∏ i : Fin n, parshinBinomTerm (p i) (m i) (r i)) := by
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, ((m i : ℤ) - (r i : ℤ)) = (r j : ℤ) := by
    have htot : ∑ i : Fin n, ((m i : ℤ) - (r i : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum, sub_self]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hmj, Nat.cast_zero,
      zero_sub] at htot; omega
  have hzpow : ∀ s : Finset (Fin n), ∏ i ∈ s, uZPow (-(p j)⁻¹) ((m i : ℤ) - (r i : ℤ)) =
      uZPow (-(p j)⁻¹) (∑ i ∈ s, ((m i : ℤ) - (r i : ℤ))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [uZPow]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, uZPow_add, ih]
  rw [show (∏ i ∈ Finset.univ.erase j, parshinBinomTerm (-(p i * (p j)⁻¹)) (m i) (r i)) =
      (∏ i ∈ Finset.univ.erase j, parshinBinomTerm (p i) (m i) (r i)) *
        uZPow (-(p j)⁻¹) (r j : ℤ) by
    rw [← hsum_erase, ← hzpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [parshinBinomTerm, uZPow, show (-(p i * (p j)⁻¹) : Rˣ) = p i * (-(p j)⁻¹) by
        ext; simp, mul_zpow, Units.val_mul, mul_assoc],
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    show parshinBinomTerm (p j) (m j) (r j) = -uZPow (-(p j)⁻¹) (r j : ℤ) by
      simp only [parshinBinomTerm, uZPow, hmj, Nat.cast_zero, zero_sub, intCast_ringChoose_neg_one]
      rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
        show -((p j)⁻¹ : Rˣ).val = (-1 : R) * ((p j)⁻¹ : Rˣ).val by ring, mul_pow,
        show (-1 : R) ^ r j = (-1 : R) ^ (r j - 1) * (-1 : R) by
          conv_lhs => rw [show r j = (r j - 1) + 1 by omega]; rw [pow_succ],
        zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; ring]; ring

private theorem parshinProd_castSucc {k : ℕ} (p : Fin (k + 1) → Rˣ) (r m : Fin (k + 1) → ℕ)
    (j' : Fin k) (e : ℤ) :
    (∏ i : Fin k, if h : i.castSucc = j'.castSucc then uZPow (iteratedVarUnit R j'.castSucc) e
      else uZPow (iteratedVarSubUnit (p i.castSucc * (p j'.castSucc)⁻¹) h) ((m i.castSucc : ℤ) - 1)
          * uZPow (iteratedVarUnit R i.castSucc) (1 - (r i.castSucc : ℤ))) =
      C (parshinProd (p ∘ Fin.castSucc) (r ∘ Fin.castSucc) (m ∘ Fin.castSucc) j' e) := by
  rw [parshinProd, map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j'
  · subst hij; rw [dite_eq_left rfl, dite_eq_left rfl, uZPow_iteratedVarUnit_castSucc]
  · have hij' : i.castSucc ≠ j'.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
    rw [dite_eq_right hij', dite_eq_right hij, map_mul, uZPow_iteratedVarUnit_castSucc]; congr 1
    rw [uZPow, show iteratedVarSubUnit (n := k + 1) (p i.castSucc * (p j'.castSucc)⁻¹) hij' =
        constUnit (iteratedVarSubUnit (n := k) (p i.castSucc * (p j'.castSucc)⁻¹) hij) by
      ext1; rw [constUnit_def, Units.coe_map]; change _ = C _
      rw [val_iteratedVarSubUnit, val_iteratedVarSubUnit, map_sub, map_mul,
        iteratedVar_castSucc, iteratedVar_castSucc, iteratedC_succ],
      ← map_zpow, constUnit_def, Units.coe_map]; rfl

private theorem parshinProd_mul_zpow {k : ℕ} (p : Fin k → Rˣ) (r m : Fin k → ℕ) (j : Fin k)
    (e d : ℤ) :
    parshinProd p r m j e * uZPow (iteratedVarUnit R j) d = parshinProd p r m j (e + d) := by
  classical
  rw [parshinProd, parshinProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), dite_eq_left rfl, dite_eq_left rfl,
    mul_right_comm, ← uZPow_add]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ hi ↦ by
    rw [dite_eq_right (Finset.ne_of_mem_erase hi), dite_eq_right (Finset.ne_of_mem_erase hi)])

/-- Parshin iterated constant-term evaluation for `parshinConeTerm p r m j` under `m j = 0`,
`r i ≥ 1`, and `∑ m i = ∑ r i`. -/
theorem iteratedConstTerm_parshinConeTerm {n : ℕ} (p : Fin n → Rˣ) (r m : Fin n → ℕ) (j : Fin n)
    (hmj : m j = 0) (hr : ∀ i, 1 ≤ r i) (hsum : ∑ i : Fin n, m i = ∑ i : Fin n, r i) :
    iteratedConstTerm (parshinConeTerm p r m j) =
      if ∀ i < j, r i ≤ m i then -(∏ i : Fin n, ((Ring.choose ((m i : ℤ) - 1) (r i - 1) : ℤ) : R) *
        (((p i : Rˣ) ^ ((m i : ℤ) - (r i : ℤ)) : Rˣ) : R)) else 0 := by
  classical
  suffices hgen : ∀ {k : ℕ} (p : Fin k → Rˣ) (r m : Fin k → ℕ) (j : Fin k) (e : ℤ),
      (∀ i, 1 ≤ r i) → iteratedConstTerm (parshinProd p r m j e) =
        if (∀ i < j, r i ≤ m i) ∧ e + ∑ i ∈ Finset.univ.erase j, ((m i : ℤ) - (r i : ℤ)) = 0 then
          ∏ i ∈ Finset.univ.erase j, parshinBinomTerm (-(p i * (p j)⁻¹)) (m i) (r i)
        else 0 by
    have hsum_cond : -(r j : ℤ) + ∑ i ∈ Finset.univ.erase j, ((m i : ℤ) - (r i : ℤ)) = 0 := by
      have htot : ∑ i : Fin n, ((m i : ℤ) - (r i : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum, sub_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hmj, Nat.cast_zero,
        zero_sub] at htot; omega
    rw [show parshinConeTerm p r m j = parshinProd p r m j (-(r j : ℤ)) from rfl,
      hgen p r m j (-(r j : ℤ)) hr]
    exact ite_congr (propext (by simp only [hsum_cond, and_true]))
      (fun _ ↦ parshin_binomial_sign_simplification p r m j hmj (hr j) hsum) (fun _ ↦ rfl)
  intro k; induction k with
  | zero => intro _ _ _ j; exact Fin.elim0 j
  | succ k ih =>
    intro p r m j e hr; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [parshinProd, Fin.prod_univ_castSucc]; simp only [↓reduceDIte, Fin.castSucc_ne_last]
      rw [iteratedConstTerm_succ, constTerm_def, uZPow_iteratedVarUnit_last, mul_comm,
        coeff_single_mul, zero_sub, one_mul]
      change iteratedConstTerm ((∏ i : Fin k, parshinInnerFactor (p i.castSucc * (p (Fin.last k))⁻¹)
        i (m i.castSucc) (r i.castSucc) : (IteratedLaurentRing R k)⸨X⸩).coeff (-e)) = _
      rw [iteratedConstTerm_coeff_prod_inner_factors _ _ _ (fun i ↦ hr i.castSucc) (-e),
        show Finset.univ.erase (Fin.last k) = Finset.univ.map Fin.castSuccEmb from
          Finset.ext fun i ↦ Fin.lastCases (by simp [Fin.castSucc_ne_last])
            (fun _ ↦ by simp [Fin.castSucc_ne_last]) i, Finset.sum_map, Finset.prod_map]
      simp only [Fin.coe_castSuccEmb]
      exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i.val, hi⟩, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.castSucc (Fin.castSucc_lt_last i), by linarith⟩⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [parshinProd, Fin.prod_univ_castSucc, dite_eq_right (Fin.castSucc_ne_last j').symm,
        parshinProd_castSucc, iteratedConstTerm_succ, constTerm_C_mul,
        constTerm_last_parshin_factor (p (Fin.last k) * (p j'.castSucc)⁻¹) j' (m (Fin.last k))
          (hr (Fin.last k)), mul_left_comm, parshinProd_mul_zpow, iteratedConstTerm_iteratedC_mul,
        ih (p ∘ Fin.castSucc) (r ∘ Fin.castSucc) (m ∘ Fin.castSucc) j' _
          (fun i ↦ hr i.castSucc), mul_ite, mul_zero]
      have hlast : Fin.last k ∉ (Finset.univ.erase j').map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      rw [show Finset.univ.erase j'.castSucc =
            insert (Fin.last k) ((Finset.univ.erase j').map Fin.castSuccEmb) from
          Finset.ext fun i ↦ Fin.lastCases (by simp [(Fin.castSucc_ne_last j').symm])
            (fun _ ↦ by simp [Fin.castSucc_ne_last, Fin.castSucc_inj]) i,
        Finset.sum_insert hlast, Finset.sum_map, Finset.prod_insert hlast, Finset.prod_map]
      simp only [Fin.coe_castSuccEmb, Function.comp_apply]
      exact ite_congr (propext
        ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i.val, lt_trans hi j'.isLt⟩ hi, by linarith⟩,
         fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 i.castSucc hi, by linarith⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Parshin cell-partition summation identity collapsing weighted sums of
`iteratedConstTerm (parshinConeTerm p r m j)` onto `Finset.univ.biUnion (parshinCell S r)`. -/
theorem sum_iteratedConstTerm_parshinConeTerm {n : ℕ} (S : Finset (Fin n → ℕ))
    (p : Fin n → Rˣ) (r : Fin n → ℕ) (w : (Fin n → ℕ) → R)
    (hr : ∀ i, 1 ≤ r i) (hS : ∀ m ∈ S, ∑ i : Fin n, m i = ∑ i : Fin n, r i) :
    (∑ j : Fin n, ∑ m ∈ S.filter (fun m ↦ m j = 0),
        w m * iteratedConstTerm (parshinConeTerm p r m j)) =
      ∑ m ∈ Finset.univ.biUnion (parshinCell S r), -(w m * ∏ i : Fin n,
        ((Ring.choose ((m i : ℤ) - 1) (r i - 1) : ℤ) : R) *
          (((p i : Rˣ) ^ ((m i : ℤ) - (r i : ℤ)) : Rˣ) : R)) := by
  classical
  rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ pairwise_disjoint_parshinCell S hr hne)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [show parshinCell S r j = (S.filter fun m ↦ m j = 0).filter
    fun m ↦ ∀ i < j, r i ≤ m i from Finset.ext fun _ ↦ by simp [parshinCell, and_assoc],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm
  rw [iteratedConstTerm_parshinConeTerm p r m j hm.2 hr (hS m hm.1)]; split_ifs <;> ring
end ParshinCellPartition
end BinomialAndParshin
end LaurentSeries

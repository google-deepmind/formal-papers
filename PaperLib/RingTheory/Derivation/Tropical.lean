module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.RingTheory.Derivation.Polynomial
public import PaperLib.RingTheory.Derivation.PolynomialLift
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Tropical Differential Polynomials, Support Valuations, and Kapranov's Necessary Theorem

This module develops the algebraic and valuation-theoretic foundations of univariate tropical
differential algebraic geometry (J. M. Aroca, C. Garay-López, and Z. Toghani, *Pacific J. Math.*
283(2), 2016, 257–270):

1. **Differential power-series evaluation, solution sets, and finite-order jet ideals**:
   `PowerSeries.diffEval` evaluates `MvPolynomial ℕ R` at the iterated formal derivatives of
   `Φ : PowerSeries R`, intertwining `MvPolynomial.natShiftDerivation R` with
   `PowerSeries.derivative`, with solution sets `PowerSeries.diffSolSet` and
   `PowerSeries.diffIdealSolSet`, jet ideals `MvPolynomial.jetSpan`, and single-variable Ritt
   equivalence `MvPolynomial.unitProdNatAlgEquiv`.
2. **Boolean trivial valuation and support tropicalization**:
   `BoolSemifield.trivialVal`, `PowerSeries.suppSet`, `PowerSeries.tropSeries`,
   `PowerSeries.boolPowerSeriesEquivSet`, `PowerSeries.order_eq_sInf_suppSet`, and
   `MvPolynomial.tropPoly`.
3. **Tropical differential valuation calculus and Kapranov's necessary-direction theorem**:
   `PowerSeries.tropDerivVal`, `MvPolynomial.tropDiffMonomialEval`, `MvPolynomial.tropDiffEval`,
   `MvPolynomial.IsTropDiffSol`, and `MvPolynomial.tropDiffSolSet`, piecewise shift formulas,
   characteristic-zero derivative-order identity `PowerSeries.order_iterate_derivative`, and
   Kapranov's inclusion `MvPolynomial.suppSet_image_diffIdealSolSet_subset`.

## Main declarations

- `PowerSeries.diffEval`, `PowerSeries.derivative_diffEval`,
  `PowerSeries.iterate_derivative_diffEval`, `PowerSeries.diffSolSet`,
  `PowerSeries.diffIdealSolSet`, `PowerSeries.isDifferential_ker_diffEval`,
  `PowerSeries.diffIdealSolSet_differentialSpan`.
- `MvPolynomial.jetSpan`, `MvPolynomial.jetSpan_mono`,
  `MvPolynomial.iSup_jetSpan_eq_differentialSpan`,
  `MvPolynomial.coe_iUnion_jetSpan_eq_differentialSpan`, `MvPolynomial.unitProdNatAlgEquiv`.
- `BoolSemifield.trivialVal`, `PowerSeries.suppSet`, `PowerSeries.tropSeries`,
  `PowerSeries.boolPowerSeriesEquivSet`, `PowerSeries.order_eq_sInf_suppSet`,
  `MvPolynomial.tropPoly`.
- `PowerSeries.tropDerivVal`, `PowerSeries.tropDerivVal_of_least`,
  `PowerSeries.tropDerivVal_of_two_least_of_gt_of_le`, `PowerSeries.tropDerivVal_pair`,
  `PowerSeries.order_iterate_derivative`, `MvPolynomial.tropDiffMonomialEval`,
  `MvPolynomial.order_diffEval_monomial`, `MvPolynomial.tropDiffEval`,
  `MvPolynomial.IsTropDiffSol`, `MvPolynomial.tropDiffSolSet`,
  `MvPolynomial.isTropDiffSol_iff_forall_erase`,
  `MvPolynomial.isTropDiffSol_suppSet_of_diffEval_eq_zero`,
  `MvPolynomial.suppSet_image_diffIdealSolSet_subset`.

## References

* Carla Valencia-Negrete, Cristhian Garay-Lopez, Marco Favela-Rodriguez, Alonso Andapia-Viveros,
  *Tropical Geometry as a Restricted Architecture for Physics-Informed Neural Networks:
  Applications in Nonlinear Fluid-Structure Examples*, arXiv:2607.00237 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Differential power-series evaluation, solution sets, jet ideals, and Ritt bridge -/

namespace PowerSeries
section DiffEval
variable {R : Type*} [CommSemiring R]
/-- Univariate differential power-series evaluation $\mathrm{ev}_\Phi : R\{y\} \to_R R[\![t]\!]$,
evaluating $X_i$ at $(\mathrm{d}/\mathrm{d}X)^i \Phi$. -/
noncomputable def diffEval (Φ : PowerSeries R) : MvPolynomial ℕ R →ₐ[R] PowerSeries R :=
  MvPolynomial.aeval fun i : ℕ ↦ (⇑(PowerSeries.derivative (R := R)))^[i] Φ

/-- Definitional unfolding of `PowerSeries.diffEval`. -/
theorem diffEval_def (Φ : PowerSeries R) :
    diffEval Φ = MvPolynomial.aeval fun i : ℕ ↦ (⇑(PowerSeries.derivative (R := R)))^[i] Φ := rfl

@[simp, grind =]
theorem diffEval_X (Φ : PowerSeries R) (i : ℕ) :
    diffEval Φ (MvPolynomial.X i) = (⇑(PowerSeries.derivative (R := R)))^[i] Φ :=
  MvPolynomial.aeval_X _ i

/-- Evaluating `PowerSeries.diffEval Φ` at `MvPolynomial.X 0` recovers `Φ`. -/
theorem diffEval_X_zero (Φ : PowerSeries R) : diffEval Φ (MvPolynomial.X 0) = Φ := by simp

/-- `PowerSeries.diffEval Φ` maps `MvPolynomial.C r` to `PowerSeries.C r`. -/
theorem diffEval_C (Φ : PowerSeries R) (r : R) :
    diffEval Φ (MvPolynomial.C r) = PowerSeries.C r := MvPolynomial.aeval_C _ r

/-- Explicit evaluation of `PowerSeries.diffEval Φ` on `MvPolynomial.monomial d a`. -/
theorem diffEval_monomial (Φ : PowerSeries R) (d : ℕ →₀ ℕ) (a : R) :
    diffEval Φ (MvPolynomial.monomial d a) =
      PowerSeries.C a * d.prod fun i m ↦ ((⇑(PowerSeries.derivative (R := R)))^[i] Φ) ^ m := by
  rw [diffEval_def, MvPolynomial.aeval_monomial]; rfl

/-- **Derivation intertwining law**: differentiating `PowerSeries.diffEval Φ F` in `PowerSeries R`
equals evaluating `MvPolynomial.natShiftDerivation R F` at `Φ`. -/
theorem derivative_diffEval (Φ : PowerSeries R) (F : MvPolynomial ℕ R) :
    PowerSeries.derivative (diffEval Φ F) =
      diffEval Φ (MvPolynomial.natShiftDerivation R F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [diffEval_C, PowerSeries.derivative_C, MvPolynomial.derivation_C, map_zero]
  | add P Q ihP ihQ => rw [map_add, map_add, map_add, map_add, ihP, ihQ]
  | mul_X P i ihP =>
    rw [map_mul, PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul,
      (MvPolynomial.natShiftDerivation R).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, MvPolynomial.natShiftDerivation_X, diffEval_X, diffEval_X, ihP,
      Function.iterate_succ_apply']

/-- **Iterated derivation intertwining law**: applying `PowerSeries.derivative` $n$ times to
`PowerSeries.diffEval Φ F` equals evaluating `(MvPolynomial.natShiftDerivation R)^[n] F` at `Φ`. -/
theorem iterate_derivative_diffEval (Φ : PowerSeries R) (n : ℕ) (F : MvPolynomial ℕ R) :
    (⇑(PowerSeries.derivative (R := R)))^[n] (diffEval Φ F) =
      diffEval Φ ((⇑(MvPolynomial.natShiftDerivation R))^[n] F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_diffEval]

/-- The formal power series solution set $\mathrm{Sol}(F) = \{\Phi \mid \mathrm{ev}_\Phi(F) = 0\}$
of a single differential polynomial $F \in R\{y\}$. -/
def diffSolSet (F : MvPolynomial ℕ R) : Set (PowerSeries R) := {Φ | diffEval Φ F = 0}

/-- Definitional unfolding of `PowerSeries.diffSolSet`. -/
theorem diffSolSet_def (F : MvPolynomial ℕ R) : diffSolSet F = {Φ | diffEval Φ F = 0} := rfl

@[simp, grind =]
theorem mem_diffSolSet_iff {F : MvPolynomial ℕ R} {Φ : PowerSeries R} :
    Φ ∈ diffSolSet F ↔ diffEval Φ F = 0 := Iff.rfl

@[simp]
theorem diffSolSet_zero : diffSolSet (0 : MvPolynomial ℕ R) = Set.univ := by ext; simp

@[simp]
theorem diffSolSet_one [Nontrivial R] : diffSolSet (1 : MvPolynomial ℕ R) = ∅ := by ext; simp

/-- The formal power series solution set
$\mathrm{Sol}(G) = \{\Phi \in R[\![t]\!] \mid \forall F \in G,\, \mathrm{ev}_\Phi(F) = 0\}$
of an arbitrary system $G \subseteq R\{y\}$. -/
def diffIdealSolSet (G : Set (MvPolynomial ℕ R)) : Set (PowerSeries R) :=
  {Φ | ∀ F ∈ G, diffEval Φ F = 0}

/-- Definitional unfolding of `PowerSeries.diffIdealSolSet`. -/
theorem diffIdealSolSet_def (G : Set (MvPolynomial ℕ R)) :
    diffIdealSolSet G = {Φ | ∀ F ∈ G, diffEval Φ F = 0} := rfl

@[simp, grind =]
theorem mem_diffIdealSolSet_iff {G : Set (MvPolynomial ℕ R)} {Φ : PowerSeries R} :
    Φ ∈ diffIdealSolSet G ↔ ∀ F ∈ G, diffEval Φ F = 0 := Iff.rfl

@[simp]
theorem diffIdealSolSet_empty : diffIdealSolSet (∅ : Set (MvPolynomial ℕ R)) = Set.univ := by
  ext; simp

@[simp]
theorem diffIdealSolSet_singleton (F : MvPolynomial ℕ R) :
    diffIdealSolSet {F} = diffSolSet F := by ext; simp

/-- `PowerSeries.diffIdealSolSet G` equals `⋂ F ∈ G, PowerSeries.diffSolSet F`. -/
theorem diffIdealSolSet_eq_biInter (G : Set (MvPolynomial ℕ R)) :
    diffIdealSolSet G = ⋂ F ∈ G, diffSolSet F := by ext; simp

/-- Larger systems of differential equations have smaller formal power series solution sets. -/
theorem diffIdealSolSet_anti {G₁ G₂ : Set (MvPolynomial ℕ R)} (h : G₁ ⊆ G₂) :
    diffIdealSolSet G₂ ⊆ diffIdealSolSet G₁ := fun _ hΦ F hF ↦ hΦ F (h hF)

/-- For every `Φ : PowerSeries R`, `RingHom.ker (diffEval Φ).toRingHom` is a differential ideal
with respect to `MvPolynomial.natShiftDerivation R`. -/
theorem isDifferential_ker_diffEval (Φ : PowerSeries R) :
    (RingHom.ker (diffEval Φ).toRingHom).IsDifferential (MvPolynomial.natShiftDerivation R) := by
  rw [Ideal.isDifferential_iff]; intro F hF
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF ⊢
  rw [← derivative_diffEval, hF, map_zero]

@[simp]
theorem diffIdealSolSet_span (S : Set (MvPolynomial ℕ R)) :
    diffIdealSolSet (Ideal.span S : Set (MvPolynomial ℕ R)) = diffIdealSolSet S := by
  ext Φ; exact Ideal.span_le (I := RingHom.ker (diffEval Φ).toRingHom)

/-- Passing from `S` to `Ideal.differentialSpan (MvPolynomial.natShiftDerivation R) S` leaves
`PowerSeries.diffIdealSolSet` unchanged. -/
@[simp]
theorem diffIdealSolSet_differentialSpan (S : Set (MvPolynomial ℕ R)) :
    diffIdealSolSet
        (Ideal.differentialSpan (MvPolynomial.natShiftDerivation R) S : Set (MvPolynomial ℕ R)) =
      diffIdealSolSet S := by
  ext Φ; exact Ideal.differentialSpan_le_iff (isDifferential_ker_diffEval Φ)
end DiffEval
end PowerSeries

namespace MvPolynomial
section JetSpanAndBridge
/-- The $k$-th order jet ideal $J_k(F) = \mathrm{span}\{D^i(F) \mid 0 \le i \le k\}$ generated by
the first $k$ shift-derivatives of $F \in R\{y\}$. -/
noncomputable def jetSpan (R : Type*) [CommSemiring R] (k : ℕ) (F : MvPolynomial ℕ R) :
    Ideal (MvPolynomial ℕ R) :=
  Ideal.span ((fun i ↦ (⇑(natShiftDerivation R))^[i] F) '' Set.Iic k)

/-- Definitional unfolding of `MvPolynomial.jetSpan`. -/
theorem jetSpan_def (R : Type*) [CommSemiring R] (k : ℕ) (F : MvPolynomial ℕ R) :
    jetSpan R k F = Ideal.span ((fun i ↦ (⇑(natShiftDerivation R))^[i] F) '' Set.Iic k) := rfl

/-- Every iterate `(natShiftDerivation R)^[i] F` of order `i ≤ k` belongs to `jetSpan R k F`. -/
theorem iterate_mem_jetSpan_of_le {R : Type*} [CommSemiring R] {i k : ℕ} (hik : i ≤ k)
    (F : MvPolynomial ℕ R) : (⇑(natShiftDerivation R))^[i] F ∈ jetSpan R k F :=
  Ideal.subset_span ⟨i, hik, rfl⟩

/-- `F` itself belongs to `jetSpan R k F` for every `k : ℕ`. -/
theorem self_mem_jetSpan (R : Type*) [CommSemiring R] (k : ℕ) (F : MvPolynomial ℕ R) :
    F ∈ jetSpan R k F := iterate_mem_jetSpan_of_le (Nat.zero_le k) F

@[simp]
theorem jetSpan_zero (R : Type*) [CommSemiring R] (F : MvPolynomial ℕ R) :
    jetSpan R 0 F = Ideal.span {F} := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (self_mem_jetSpan R 0 F)))
  rintro _ ⟨i, hi, rfl⟩; obtain rfl : i = 0 := Nat.le_zero.mp hi; exact Ideal.subset_span rfl

/-- `MvPolynomial.jetSpan R · F` is monotone in the truncation order `k`. -/
theorem jetSpan_mono (R : Type*) [CommSemiring R] (F : MvPolynomial ℕ R) :
    Monotone fun k ↦ jetSpan R k F :=
  fun _ _ hkl ↦ Ideal.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hkl))

/-- Every finite-order jet ideal `jetSpan R k F` lies in `differentialSpan (natShiftDerivation R)
{F}`. -/
theorem jetSpan_le_differentialSpan (R : Type*) [CommSemiring R] (k : ℕ) (F : MvPolynomial ℕ R) :
    jetSpan R k F ≤ Ideal.differentialSpan (natShiftDerivation R) {F} := by
  rw [jetSpan_def, Ideal.span_le]; rintro _ ⟨i, -, rfl⟩
  exact Ideal.iterate_mem_differentialSpan (natShiftDerivation R) (Set.mem_singleton F) i

/-- The supremum `⨆ k, jetSpan R k F` equals `Ideal.differentialSpan (natShiftDerivation R) {F}`. -/
theorem iSup_jetSpan_eq_differentialSpan (R : Type*) [CommSemiring R] (F : MvPolynomial ℕ R) :
    ⨆ k : ℕ, jetSpan R k F = Ideal.differentialSpan (natShiftDerivation R) {F} := by
  refine le_antisymm (iSup_le fun k ↦ jetSpan_le_differentialSpan R k F) ?_
  rw [Ideal.differentialSpan_def, Ideal.span_le]; rintro _ ⟨n, G, hGF, rfl⟩
  rw [Set.mem_singleton_iff.mp hGF]
  exact le_iSup (fun k ↦ jetSpan R k F) n (iterate_mem_jetSpan_of_le le_rfl F)

/-- Membership in `Ideal.differentialSpan (natShiftDerivation R) {F}` is equivalent to membership
in `jetSpan R k F` for some finite order `k : ℕ`. -/
theorem mem_differentialSpan_singleton_iff_exists_mem_jetSpan {R : Type*} [CommSemiring R]
    {F H : MvPolynomial ℕ R} :
    H ∈ Ideal.differentialSpan (natShiftDerivation R) {F} ↔ ∃ k : ℕ, H ∈ jetSpan R k F := by
  rw [← iSup_jetSpan_eq_differentialSpan R F]
  exact Submodule.mem_iSup_of_directed _ (jetSpan_mono R F).directed_le

/-- As subsets of `MvPolynomial ℕ R`, `⋃ k, jetSpan R k F` equals
`Ideal.differentialSpan (natShiftDerivation R) {F}`. -/
theorem coe_iUnion_jetSpan_eq_differentialSpan (R : Type*) [CommSemiring R]
    (F : MvPolynomial ℕ R) :
    (⋃ k : ℕ, (jetSpan R k F : Set (MvPolynomial ℕ R))) =
      (Ideal.differentialSpan (natShiftDerivation R) {F} : Set (MvPolynomial ℕ R)) := by
  ext H; simp [mem_differentialSpan_singleton_iff_exists_mem_jetSpan]

/-- Canonical $R$-algebra equivalence identifying `MvPolynomial (Unit × ℕ) R` with
`MvPolynomial ℕ R` via `((), n) ↦ n`. -/
noncomputable def unitProdNatAlgEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Unit × ℕ) R ≃ₐ[R] MvPolynomial ℕ R := renameEquiv R (Equiv.punitProd ℕ)

/-- Definitional unfolding of `MvPolynomial.unitProdNatAlgEquiv`. -/
theorem unitProdNatAlgEquiv_def (R : Type*) [CommSemiring R] :
    unitProdNatAlgEquiv R = renameEquiv R (Equiv.punitProd ℕ) := rfl

@[simp, grind =]
theorem unitProdNatAlgEquiv_X (R : Type*) [CommSemiring R] (p : Unit × ℕ) :
    unitProdNatAlgEquiv R (X p) = X p.2 := rename_X _ p

@[simp, grind =]
theorem unitProdNatAlgEquiv_symm_X (R : Type*) [CommSemiring R] (n : ℕ) :
    (unitProdNatAlgEquiv R).symm (X n) = X ((), n) := rename_X _ n

@[simp]
theorem unitProdNatAlgEquiv_differentialX (R : Type*) [CommSemiring R] :
    unitProdNatAlgEquiv R (differentialX R ()) = X 0 := unitProdNatAlgEquiv_X R ((), 0)

/-- `MvPolynomial.unitProdNatAlgEquiv R` intertwines `MvPolynomial.differentialDeriv R Unit` with
`MvPolynomial.natShiftDerivation R`. -/
theorem unitProdNatAlgEquiv_differentialDeriv (R : Type*) [CommSemiring R]
    (P : MvPolynomial (Unit × ℕ) R) :
    unitProdNatAlgEquiv R (differentialDeriv R Unit P) =
      natShiftDerivation R (unitProdNatAlgEquiv R P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [differentialDeriv_C, map_zero, unitProdNatAlgEquiv_def, renameEquiv_apply, rename_C,
      derivation_C]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P₁ p ih =>
    rw [(differentialDeriv R Unit).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      ih, differentialDeriv_X, unitProdNatAlgEquiv_X, unitProdNatAlgEquiv_X, map_mul,
      (natShiftDerivation R).leibniz, smul_eq_mul, smul_eq_mul, unitProdNatAlgEquiv_X,
      natShiftDerivation_X]

/-- Inverse intertwining of `(unitProdNatAlgEquiv R).symm` with `natShiftDerivation R` and
`differentialDeriv R Unit`. -/
theorem unitProdNatAlgEquiv_symm_natShiftDerivation (R : Type*) [CommSemiring R]
    (F : MvPolynomial ℕ R) :
    (unitProdNatAlgEquiv R).symm (natShiftDerivation R F) =
      differentialDeriv R Unit ((unitProdNatAlgEquiv R).symm F) := by
  apply (unitProdNatAlgEquiv R).injective
  rw [AlgEquiv.apply_symm_apply, unitProdNatAlgEquiv_differentialDeriv, AlgEquiv.apply_symm_apply]

/-- `MvPolynomial.unitProdNatAlgEquiv R` intertwines `PowerSeries.diffEval Φ` with
`MvPolynomial.differentialAeval (PowerSeries.derivative) (fun _ : Unit ↦ Φ)`. -/
theorem diffEval_unitProdNatAlgEquiv {R : Type*} [CommSemiring R] (Φ : PowerSeries R)
    (P : MvPolynomial (Unit × ℕ) R) :
    PowerSeries.diffEval Φ (unitProdNatAlgEquiv R P) =
      differentialAeval (PowerSeries.derivative (R := R)) (fun _ : Unit ↦ Φ) P := by
  have hhom : (PowerSeries.diffEval Φ).comp (unitProdNatAlgEquiv R).toAlgHom =
      differentialAeval (PowerSeries.derivative (R := R)) (fun _ : Unit ↦ Φ) := by
    ext ⟨⟨⟩, n⟩; simp
  exact AlgHom.congr_fun hhom P

/-- Evaluating `differentialAeval` along `(unitProdNatAlgEquiv R).symm` recovers
`PowerSeries.diffEval Φ`. -/
theorem differentialAeval_unitProdNatAlgEquiv_symm {R : Type*} [CommSemiring R]
    (Φ : PowerSeries R) (F : MvPolynomial ℕ R) :
    differentialAeval (PowerSeries.derivative (R := R)) (fun _ : Unit ↦ Φ)
        ((unitProdNatAlgEquiv R).symm F) =
      PowerSeries.diffEval Φ F := by
  rw [← diffEval_unitProdNatAlgEquiv, AlgEquiv.apply_symm_apply]
end JetSpanAndBridge
end MvPolynomial

/-! ### 2. Boolean semifield trivial valuation and support tropicalization -/

namespace BoolSemifield
section TrivialVal
/-- The trivial Boolean valuation $v_0 : R \to \mathbb{B}$ sending $0 \mapsto 0$ and every nonzero
element to $1$. -/
noncomputable def trivialVal {R : Type*} [Zero R] (a : R) : BoolSemifield := by
  classical exact if a = 0 then 0 else 1

/-- Explicit unfolding of `BoolSemifield.trivialVal` under classical decidability. -/
theorem trivialVal_def {R : Type*} [Zero R] (a : R) :
    trivialVal a = (by classical exact if a = 0 then 0 else 1) := rfl

@[simp, grind =]
theorem trivialVal_zero {R : Type*} [Zero R] : trivialVal (0 : R) = 0 := by
  classical simp [trivialVal_def]

/-- `BoolSemifield.trivialVal` evaluates to `1` on every nonzero element. -/
theorem trivialVal_of_ne_zero {R : Type*} [Zero R] {a : R} (ha : a ≠ 0) : trivialVal a = 1 := by
  classical simp [trivialVal_def, ha]

@[simp, grind =]
theorem trivialVal_eq_zero_iff {R : Type*} [Zero R] {a : R} : trivialVal a = 0 ↔ a = 0 := by
  classical rw [trivialVal_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem trivialVal_eq_one_iff {R : Type*} [Zero R] {a : R} : trivialVal a = 1 ↔ a ≠ 0 := by
  rw [← ne_zero_iff_eq_one, ne_eq, trivialVal_eq_zero_iff]

@[simp]
theorem trivialVal_one {R : Type*} [Zero R] [One R] [NeZero (1 : R)] : trivialVal (1 : R) = 1 :=
  trivialVal_of_ne_zero one_ne_zero

/-- Over `[MulZeroClass R] [NoZeroDivisors R]`, `BoolSemifield.trivialVal` is multiplicative. -/
@[simp]
theorem trivialVal_mul {R : Type*} [MulZeroClass R] [NoZeroDivisors R] (a b : R) :
    trivialVal (a * b) = trivialVal a * trivialVal b := by
  classical
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha]
  · simp [ha]
  · simp [hb]
  · rw [trivialVal_of_ne_zero ha, trivialVal_of_ne_zero hb,
      trivialVal_of_ne_zero (mul_ne_zero ha hb), mul_one]

/-- Subadditivity of `BoolSemifield.trivialVal`: $v_0(a + b) \le v_0(a) + v_0(b)$. -/
theorem le_trivialVal_add {R : Type*} [AddZeroClass R] (a b : R) :
    trivialVal (a + b) ≤ trivialVal a + trivialVal b := by
  classical
  by_cases ha : a = 0
  · rw [ha, zero_add, trivialVal_zero, zero_add]
  · have htop : trivialVal a + trivialVal b = 1 := by
      rw [trivialVal_of_ne_zero ha]
      rcases eq_zero_or_eq_one (trivialVal b) with h | h <;> simp [h]
    exact htop ▸ le_top

/-- Over `[AddZeroClass R] [IsZeroSumFree R]`, `BoolSemifield.trivialVal` preserves addition. -/
theorem trivialVal_add_of_isZeroSumFree {R : Type*} [AddZeroClass R] [IsZeroSumFree R] (a b : R) :
    trivialVal (a + b) = trivialVal a + trivialVal b := by
  classical
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · rw [trivialVal_of_ne_zero fun h ↦ hb (IsZeroSumFree.eq_zero_of_add_eq_zero_right h),
      ha, trivialVal_zero, trivialVal_of_ne_zero hb, zero_add]
  · rw [trivialVal_of_ne_zero fun h ↦ ha (IsZeroSumFree.eq_zero_of_add_eq_zero_left h),
      trivialVal_of_ne_zero ha, hb, trivialVal_zero, add_zero]
  · rw [trivialVal_of_ne_zero fun h ↦ ha (IsZeroSumFree.eq_zero_of_add_eq_zero_left h),
      trivialVal_of_ne_zero ha, trivialVal_of_ne_zero hb, one_add_one]
end TrivialVal
end BoolSemifield

namespace PowerSeries
section SupportAndTropSeries
/-- The support index set $\mathrm{supp}(\Phi) = \{n \in \mathbb{N} \mid [t^n]\Phi \neq 0\}$ of a
univariate formal power series $\Phi \in R[\![t]\!]$. -/
def suppSet {R : Type*} [Semiring R] (Φ : PowerSeries R) : Set ℕ :=
  {n : ℕ | PowerSeries.coeff n Φ ≠ 0}

/-- Definitional unfolding of `PowerSeries.suppSet`. -/
theorem suppSet_def {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    Φ.suppSet = {n : ℕ | PowerSeries.coeff n Φ ≠ 0} := rfl

@[simp, grind =]
theorem mem_suppSet_iff {R : Type*} [Semiring R] {Φ : PowerSeries R} {n : ℕ} :
    n ∈ Φ.suppSet ↔ PowerSeries.coeff n Φ ≠ 0 := Iff.rfl

@[simp]
theorem suppSet_zero {R : Type*} [Semiring R] : (0 : PowerSeries R).suppSet = ∅ := by ext; simp

@[simp]
theorem suppSet_eq_empty_iff {R : Type*} [Semiring R] {Φ : PowerSeries R} :
    Φ.suppSet = ∅ ↔ Φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ suppSet_zero⟩
  ext n; have hn : n ∉ Φ.suppSet := by simp [h]
  simpa [mem_suppSet_iff] using hn

/-- A formal power series has nonempty support if and only if it is nonzero. -/
theorem suppSet_nonempty_iff {R : Type*} [Semiring R] {Φ : PowerSeries R} :
    Φ.suppSet.Nonempty ↔ Φ ≠ 0 := Set.ne_empty_iff_nonempty.symm.trans suppSet_eq_empty_iff.not

/-- Support of `PowerSeries.monomial n a`. -/
theorem suppSet_monomial {R : Type*} [Semiring R] (n : ℕ) (a : R) [Decidable (a = 0)] :
    (PowerSeries.monomial n a).suppSet = if a = 0 then ∅ else {n} := by
  ext k; classical
  split_ifs with ha
  · simp [ha]
  · simp only [mem_suppSet_iff, coeff_monomial, ne_eq, Set.mem_singleton_iff]
    split_ifs with hkn <;> simp [hkn, ha]

/-- Support of `PowerSeries.monomial n a` for `a ≠ 0`. -/
theorem suppSet_monomial_of_ne_zero {R : Type*} [Semiring R] (n : ℕ) {a : R} (ha : a ≠ 0) :
    (PowerSeries.monomial n a).suppSet = {n} := by
  classical rw [suppSet_monomial, ite_eq_right ha]

@[simp]
theorem suppSet_one {R : Type*} [Semiring R] [Nontrivial R] :
    (1 : PowerSeries R).suppSet = {0} := by
  simpa using suppSet_monomial_of_ne_zero 0 (one_ne_zero (α := R))

/-- Support of a nonzero constant formal power series `PowerSeries.C a`. -/
theorem suppSet_C_of_ne_zero {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0) :
    (PowerSeries.C a).suppSet = {0} := by
  ext n; cases n with | zero => simp [ha] | succ n => simp [coeff_succ_C]

@[simp]
theorem suppSet_X {R : Type*} [Semiring R] [Nontrivial R] :
    (PowerSeries.X : PowerSeries R).suppSet = {1} := by
  rw [← pow_one (PowerSeries.X : PowerSeries R), X_pow_eq]
  exact suppSet_monomial_of_ne_zero 1 (one_ne_zero (α := R))

@[simp]
theorem suppSet_X_pow {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    ((PowerSeries.X : PowerSeries R) ^ n).suppSet = {n} := by
  rw [X_pow_eq]; exact suppSet_monomial_of_ne_zero n (one_ne_zero (α := R))

/-- Support tropicalization
$\mathrm{trop}(\Phi) = \sum_{n \ge 0} v_0(a_n) t^n \in \mathbb{B}[\![t]\!]$ of
$\Phi \in R[\![t]\!]$. -/
noncomputable def tropSeries {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    PowerSeries BoolSemifield :=
  PowerSeries.mk fun n ↦ BoolSemifield.trivialVal (PowerSeries.coeff n Φ)

/-- Definitional unfolding of `PowerSeries.tropSeries`. -/
theorem tropSeries_def {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    Φ.tropSeries = PowerSeries.mk fun n ↦ BoolSemifield.trivialVal (PowerSeries.coeff n Φ) := rfl

@[simp, grind =]
theorem coeff_tropSeries {R : Type*} [Semiring R] (Φ : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n Φ.tropSeries = BoolSemifield.trivialVal (PowerSeries.coeff n Φ) :=
  coeff_mk n _

@[simp]
theorem suppSet_tropSeries {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    Φ.tropSeries.suppSet = Φ.suppSet := by ext; simp

@[simp]
theorem tropSeries_zero {R : Type*} [Semiring R] : (0 : PowerSeries R).tropSeries = 0 := by
  ext; simp

@[simp]
theorem tropSeries_eq_zero_iff {R : Type*} [Semiring R] {Φ : PowerSeries R} :
    Φ.tropSeries = 0 ↔ Φ = 0 := by
  rw [← suppSet_eq_empty_iff, suppSet_tropSeries, suppSet_eq_empty_iff]

/-- Canonical equivalence $\mathbb{B}[\![t]\!] \simeq \mathcal{P}(\mathbb{N})$ identifying a Boolean
formal power series with its support set of nonzero coefficient indices. -/
noncomputable def boolPowerSeriesEquivSet : PowerSeries BoolSemifield ≃ Set ℕ where
  toFun φ := φ.suppSet
  invFun A := PowerSeries.mk fun n ↦ by classical exact if n ∈ A then 1 else 0
  left_inv φ := by
    ext n; classical simp only [coeff_mk, mem_suppSet_iff]
    rcases BoolSemifield.eq_zero_or_eq_one (coeff n φ) with h | h <;> simp [h]
  right_inv A := by ext n; classical simp [mem_suppSet_iff]

@[simp, grind =]
theorem boolPowerSeriesEquivSet_apply (φ : PowerSeries BoolSemifield) :
    boolPowerSeriesEquivSet φ = φ.suppSet := rfl

/-- Inverse formula for `PowerSeries.boolPowerSeriesEquivSet`. -/
theorem boolPowerSeriesEquivSet_symm_apply (A : Set ℕ) :
    boolPowerSeriesEquivSet.symm A =
      PowerSeries.mk fun n ↦ (by classical exact if n ∈ A then 1 else 0) := rfl

@[simp]
theorem suppSet_boolPowerSeriesEquivSet_symm (A : Set ℕ) :
    (boolPowerSeriesEquivSet.symm A).suppSet = A := boolPowerSeriesEquivSet.apply_symm_apply A

@[simp]
theorem coeff_boolPowerSeriesEquivSet_symm (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    PowerSeries.coeff n (boolPowerSeriesEquivSet.symm A) = if n ∈ A then 1 else 0 := by
  rw [boolPowerSeriesEquivSet_symm_apply, coeff_mk]; congr

/-- Applying `PowerSeries.boolPowerSeriesEquivSet` to `Φ.tropSeries` yields `Φ.suppSet`. -/
theorem boolPowerSeriesEquivSet_tropSeries {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    boolPowerSeriesEquivSet Φ.tropSeries = Φ.suppSet := suppSet_tropSeries Φ

/-- **Exact bridge between `PowerSeries.order` and `PowerSeries.suppSet`**: for every formal power
series `Φ` (including `Φ = 0`, where both sides equal `⊤ : ℕ∞`), `Φ.order` is the infimum in `ℕ∞`
of the cast support indices. -/
theorem order_eq_sInf_suppSet {R : Type*} [Semiring R] (Φ : PowerSeries R) :
    Φ.order = sInf ((Nat.cast : ℕ → ℕ∞) '' Φ.suppSet) := by
  rcases eq_or_ne Φ 0 with rfl | hΦ
  · simp
  · refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩; exact order_le n hn
    · rw [← coe_toNat_order hΦ]; exact sInf_le ⟨Φ.order.toNat, coeff_order hΦ, rfl⟩
end SupportAndTropSeries
end PowerSeries

namespace MvPolynomial
section TropPoly
/-- Support tropicalization $\mathrm{trop}(F) = \sum_{d \in \mathrm{supp}(F)} v_0(c_d) X^d \in
\mathbb{B}[X_\sigma]$ of a multivariate polynomial $F \in R[X_\sigma]$. -/
noncomputable def tropPoly {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) :
    MvPolynomial σ BoolSemifield := by
  classical exact ∑ d ∈ F.support, monomial d (BoolSemifield.trivialVal (F.coeff d))

/-- Definitional unfolding of `MvPolynomial.tropPoly`. -/
theorem tropPoly_def {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) :
    tropPoly F = (by
      classical exact ∑ d ∈ F.support, monomial d (BoolSemifield.trivialVal (F.coeff d))) := rfl

@[simp, grind =]
theorem coeff_tropPoly {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (tropPoly F).coeff d = BoolSemifield.trivialVal (F.coeff d) := by
  classical
  rw [tropPoly_def, coeff_sum]
  by_cases hd : d ∈ F.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; rw [coeff_monomial, ite_eq_right hed.symm]
    · exact fun h ↦ absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hd, BoolSemifield.trivialVal_zero]
    · intro e he; rw [coeff_monomial, ite_eq_right fun h : d = e ↦ hd (h ▸ he)]

@[simp, grind =]
theorem support_tropPoly {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) :
    (tropPoly F).support = F.support := by ext d; simp [mem_support_iff]

@[simp]
theorem tropPoly_zero {σ R : Type*} [CommSemiring R] : tropPoly (0 : MvPolynomial σ R) = 0 := by
  apply MvPolynomial.ext; intro d; simp

@[simp]
theorem tropPoly_eq_zero_iff {σ R : Type*} [CommSemiring R] {F : MvPolynomial σ R} :
    tropPoly F = 0 ↔ F = 0 := by rw [← support_eq_empty, support_tropPoly, support_eq_empty]

/-- Tropicalization of a monomial `monomial d a`. -/
theorem tropPoly_monomial {σ R : Type*} [CommSemiring R] (d : σ →₀ ℕ) (a : R) :
    tropPoly (monomial d a) = monomial d (BoolSemifield.trivialVal a) := by
  classical
  apply MvPolynomial.ext; intro e
  rw [coeff_tropPoly, coeff_monomial, coeff_monomial]; split_ifs <;> simp

/-- Tropicalization of a constant polynomial `C a`. -/
theorem tropPoly_C {σ R : Type*} [CommSemiring R] (a : R) :
    tropPoly (C a : MvPolynomial σ R) = C (BoolSemifield.trivialVal a) := tropPoly_monomial 0 a

@[simp]
theorem tropPoly_one {σ R : Type*} [CommSemiring R] [Nontrivial R] :
    tropPoly (1 : MvPolynomial σ R) = 1 := by
  rw [← C_1, tropPoly_C, BoolSemifield.trivialVal_one, C_1]

@[simp]
theorem tropPoly_X {σ R : Type*} [CommSemiring R] [Nontrivial R] (i : σ) :
    tropPoly (X i : MvPolynomial σ R) = X i := by
  rw [X, tropPoly_monomial, BoolSemifield.trivialVal_one, ← X]
end TropPoly
end MvPolynomial

/-! ### 3. Tropical differential valuation operator and Kapranov's necessary-direction theorem -/

namespace PowerSeries
section TropDerivVal
/-- The $i$-th tropical derivative valuation operator
$\mathrm{val}_i(A) = \inf \{ (a - i : \mathbb{N}\infty) \mid a \in A,\; i \le a \}$. -/
noncomputable def tropDerivVal (i : ℕ) (A : Set ℕ) : ℕ∞ :=
  sInf ((fun a : ℕ ↦ ((a - i : ℕ) : ℕ∞)) '' {a ∈ A | i ≤ a})

/-- Definitional unfolding of `PowerSeries.tropDerivVal`. -/
theorem tropDerivVal_def (i : ℕ) (A : Set ℕ) :
    tropDerivVal i A = sInf ((fun a : ℕ ↦ ((a - i : ℕ) : ℕ∞)) '' {a ∈ A | i ≤ a}) := rfl

@[simp]
theorem tropDerivVal_empty (i : ℕ) : tropDerivVal i ∅ = ⊤ := by simp [tropDerivVal_def]

/-- `PowerSeries.tropDerivVal i` is antitone with respect to set inclusion. -/
theorem tropDerivVal_anti (i : ℕ) {A B : Set ℕ} (hAB : A ⊆ B) :
    tropDerivVal i B ≤ tropDerivVal i A :=
  sInf_le_sInf (Set.image_mono fun _ ⟨ha, hia⟩ ↦ ⟨hAB ha, hia⟩)

/-- At derivative order `0`, `PowerSeries.tropDerivVal 0 A` equals `sInf (Nat.cast '' A)`. -/
theorem tropDerivVal_zero (A : Set ℕ) :
    tropDerivVal 0 A = sInf ((Nat.cast : ℕ → ℕ∞) '' A) := by simp [tropDerivVal_def]

/-- Upper bound `tropDerivVal i A ≤ a - i` from any element `a ∈ A` with `i ≤ a`. -/
theorem tropDerivVal_le_of_mem {i a : ℕ} {A : Set ℕ} (ha : a ∈ A) (hia : i ≤ a) :
    tropDerivVal i A ≤ ((a - i : ℕ) : ℕ∞) := sInf_le ⟨a, ⟨ha, hia⟩, rfl⟩

/-- `PowerSeries.tropDerivVal i A` equals `⊤` if and only if every element of `A` is `< i`. -/
@[simp, grind =]
theorem tropDerivVal_eq_top_iff {i : ℕ} {A : Set ℕ} :
    tropDerivVal i A = ⊤ ↔ ∀ a ∈ A, a < i := by
  refine ⟨fun htop a ha ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnotlt
    have hle := tropDerivVal_le_of_mem ha (le_of_not_gt hnotlt)
    exact (@ENat.natCast_ne_top (a - i)) (top_unique (htop ▸ hle))
  · have hempty : {a ∈ A | i ≤ a} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun ha hia ↦ (hlt a ha).not_ge hia
    rw [tropDerivVal_def, hempty, Set.image_empty, sInf_empty]

/-- `PowerSeries.tropDerivVal i A` is finite (`≠ ⊤`) iff `A` contains an element `≥ i`. -/
theorem tropDerivVal_ne_top_iff {i : ℕ} {A : Set ℕ} :
    tropDerivVal i A ≠ ⊤ ↔ ∃ a ∈ A, i ≤ a := by
  rw [ne_eq, tropDerivVal_eq_top_iff]; push Not; rfl

/-- `PowerSeries.tropDerivVal i A` equals `0` if and only if `i ∈ A`. -/
@[simp, grind =]
theorem tropDerivVal_eq_zero_iff {i : ℕ} {A : Set ℕ} :
    tropDerivVal i A = 0 ↔ i ∈ A := by
  refine ⟨fun h0 ↦ ?_, fun hiA ↦ nonpos_iff_eq_zero.mp
    (by simpa using tropDerivVal_le_of_mem hiA le_rfl)⟩
  by_contra hiA
  have hge : (1 : ℕ∞) ≤ tropDerivVal i A := le_sInf fun _ ⟨a, ⟨ha, hia⟩, hEq⟩ ↦
    hEq ▸ Nat.cast_le.mpr (Nat.sub_pos_of_lt (lt_of_le_of_ne hia (fun h ↦ hiA (h ▸ ha))))
  exact absurd (h0 ▸ hge) (by decide)

/-- Exact singleton formula for `PowerSeries.tropDerivVal i {p}`. -/
theorem tropDerivVal_singleton (i p : ℕ) :
    tropDerivVal i {p} = if i ≤ p then ((p - i : ℕ) : ℕ∞) else ⊤ := by
  split_ifs with hip
  · refine le_antisymm (tropDerivVal_le_of_mem (Set.mem_singleton p) hip) (le_sInf ?_)
    rintro _ ⟨a, ⟨ha, -⟩, rfl⟩; rw [Set.mem_singleton_iff.mp ha]
  · rw [tropDerivVal_eq_top_iff]
    intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact lt_of_not_ge hip

/-- Singleton formula when `i ≤ p`. -/
theorem tropDerivVal_singleton_of_le {i p : ℕ} (hip : i ≤ p) :
    tropDerivVal i {p} = ((p - i : ℕ) : ℕ∞) := by rw [tropDerivVal_singleton, ite_eq_left hip]

/-- Singleton formula when `p < i`. -/
theorem tropDerivVal_singleton_of_lt {i p : ℕ} (hpi : p < i) :
    tropDerivVal i {p} = ⊤ := by rw [tropDerivVal_singleton, ite_eq_right hpi.not_ge]

/-- **Leading-element evaluation**: if `p ∈ A` is the least element of `A` and `i ≤ p`, then
`tropDerivVal i A = p - i`. -/
theorem tropDerivVal_of_least {i p : ℕ} {A : Set ℕ} (hp : p ∈ A) (hmin : ∀ a ∈ A, p ≤ a)
    (hip : i ≤ p) : tropDerivVal i A = ((p - i : ℕ) : ℕ∞) := by
  refine le_antisymm (tropDerivVal_le_of_mem hp hip) (le_sInf ?_)
  rintro _ ⟨a, ⟨ha, -⟩, rfl⟩; exact Nat.cast_le.mpr (Nat.sub_le_sub_right (hmin a ha) i)

/-- **Piecewise shift (leading branch)** for an arbitrary set `A` with two smallest elements
`p < a₁`: when `i ≤ p`, `tropDerivVal i A = p - i`. -/
theorem tropDerivVal_of_two_least_of_le {i p a₁ : ℕ} {A : Set ℕ} (hp : p ∈ A)
    (hpa₁ : p < a₁) (hmin : ∀ a ∈ A, a = p ∨ a₁ ≤ a) (hip : i ≤ p) :
    tropDerivVal i A = ((p - i : ℕ) : ℕ∞) :=
  tropDerivVal_of_least hp (fun a ha ↦ (hmin a ha).elim (fun h ↦ h.ge) (hpa₁.le.trans ·)) hip

/-- **Piecewise shift (sub-leading resonance branch)** for an arbitrary set `A` with two smallest
elements `p < a₁`: when `p < i ≤ a₁`, `tropDerivVal i A = a₁ - i`. -/
theorem tropDerivVal_of_two_least_of_gt_of_le {i p a₁ : ℕ} {A : Set ℕ} (ha₁ : a₁ ∈ A)
    (hmin : ∀ a ∈ A, a = p ∨ a₁ ≤ a) (hpi : p < i) (hia₁ : i ≤ a₁) :
    tropDerivVal i A = ((a₁ - i : ℕ) : ℕ∞) := by
  refine le_antisymm (tropDerivVal_le_of_mem ha₁ hia₁) (le_sInf ?_)
  rintro _ ⟨a, ⟨ha, hia⟩, rfl⟩
  exact (hmin a ha).elim (fun h ↦ absurd (h ▸ hia) hpi.not_ge)
    (fun hle ↦ Nat.cast_le.mpr (Nat.sub_le_sub_right hle i))

/-- **Combined piecewise shift** on `i ≤ a₁` for an arbitrary set `A` whose two smallest elements
are `p < a₁`. -/
theorem tropDerivVal_of_two_least {i p a₁ : ℕ} {A : Set ℕ} (hp : p ∈ A) (ha₁ : a₁ ∈ A)
    (hpa₁ : p < a₁) (hmin : ∀ a ∈ A, a = p ∨ a₁ ≤ a) (hia₁ : i ≤ a₁) :
    tropDerivVal i A = if i ≤ p then ((p - i : ℕ) : ℕ∞) else ((a₁ - i : ℕ) : ℕ∞) := by
  split_ifs with hip
  · exact tropDerivVal_of_two_least_of_le hp hpa₁ hmin hip
  · exact tropDerivVal_of_two_least_of_gt_of_le ha₁ hmin (lt_of_not_ge hip) hia₁

/-- **Pair formula (first branch)**: for `p < a₁` and `i ≤ p`, `tropDerivVal i {p, a₁} = p - i`. -/
theorem tropDerivVal_pair_of_le {i p a₁ : ℕ} (hpa₁ : p < a₁) (hip : i ≤ p) :
    tropDerivVal i {p, a₁} = ((p - i : ℕ) : ℕ∞) :=
  tropDerivVal_of_two_least_of_le (Set.mem_insert p {a₁}) hpa₁
    (fun _ ha ↦ (Set.mem_insert_iff.mp ha).imp_right fun h ↦ (Set.mem_singleton_iff.mp h).ge) hip

/-- **Pair formula (second branch)**: for `p < i ≤ a₁`, `tropDerivVal i {p, a₁} = a₁ - i`. -/
theorem tropDerivVal_pair_of_gt_of_le {i p a₁ : ℕ} (hpi : p < i) (hia₁ : i ≤ a₁) :
    tropDerivVal i {p, a₁} = ((a₁ - i : ℕ) : ℕ∞) :=
  tropDerivVal_of_two_least_of_gt_of_le (Set.mem_insert_of_mem p (Set.mem_singleton a₁))
    (fun _ ha ↦ (Set.mem_insert_iff.mp ha).imp_right fun h ↦ (Set.mem_singleton_iff.mp h).ge)
    hpi hia₁

/-- **Pair formula (third branch)**: for `p < a₁ < i`, `tropDerivVal i {p, a₁} = ⊤`. -/
theorem tropDerivVal_pair_of_gt {i p a₁ : ℕ} (hpa₁ : p < a₁) (ha₁i : a₁ < i) :
    tropDerivVal i {p, a₁} = ⊤ := by
  rw [tropDerivVal_eq_top_iff]; intro a ha
  exact (Set.mem_insert_iff.mp ha).elim (fun h ↦ h ▸ hpa₁.trans ha₁i)
    (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ ha₁i)

/-- **Complete three-branch piecewise pair formula** for `tropDerivVal i {p, a₁}` when `p < a₁`. -/
theorem tropDerivVal_pair {i p a₁ : ℕ} (hpa₁ : p < a₁) :
    tropDerivVal i {p, a₁} =
      if i ≤ p then ((p - i : ℕ) : ℕ∞)
      else if i ≤ a₁ then ((a₁ - i : ℕ) : ℕ∞) else ⊤ := by
  split_ifs with hip hia₁
  · exact tropDerivVal_pair_of_le hpa₁ hip
  · exact tropDerivVal_pair_of_gt_of_le (lt_of_not_ge hip) hia₁
  · exact tropDerivVal_pair_of_gt hpa₁ (lt_of_not_ge hia₁)
end TropDerivVal

section CharZeroDerivativeOrder
/-- **Ultrametric sum minimum attainment** on `PowerSeries R`: whenever `∑ d ∈ s, f d = 0` in
`PowerSeries R`, `s.inf (fun d ↦ (f d).order)` is either `⊤` or attained at two distinct indices
`d₁ ≠ d₂` in `s`. -/
theorem order_inf_eq_top_or_exists_ne_of_sum_eq_zero {ι R : Type*} [Semiring R]
    {s : Finset ι} {f : ι → PowerSeries R} (hsum : ∑ d ∈ s, f d = 0) :
    (s.inf fun d ↦ (f d).order) = ⊤ ∨
      ∃ d₁ ∈ s, ∃ d₂ ∈ s, d₁ ≠ d₂ ∧
        (f d₁).order = (s.inf fun d ↦ (f d).order) ∧
        (f d₂).order = (s.inf fun d ↦ (f d).order) := by
  classical
  by_cases hm : (s.inf fun d ↦ (f d).order) = ⊤
  · exact Or.inl hm
  · right
    have hs_ne : s.Nonempty := by
      by_contra hempty
      exact hm ((Finset.not_nonempty_iff_eq_empty.mp hempty) ▸ Finset.inf_empty)
    obtain ⟨d₁, hd₁, hfd₁⟩ := Finset.exists_mem_eq_inf s hs_ne fun d ↦ (f d).order
    set m : ℕ∞ := s.inf fun d ↦ (f d).order
    set k : ℕ := m.toNat
    have hk : (k : ℕ∞) = m := ENat.natCast_toNat hm
    have hcoeff_d₁ : coeff k (f d₁) ≠ 0 := (order_eq_nat.mp (hfd₁.symm.trans hk.symm)).1
    by_contra huniq; push Not at huniq
    have hzero_other : ∀ d ∈ s, d ≠ d₁ → coeff k (f d) = 0 := fun d hd hne ↦
      coeff_of_lt_order k (hk.trans_lt (lt_of_le_of_ne (Finset.inf_le hd)
        (huniq d₁ hd₁ d hd hne.symm hfd₁.symm).symm))
    have hcoeff_sum : coeff k (∑ d ∈ s, f d) = coeff k (f d₁) := by
      rw [map_sum]; exact Finset.sum_eq_single d₁ hzero_other (fun h ↦ absurd hd₁ h)
    rw [hsum, map_zero] at hcoeff_sum
    exact hcoeff_d₁ hcoeff_sum.symm
variable {R : Type*} [CommSemiring R] [NoZeroDivisors R] [CharZero R]
/-- **Characteristic-zero iterated derivative support identity**: differentiating `Φ` $i$ times
shifts its support by $-i$, i.e., `((derivative)^[i] Φ).suppSet = {k | k + i ∈ Φ.suppSet}`. -/
theorem suppSet_iterate_derivative (Φ : PowerSeries R) (i : ℕ) :
    ((⇑(PowerSeries.derivative (R := R)))^[i] Φ).suppSet = {k : ℕ | k + i ∈ Φ.suppSet} := by
  ext k
  rw [mem_suppSet_iff, Set.mem_ofPred_eq, mem_suppSet_iff, coeff_iterate_derivative]
  have hasc : (((k + 1).ascFactorial i : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos k i).ne'
  exact mul_ne_zero_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hasc, h⟩⟩

/-- **Characteristic-zero derivative-order identity**: for `[CommSemiring R] [NoZeroDivisors R]
[CharZero R]`, `((PowerSeries.derivative)^[i] Φ).order = PowerSeries.tropDerivVal i Φ.suppSet`. -/
theorem order_iterate_derivative (Φ : PowerSeries R) (i : ℕ) :
    ((⇑(PowerSeries.derivative (R := R)))^[i] Φ).order = tropDerivVal i Φ.suppSet := by
  rw [order_eq_sInf_suppSet, suppSet_iterate_derivative, tropDerivVal_def]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k + i, ⟨hk, Nat.le_add_left i k⟩, by rwa [Nat.add_sub_cancel]⟩,
    fun ⟨a, ⟨ha, hia⟩, hx⟩ ↦ ⟨a - i, by rwa [Nat.sub_add_cancel hia], hx⟩⟩
end CharZeroDerivativeOrder
end PowerSeries

namespace MvPolynomial
section TropDiffEvalAndKapranov
/-- Tropical differential monomial evaluation
$E^{\mathrm{trop}}_d(A) = \sum_{i \in \mathrm{supp}(d)} d(i) \cdot \mathrm{val}_i(A) \in
\mathbb{N}\infty$. -/
noncomputable def tropDiffMonomialEval (d : ℕ →₀ ℕ) (A : Set ℕ) : ℕ∞ :=
  d.sum fun i m ↦ m • PowerSeries.tropDerivVal i A

/-- Definitional unfolding of `MvPolynomial.tropDiffMonomialEval`. -/
theorem tropDiffMonomialEval_def (d : ℕ →₀ ℕ) (A : Set ℕ) :
    tropDiffMonomialEval d A = d.sum fun i m ↦ m • PowerSeries.tropDerivVal i A := rfl

@[simp]
theorem tropDiffMonomialEval_zero (A : Set ℕ) : tropDiffMonomialEval 0 A = 0 := by
  simp [tropDiffMonomialEval_def]

@[simp]
theorem tropDiffMonomialEval_add (d₁ d₂ : ℕ →₀ ℕ) (A : Set ℕ) :
    tropDiffMonomialEval (d₁ + d₂) A =
      tropDiffMonomialEval d₁ A + tropDiffMonomialEval d₂ A :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul ℕ _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp]
theorem tropDiffMonomialEval_single (i m : ℕ) (A : Set ℕ) :
    tropDiffMonomialEval (Finsupp.single i m) A = m • PowerSeries.tropDerivVal i A :=
  Finsupp.sum_single_index (zero_smul ℕ (PowerSeries.tropDerivVal i A))

/-- `MvPolynomial.tropDiffMonomialEval d` is antitone with respect to support inclusion. -/
theorem tropDiffMonomialEval_anti (d : ℕ →₀ ℕ) {A B : Set ℕ} (hAB : A ⊆ B) :
    tropDiffMonomialEval d B ≤ tropDiffMonomialEval d A :=
  Finset.sum_le_sum fun i _ ↦ nsmul_le_nsmul_right (PowerSeries.tropDerivVal_anti i hAB) (d i)

/-- Finite-range sum representation of `MvPolynomial.tropDiffMonomialEval d A` when all active
derivative indices in `d.support` are bounded by `r`. -/
theorem tropDiffMonomialEval_eq_sum_range {d : ℕ →₀ ℕ} {r : ℕ} (hd : ∀ i ∈ d.support, i ≤ r)
    (A : Set ℕ) :
    tropDiffMonomialEval d A =
      ∑ i ∈ Finset.range (r + 1), d i • PowerSeries.tropDerivVal i A :=
  Finsupp.sum_of_support_subset d
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i hi))) _ (fun _ _ ↦ zero_smul ℕ _)

/-- Classical Briot–Bouquet indicial exponent bridge: when every active derivative index in
`d.support` satisfies `i ≤ r ≤ p`, `tropDiffMonomialEval d {p} = ∑_{i=0}^r d(i)(p - i)`. -/
theorem tropDiffMonomialEval_singleton_of_le {d : ℕ →₀ ℕ} {r p : ℕ}
    (hd : ∀ i ∈ d.support, i ≤ r) (hrp : r ≤ p) :
    tropDiffMonomialEval d {p} =
      ((∑ i ∈ Finset.range (r + 1), d i * (p - i) : ℕ) : ℕ∞) := by
  rw [tropDiffMonomialEval_eq_sum_range hd, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hdi : d i = 0
  · simp [hdi]
  · rw [PowerSeries.tropDerivVal_singleton_of_le ((hd i (Finsupp.mem_support_iff.mpr hdi)).trans
      hrp), nsmul_eq_mul, Nat.cast_mul]

/-- **Characteristic-zero differential monomial order identity**: over `[CommSemiring R]
[NoZeroDivisors R] [CharZero R]`, for `a ≠ 0`,
`(PowerSeries.diffEval Φ (monomial d a)).order = tropDiffMonomialEval d Φ.suppSet`. -/
theorem order_diffEval_monomial {R : Type*} [CommSemiring R] [NoZeroDivisors R] [CharZero R]
    (Φ : PowerSeries R) (d : ℕ →₀ ℕ) {a : R} (ha : a ≠ 0) :
    (PowerSeries.diffEval Φ (monomial d a)).order = tropDiffMonomialEval d Φ.suppSet := by
  have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
  have hmon : monomial d a = C a * ∏ i ∈ d.support, X i ^ d i := by rw [monomial_eq, Finsupp.prod]
  have hCa_ord : (PowerSeries.C a).order = 0 := by
    rw [← Nat.cast_zero, PowerSeries.order_eq_nat]
    exact ⟨by simpa using ha, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  rw [hmon, map_mul, PowerSeries.diffEval_C, PowerSeries.order_mul, hCa_ord, zero_add, map_prod,
    PowerSeries.order_prod]
  simp only [map_pow, PowerSeries.order_pow, PowerSeries.diffEval_X,
    PowerSeries.order_iterate_derivative]
  rfl

/-- Tropical differential polynomial evaluation
$\mathfrak{P}^{\mathrm{trop}}(A) = \inf_{d \in \mathrm{supp}(\mathfrak{P})} E^{\mathrm{trop}}_d(A)
\in \mathbb{N}\infty$. -/
noncomputable def tropDiffEval (P : MvPolynomial ℕ BoolSemifield) (A : Set ℕ) : ℕ∞ :=
  P.support.inf fun d ↦ tropDiffMonomialEval d A

/-- Definitional unfolding of `MvPolynomial.tropDiffEval`. -/
theorem tropDiffEval_def (P : MvPolynomial ℕ BoolSemifield) (A : Set ℕ) :
    P.tropDiffEval A = P.support.inf fun d ↦ tropDiffMonomialEval d A := rfl

@[simp]
theorem tropDiffEval_zero (A : Set ℕ) : tropDiffEval 0 A = ⊤ := by simp [tropDiffEval_def]

/-- `P.tropDiffEval A` bounds `tropDiffMonomialEval d A` from below for every `d ∈ P.support`. -/
theorem tropDiffEval_le_of_mem_support {P : MvPolynomial ℕ BoolSemifield} {d : ℕ →₀ ℕ}
    (hd : d ∈ P.support) (A : Set ℕ) : P.tropDiffEval A ≤ tropDiffMonomialEval d A :=
  Finset.inf_le hd

@[simp]
theorem tropDiffEval_tropPoly {R : Type*} [CommSemiring R] (F : MvPolynomial ℕ R) (A : Set ℕ) :
    (tropPoly F).tropDiffEval A = F.support.inf fun d ↦ tropDiffMonomialEval d A := by
  rw [tropDiffEval_def, support_tropPoly]

/-- A support set $A \subseteq \mathbb{N}$ is a *tropical differential solution* of
$P \in \mathbb{B}[y_i : i \in \mathbb{N}]$ if either `P.tropDiffEval A = ⊤` or `P.tropDiffEval A`
is attained at two distinct exponent multi-indices `d₁ ≠ d₂` in `P.support`. -/
def IsTropDiffSol (P : MvPolynomial ℕ BoolSemifield) (A : Set ℕ) : Prop :=
  P.tropDiffEval A = ⊤ ∨
    ∃ d₁ ∈ P.support, ∃ d₂ ∈ P.support, d₁ ≠ d₂ ∧
      tropDiffMonomialEval d₁ A = P.tropDiffEval A ∧ tropDiffMonomialEval d₂ A = P.tropDiffEval A

/-- Definitional unfolding of `MvPolynomial.IsTropDiffSol`. -/
theorem isTropDiffSol_def (P : MvPolynomial ℕ BoolSemifield) (A : Set ℕ) :
    P.IsTropDiffSol A = (P.tropDiffEval A = ⊤ ∨ ∃ d₁ ∈ P.support, ∃ d₂ ∈ P.support, d₁ ≠ d₂ ∧
      tropDiffMonomialEval d₁ A = P.tropDiffEval A ∧
      tropDiffMonomialEval d₂ A = P.tropDiffEval A) := rfl

/-- Equivalence unfolding of `MvPolynomial.IsTropDiffSol`. -/
theorem isTropDiffSol_iff {P : MvPolynomial ℕ BoolSemifield} {A : Set ℕ} :
    P.IsTropDiffSol A ↔ P.tropDiffEval A = ⊤ ∨ ∃ d₁ ∈ P.support, ∃ d₂ ∈ P.support, d₁ ≠ d₂ ∧
      tropDiffMonomialEval d₁ A = P.tropDiffEval A ∧
      tropDiffMonomialEval d₂ A = P.tropDiffEval A := Iff.rfl

/-- The tropical differential solution set
$\mathrm{Sol}(P) = \{A \subseteq \mathbb{N} \mid P.\mathrm{IsTropDiffSol}\,A\}$. -/
def tropDiffSolSet (P : MvPolynomial ℕ BoolSemifield) : Set (Set ℕ) := {A | P.IsTropDiffSol A}

/-- Definitional unfolding of `MvPolynomial.tropDiffSolSet`. -/
theorem tropDiffSolSet_def (P : MvPolynomial ℕ BoolSemifield) :
    P.tropDiffSolSet = {A | P.IsTropDiffSol A} := rfl

@[simp, grind =]
theorem mem_tropDiffSolSet_iff {P : MvPolynomial ℕ BoolSemifield} {A : Set ℕ} :
    A ∈ P.tropDiffSolSet ↔ P.IsTropDiffSol A := Iff.rfl

@[simp]
theorem isTropDiffSol_zero (A : Set ℕ) : (0 : MvPolynomial ℕ BoolSemifield).IsTropDiffSol A :=
  Or.inl (tropDiffEval_zero A)

@[simp]
theorem tropDiffSolSet_zero : (0 : MvPolynomial ℕ BoolSemifield).tropDiffSolSet = Set.univ := by
  ext; simp

@[simp]
theorem not_isTropDiffSol_one (A : Set ℕ) :
    ¬ (1 : MvPolynomial ℕ BoolSemifield).IsTropDiffSol A := by
  have hsupp : (1 : MvPolynomial ℕ BoolSemifield).support = {0} := by
    rw [← C_1, C_apply, support_monomial, ite_eq_right one_ne_zero]
  have heval : (1 : MvPolynomial ℕ BoolSemifield).tropDiffEval A = 0 := by
    rw [tropDiffEval_def, hsupp, Finset.inf_singleton, tropDiffMonomialEval_zero]
  rw [isTropDiffSol_iff, heval, hsupp]
  rintro (htop | ⟨d₁, hd₁, d₂, hd₂, hne, -, -⟩)
  · exact (@ENat.natCast_ne_top 0) htop
  · exact hne ((Finset.mem_singleton.mp hd₁).trans (Finset.mem_singleton.mp hd₂).symm)

@[simp]
theorem tropDiffSolSet_one : (1 : MvPolynomial ℕ BoolSemifield).tropDiffSolSet = ∅ := by
  ext; simp

/-- **Bend-deletion characterization** of `MvPolynomial.IsTropDiffSol`: `A` is a tropical
differential solution of `P` if and only if erasing any single exponent `d ∈ P.support` leaves the
infimum `P.tropDiffEval A` unchanged. -/
theorem isTropDiffSol_iff_forall_erase [DecidableEq (ℕ →₀ ℕ)]
    {P : MvPolynomial ℕ BoolSemifield} {A : Set ℕ} :
    P.IsTropDiffSol A ↔ ∀ d ∈ P.support,
      (P.support.erase d).inf (fun e ↦ tropDiffMonomialEval e A) = P.tropDiffEval A := by
  rw [isTropDiffSol_iff, tropDiffEval_def]
  set I := P.support
  set f : (ℕ →₀ ℕ) → ℕ∞ := fun e ↦ tropDiffMonomialEval e A
  refine ⟨fun h d hd ↦ ?_, fun h ↦ ?_⟩
  · rcases h with htop | ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩
    · have hall : ∀ e ∈ I, f e = ⊤ := fun e he ↦ top_unique (htop ▸ Finset.inf_le he)
      rw [htop]
      exact top_unique (Finset.le_inf fun e he ↦ (hall e (Finset.mem_of_mem_erase he)).ge)
    · refine le_antisymm ?_ (Finset.inf_mono (Finset.erase_subset d I))
      by_cases hdd₁ : d₁ = d
      · exact (Finset.inf_le (Finset.mem_erase.mpr
          ⟨fun h₂ ↦ hne (hdd₁.trans h₂.symm), hd₂⟩)).trans_eq hm₂
      · exact (Finset.inf_le (Finset.mem_erase.mpr ⟨hdd₁, hd₁⟩)).trans_eq hm₁
  · by_cases htop : I.inf f = ⊤
    · exact Or.inl htop
    · right
      have hne_I : I.Nonempty := by
        by_contra hempty
        exact htop ((Finset.not_nonempty_iff_eq_empty.mp hempty) ▸ Finset.inf_empty)
      obtain ⟨d₁, hd₁, hmin₁⟩ := Finset.exists_mem_eq_inf I hne_I f
      have herase_eq : (I.erase d₁).inf f = I.inf f := h d₁ hd₁
      have herase_ne : (I.erase d₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.inf_empty] at herase_eq
        exact htop herase_eq.symm
      obtain ⟨d₂, hd₂, hmin₂⟩ := Finset.exists_mem_eq_inf (I.erase d₁) herase_ne f
      rw [Finset.mem_erase] at hd₂
      exact ⟨d₁, hd₁, d₂, hd₂.2, hd₂.1.symm, hmin₁.symm, (herase_eq ▸ hmin₂).symm⟩

/-- When `P.tropDiffEval A ≠ ⊤`, `P.IsTropDiffSol A` is equivalent purely to double attainment of
`P.tropDiffEval A` on `P.support`. -/
theorem isTropDiffSol_iff_exists_ne_of_ne_top {P : MvPolynomial ℕ BoolSemifield} {A : Set ℕ}
    (h : P.tropDiffEval A ≠ ⊤) :
    P.IsTropDiffSol A ↔ ∃ d₁ ∈ P.support, ∃ d₂ ∈ P.support, d₁ ≠ d₂ ∧
      tropDiffMonomialEval d₁ A = P.tropDiffEval A ∧
      tropDiffMonomialEval d₂ A = P.tropDiffEval A :=
  isTropDiffSol_iff.trans (or_iff_right h)

/-- **Finiteness above differential order**: if `P ≠ 0`, every active derivative index in `P` is at
most `r`, and `A` contains an element `p ≥ r`, then `P.tropDiffEval A ≠ ⊤`. -/
theorem tropDiffEval_ne_top_of_ge_order {P : MvPolynomial ℕ BoolSemifield} (hP : P ≠ 0) {r : ℕ}
    (hr : ∀ d ∈ P.support, ∀ i ∈ d.support, i ≤ r) {A : Set ℕ} (hA : ∃ p ∈ A, r ≤ p) :
    P.tropDiffEval A ≠ ⊤ := by
  obtain ⟨p, hpA, hrp⟩ := hA
  obtain ⟨d, hdP⟩ := support_nonempty.mpr hP
  have hd_ne_top : tropDiffMonomialEval d A ≠ ⊤ := by
    rw [tropDiffMonomialEval_def, Finsupp.sum]
    refine Finset.sum_induction (fun i ↦ d i • PowerSeries.tropDerivVal i A) (· ≠ ⊤)
      (fun a b ha hb ↦ ?_) (@ENat.natCast_ne_top 0) (fun i hi ↦ ?_)
    · lift a to ℕ using ha; lift b to ℕ using hb
      exact_mod_cast @ENat.natCast_ne_top (a + b)
    · have hip : i ≤ p := (hr d hdP i hi).trans hrp
      have hval : PowerSeries.tropDerivVal i A ≠ ⊤ := fun htop ↦ (@ENat.natCast_ne_top (p - i))
        (top_unique (htop ▸ PowerSeries.tropDerivVal_le_of_mem hpA hip))
      lift PowerSeries.tropDerivVal i A to ℕ using hval with v
      rw [nsmul_eq_mul]; exact_mod_cast @ENat.natCast_ne_top (d i * v)
  exact fun htop ↦ hd_ne_top (top_unique (htop ▸ tropDiffEval_le_of_mem_support hdP A))

/-- **Kapranov's necessary-direction theorem for differential power series**: over any
characteristic-zero commutative semiring without zero divisors, if `PowerSeries.diffEval Φ F = 0`,
then `Φ.suppSet` is a tropical differential solution of `MvPolynomial.tropPoly F`. -/
theorem isTropDiffSol_suppSet_of_diffEval_eq_zero {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] [CharZero R] {Φ : PowerSeries R} {F : MvPolynomial ℕ R}
    (hF : PowerSeries.diffEval Φ F = 0) :
    (tropPoly F).IsTropDiffSol Φ.suppSet := by
  classical
  have hsum : ∑ d ∈ F.support, PowerSeries.diffEval Φ (monomial d (F.coeff d)) = 0 := by
    rw [← map_sum, ← F.as_sum]; exact hF
  have hord : ∀ d ∈ F.support,
      (PowerSeries.diffEval Φ (monomial d (F.coeff d))).order =
        tropDiffMonomialEval d Φ.suppSet := fun d hd ↦
    order_diffEval_monomial Φ d (mem_support_iff.mp hd)
  have hinf :
      (F.support.inf fun d ↦ (PowerSeries.diffEval Φ (monomial d (F.coeff d))).order) =
        (tropPoly F).tropDiffEval Φ.suppSet := by
    rw [tropDiffEval_tropPoly]; exact Finset.inf_congr rfl hord
  rcases PowerSeries.order_inf_eq_top_or_exists_ne_of_sum_eq_zero hsum with htop |
      ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩
  · exact Or.inl (hinf ▸ htop)
  · rw [isTropDiffSol_iff, support_tropPoly]
    exact Or.inr ⟨d₁, hd₁, d₂, hd₂, hne, by rw [← hord d₁ hd₁, hm₁, hinf],
      by rw [← hord d₂ hd₂, hm₂, hinf]⟩

/-- Unconditional inclusion `suppSet '' diffSolSet F ⊆ (tropPoly F).tropDiffSolSet` for a single
differential equation in characteristic zero. -/
theorem suppSet_image_diffSolSet_subset {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [CharZero R] (F : MvPolynomial ℕ R) :
    PowerSeries.suppSet '' PowerSeries.diffSolSet F ⊆ (tropPoly F).tropDiffSolSet := by
  rintro _ ⟨Φ, hΦ, rfl⟩; exact isTropDiffSol_suppSet_of_diffEval_eq_zero hΦ

/-- **Kapranov's necessary-direction set inclusion**: for every subset `G : Set (MvPolynomial ℕ R)`
over a characteristic-zero commutative semiring without zero divisors,
`PowerSeries.suppSet '' PowerSeries.diffIdealSolSet G ⊆ ⋂ F ∈ G, (tropPoly F).tropDiffSolSet`. -/
theorem suppSet_image_diffIdealSolSet_subset {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [CharZero R] (G : Set (MvPolynomial ℕ R)) :
    PowerSeries.suppSet '' PowerSeries.diffIdealSolSet G ⊆
      ⋂ F ∈ G, (tropPoly F).tropDiffSolSet := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  rw [Set.mem_iInter₂]
  exact fun F hF ↦ isTropDiffSol_suppSet_of_diffEval_eq_zero (hΦ F hF)
end TropDiffEvalAndKapranov
end MvPolynomial

end

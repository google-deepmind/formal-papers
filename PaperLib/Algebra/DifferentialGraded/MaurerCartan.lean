module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Equiv

/-!
# Maurer--Cartan Elements, Flat Connection Twists, and Gauge Equivalence

This module develops Maurer--Cartan elements, flat connection twists, and degree-zero gauge
equivalence for internally `ℤ`-graded differential graded `R`-algebras (`TauCeti.IsDGAlgebra`) on
top of `TauCeti.oddInnerDerivation` and `TauCeti.connectionChange`:

1. **Curvature and Maurer--Cartan locus**: `TauCeti.mcCurvature d a = d a + a ^ 2` governs
   `TauCeti.IsDGAlgebra.isCurvedDGAlgebra_connectionChange`, and `TauCeti.IsMaurerCartan` /
   `TauCeti.maurerCartanSet` cut out `a ∈ 𝒜 1 ∧ mcCurvature d a = 0`.
2. **Bianchi identity, iterated twists, sharp flatness, and functoriality**: for `a ∈ 𝒜 1`,
   `mcCurvature d a ∈ 𝒜 2` satisfies `connectionChange 𝒜 d a (mcCurvature d a) = 0`; twists obey
   `(d^a)^b = d^(a + b)`, `d^0 = d`, `mcCurvature_add_of_mem_one`, and `IsMaurerCartan.add_iff`;
   `(d^a)²(x) = mcCurvature d a * x - x * mcCurvature d a` gives `isDGAlgebra_connectionChange_iff`,
   flat twists, graded-commutative vanishing, and `DGAlgHom.twistMaurerCartan`.
3. **Affine gauge equivalence and twisted conjugation isomorphisms**: `(𝒜 0)ˣ` acts via
   `gaugeTransform d u a = u * a * u⁻¹ - d u * u⁻¹`, intertwining `connectionChange`, conjugating
   `mcCurvature d a` on `𝒜 1`, preserving `IsMaurerCartan` (`maurerCartanMulAction`,
   `maurerCartanSetoid`), and inducing `gaugeConjDGAlgEquiv` and `gaugeConjCohomologyAlgEquiv`.
4. **Nontrivial separation and gauge witnesses**: over every `[CommRing R] [Nontrivial R]`, nonzero
   Maurer--Cartan elements, degree-`1` non-Maurer--Cartan elements, distinct gauge-equivalent
   Maurer--Cartan elements, and non-gauge-equivalent Maurer--Cartan elements.

## Main declarations

- `TauCeti.mcCurvature`, `TauCeti.IsMaurerCartan`, `TauCeti.maurerCartanSet`,
  `TauCeti.IsDGAlgebra.isCurvedDGAlgebra_connectionChange`, `TauCeti.mcCurvature_add_of_mem_one`,
  `TauCeti.IsMaurerCartan.add_iff`, `TauCeti.IsDGAlgebra.isDGAlgebra_connectionChange_iff`,
  `TauCeti.IsMaurerCartan.isDGAlgebra_connectionChange`, `TauCeti.DGAlgHom.twistMaurerCartan`.
- `TauCeti.gaugeTransform`, `TauCeti.IsGaugeEquivalent`, `TauCeti.maurerCartanMulAction`,
  `TauCeti.maurerCartanSetoid`, `TauCeti.IsDGAlgebra.conj_connectionChange`,
  `TauCeti.IsDGAlgebra.mcCurvature_gaugeTransform`, `TauCeti.gaugeConjDGAlgEquiv`,
  `TauCeti.gaugeConjCohomologyAlgEquiv`, `TauCeti.exists_nontrivial_isMaurerCartan_ne_zero`,
  `TauCeti.exists_mem_one_not_isMaurerCartan`, `TauCeti.exists_ne_isMaurerCartan_isGaugeEquivalent`,
  `TauCeti.exists_isMaurerCartan_not_isGaugeEquivalent`.
-/

@[expose] public section

open DirectSum

namespace TauCeti
universe uR uA uB uC

/-! ### 1. Curvature element and Maurer--Cartan locus -/

section CurvatureSemiring
variable {R : Type uR} {A : Type uA} [Semiring R] [Semiring A] [Module R A]

/-- The **Maurer--Cartan curvature element** `F_d(a) := d a + a ^ 2` of `a : A` with respect to an
`R`-linear operator `d : A →ₗ[R] A`. -/
def mcCurvature (d : A →ₗ[R] A) (a : A) : A := d a + a ^ 2

/-- Definitional formula `mcCurvature d a = d a + a ^ 2` for the curvature element. -/
theorem mcCurvature_def (d : A →ₗ[R] A) (a : A) : mcCurvature d a = d a + a ^ 2 := rfl

/-- Product form `mcCurvature d a = d a + a * a` of the Maurer--Cartan curvature element. -/
theorem mcCurvature_eq_add_mul_self (d : A →ₗ[R] A) (a : A) : mcCurvature d a = d a + a * a := by
  rw [mcCurvature_def, sq]

/-- The curvature of `0` vanishes for any `R`-linear operator `d`. -/
@[simp, grind =]
theorem mcCurvature_zero (d : A →ₗ[R] A) : mcCurvature d (0 : A) = 0 := by simp [mcCurvature_def]

/-- When `d = 0`, the curvature of `a` reduces to `a ^ 2`. -/
@[simp, grind =]
theorem mcCurvature_zero_differential (a : A) : mcCurvature (0 : A →ₗ[R] A) a = a ^ 2 := by
  simp [mcCurvature_def]

/-- An element `a : A` is a **Maurer--Cartan element** with respect to `𝒜` and `d` if `a ∈ 𝒜 1`
and `mcCurvature d a = 0`. -/
def IsMaurerCartan (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) (a : A) : Prop :=
  a ∈ 𝒜 1 ∧ mcCurvature d a = 0

/-- Definitional unfolding of `IsMaurerCartan`. -/
theorem isMaurerCartan_def (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) (a : A) :
    IsMaurerCartan 𝒜 d a = (a ∈ 𝒜 1 ∧ mcCurvature d a = 0) := rfl

/-- Characterization of `IsMaurerCartan` by degree-`1` membership and vanishing curvature. -/
@[grind =]
theorem isMaurerCartan_iff {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A} :
    IsMaurerCartan 𝒜 d a ↔ a ∈ 𝒜 1 ∧ mcCurvature d a = 0 := Iff.rfl

/-- The **Maurer--Cartan set** `MC(A, d) := {a : A | IsMaurerCartan 𝒜 d a}`. -/
def maurerCartanSet (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) : Set A := {a | IsMaurerCartan 𝒜 d a}

/-- Definitional equality for `maurerCartanSet`. -/
theorem maurerCartanSet_def (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) :
    maurerCartanSet 𝒜 d = {a | IsMaurerCartan 𝒜 d a} := rfl

/-- Membership in `maurerCartanSet 𝒜 d` is equivalent to `IsMaurerCartan 𝒜 d a`. -/
@[simp, grind =]
theorem mem_maurerCartanSet {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A} :
    a ∈ maurerCartanSet 𝒜 d ↔ IsMaurerCartan 𝒜 d a := Iff.rfl

/-- Zero is always a Maurer--Cartan element. -/
@[simp, grind .]
theorem isMaurerCartan_zero (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) : IsMaurerCartan 𝒜 d 0 :=
  ⟨zero_mem _, mcCurvature_zero d⟩

/-- The Maurer--Cartan locus always contains `0` and is therefore nonempty. -/
theorem maurerCartanSet_nonempty (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) :
    (maurerCartanSet 𝒜 d).Nonempty := ⟨0, isMaurerCartan_zero 𝒜 d⟩

/-- Canonical zero element of `↥(maurerCartanSet 𝒜 d)`. -/
instance instZeroMaurerCartanSet (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) :
    Zero ↥(maurerCartanSet 𝒜 d) := ⟨⟨0, isMaurerCartan_zero 𝒜 d⟩⟩

/-- Coercion of `0 : ↥(maurerCartanSet 𝒜 d)` to `A` is `0`. -/
@[simp]
theorem coe_zero_maurerCartanSet (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) :
    ((0 : ↥(maurerCartanSet 𝒜 d)) : A) = 0 := rfl

/-- Every Maurer--Cartan element lies in homogeneous degree `1`. -/
theorem IsMaurerCartan.mem_one {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A}
    (ha : IsMaurerCartan 𝒜 d a) : a ∈ 𝒜 1 := ha.1

/-- Every Maurer--Cartan element has vanishing curvature `mcCurvature d a = 0`. -/
theorem IsMaurerCartan.mcCurvature_eq_zero {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A}
    (ha : IsMaurerCartan 𝒜 d a) : mcCurvature d a = 0 := ha.2
end CurvatureSemiring

section CurvatureRing
variable {R : Type uR} {A : Type uA} [Semiring R] [Ring A] [Module R A]

/-- A Maurer--Cartan element satisfies `d a = -a ^ 2`. -/
theorem IsMaurerCartan.map_eq_neg_sq {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A}
    (ha : IsMaurerCartan 𝒜 d a) : d a = -a ^ 2 := eq_neg_of_add_eq_zero_left ha.mcCurvature_eq_zero

/-- Product form `d a = -(a * a)` of the Maurer--Cartan equation. -/
theorem IsMaurerCartan.map_eq_neg_mul_self {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {a : A}
    (ha : IsMaurerCartan 𝒜 d a) : d a = -(a * a) := by rw [ha.map_eq_neg_sq, sq]
end CurvatureRing

/-! ### 2. Bianchi identity, iterated twists, sharp flatness, and functoriality -/

section IteratedTwists
variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]

variable (𝒜) in
/-- `oddInnerDerivation` vanishes at `0`. -/
@[simp]
theorem oddInnerDerivation_zero : oddInnerDerivation 𝒜 (0 : A) = 0 := by
  rw [← innerGradedDerivation_one_eq_oddInnerDerivation]; ext x
  simp only [innerGradedDerivation_apply, zero_mul, mul_zero, sub_self, LinearMap.zero_apply]

variable (𝒜) in
/-- Additivity of `oddInnerDerivation 𝒜` in the twisting element. -/
@[simp]
theorem oddInnerDerivation_add (a b : A) :
    oddInnerDerivation 𝒜 (a + b) = oddInnerDerivation 𝒜 a + oddInnerDerivation 𝒜 b := by
  simp only [← innerGradedDerivation_one_eq_oddInnerDerivation]; ext x
  simp only [LinearMap.add_apply, innerGradedDerivation_apply, add_mul, mul_add]; abel

variable (𝒜) in
/-- Negation law for `oddInnerDerivation 𝒜`. -/
@[simp]
theorem oddInnerDerivation_neg (a : A) :
    oddInnerDerivation 𝒜 (-a) = -oddInnerDerivation 𝒜 a := by
  simp only [← innerGradedDerivation_one_eq_oddInnerDerivation]; ext x
  simp only [LinearMap.neg_apply, innerGradedDerivation_apply, neg_mul, mul_neg]; abel

variable (𝒜) in
/-- Subtraction law for `oddInnerDerivation 𝒜`. -/
@[simp]
theorem oddInnerDerivation_sub (a b : A) :
    oddInnerDerivation 𝒜 (a - b) = oddInnerDerivation 𝒜 a - oddInnerDerivation 𝒜 b := by
  rw [sub_eq_add_neg, oddInnerDerivation_add, oddInnerDerivation_neg, ← sub_eq_add_neg]

variable (𝒜) in
/-- Twisting an operator `d` by `0` returns `d`. -/
@[simp]
theorem connectionChange_zero (d : A →ₗ[R] A) : connectionChange 𝒜 d 0 = d := by ext x; simp

variable (𝒜) in
/-- Iterated connection twists add the twisting elements: `(d^a)^b = d^(a + b)`. -/
@[simp]
theorem connectionChange_connectionChange (d : A →ₗ[R] A) (a b : A) :
    connectionChange 𝒜 (connectionChange 𝒜 d a) b = connectionChange 𝒜 d (a + b) := by
  ext x; simp [add_assoc]

/-- **Relative curvature identity**: for arbitrary `a : A` and homogeneous `b ∈ 𝒜 1`,
`mcCurvature d (a + b) = mcCurvature d a + mcCurvature (connectionChange 𝒜 d a) b`. -/
theorem mcCurvature_add_of_mem_one (d : A →ₗ[R] A) (a : A) {b : A} (hb : b ∈ 𝒜 1) :
    mcCurvature d (a + b) = mcCurvature d a + mcCurvature (connectionChange 𝒜 d a) b := by
  rw [mcCurvature_def, mcCurvature_def, mcCurvature_def, map_add,
    connectionChange_apply_of_mem 𝒜 hb d a, Int.negOnePow_one, Units.neg_smul, one_smul]
  noncomm_ring

/-- **Relative Maurer--Cartan equation**: if `a` is Maurer--Cartan for `d`, then for every `b : A`,
`IsMaurerCartan 𝒜 d (a + b) ↔ IsMaurerCartan 𝒜 (connectionChange 𝒜 d a) b`. -/
theorem IsMaurerCartan.add_iff {d : A →ₗ[R] A} {a : A} (ha : IsMaurerCartan 𝒜 d a) (b : A) :
    IsMaurerCartan 𝒜 d (a + b) ↔ IsMaurerCartan 𝒜 (connectionChange 𝒜 d a) b := by
  rw [isMaurerCartan_iff, isMaurerCartan_iff, Submodule.add_mem_iff_right _ ha.mem_one]
  exact and_congr_right fun hb ↦ by
    rw [mcCurvature_add_of_mem_one d a hb, ha.mcCurvature_eq_zero, zero_add]

/-- On a Koszul graded-commutative algebra, the odd inner derivation of any `a ∈ 𝒜 1` vanishes. -/
theorem oddInnerDerivation_eq_zero_of_isGradedCommutative [IsGradedCommutative 𝒜] {a : A}
    (ha : a ∈ 𝒜 1) : oddInnerDerivation 𝒜 a = 0 := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    rw [oddInnerDerivation_apply_of_mem 𝒜 x.property a,
      IsGradedCommutative.mul_comm_of_mem_one_left ha x.property, sub_self, LinearMap.zero_apply]
  | add x y hx hy => simp [hx, hy]

/-- On a Koszul graded-commutative algebra, twisting `d` by `a ∈ 𝒜 1` leaves `d` unchanged. -/
theorem connectionChange_eq_self_of_isGradedCommutative [IsGradedCommutative 𝒜] (d : A →ₗ[R] A)
    {a : A} (ha : a ∈ 𝒜 1) : connectionChange 𝒜 d a = d := by
  ext x; simp [oddInnerDerivation_eq_zero_of_isGradedCommutative ha]

/-- For `a ∈ 𝒜 1`, `oddInnerDerivation 𝒜 a` is a graded derivation of degree `1`. -/
theorem isGradedDerivation_oddInnerDerivation [SetLike.GradedMul 𝒜] {a : A} (ha : a ∈ 𝒜 1) :
    IsGradedDerivation 𝒜 1 (oddInnerDerivation 𝒜 a) := by
  rw [← innerGradedDerivation_one_eq_oddInnerDerivation 𝒜 a]
  exact isGradedDerivation_innerGradedDerivation ha
end IteratedTwists

section BianchiAndFlatness
variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Bridge to `TauCeti.IsDGAlgebra.connectionChange`: twisting `(A, d)` by `a ∈ 𝒜 1` yields a
curved differential graded algebra of curvature `-mcCurvature d a`. -/
theorem IsDGAlgebra.isCurvedDGAlgebra_connectionChange (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : a ∈ 𝒜 1) : IsCurvedDGAlgebra 𝒜 (TauCeti.connectionChange 𝒜 d a) (-mcCurvature d a) := by
  simpa only [mcCurvature_eq_add_mul_self] using hA.connectionChange ha

/-- Twisting the differential of `(A, d)` by `a ∈ 𝒜 1` produces a degree-`1` graded derivation. -/
theorem IsDGAlgebra.isGradedDerivation_connectionChange (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : a ∈ 𝒜 1) : IsGradedDerivation 𝒜 1 (TauCeti.connectionChange 𝒜 d a) where
  map_mem {_ _} hx := (hA.isCurvedDGAlgebra_connectionChange ha).map_mem hx
  leibniz {_ _} hx y := by
    simpa only [one_mul] using (hA.isCurvedDGAlgebra_connectionChange ha).leibniz hx y

/-- For every `a ∈ 𝒜 1` in a differential graded algebra `(A, d)`, `mcCurvature d a ∈ 𝒜 2`. -/
theorem IsDGAlgebra.mcCurvature_mem_two (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 1) :
    mcCurvature d a ∈ 𝒜 2 := by
  rw [mcCurvature_eq_add_mul_self]; exact add_mem (hA.map_mem ha) (SetLike.mul_mem_graded ha ha)

/-- **Algebraic Bianchi Identity (twisted operator form)**: for `a ∈ 𝒜 1`,
`connectionChange 𝒜 d a (mcCurvature d a) = 0`. -/
theorem IsDGAlgebra.connectionChange_mcCurvature (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 1) :
    TauCeti.connectionChange 𝒜 d a (mcCurvature d a) = 0 := by
  have h := (hA.isCurvedDGAlgebra_connectionChange ha).map_curvature
  rwa [map_neg, neg_eq_zero] at h

/-- **Algebraic Bianchi Identity (commutator form)**: for `a ∈ 𝒜 1`,
`d (mcCurvature d a) + a * mcCurvature d a - mcCurvature d a * a = 0`. -/
theorem IsDGAlgebra.map_mcCurvature_add_commutator (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 1) :
    d (mcCurvature d a) + a * mcCurvature d a - mcCurvature d a * a = 0 := by
  have h := hA.connectionChange_mcCurvature ha
  rwa [connectionChange_apply_of_mem 𝒜 (hA.mcCurvature_mem_two ha),
    Int.negOnePow_even _ even_two, one_smul] at h

/-- For `a ∈ 𝒜 1` and `x : A`, `d^a (d^a x) = mcCurvature d a * x - x * mcCurvature d a`. -/
theorem IsDGAlgebra.connectionChange_sq_apply (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 1)
    (x : A) : TauCeti.connectionChange 𝒜 d a (TauCeti.connectionChange 𝒜 d a x) =
      mcCurvature d a * x - x * mcCurvature d a := by
  rw [(hA.isCurvedDGAlgebra_connectionChange ha).sq_eq x, mul_neg, neg_mul, sub_neg_eq_add]; abel

/-- **Sharp Flatness Characterization (`Subring.center`)**: for `a ∈ 𝒜 1`,
`IsDGAlgebra 𝒜 (connectionChange 𝒜 d a) ↔ mcCurvature d a ∈ Subring.center A`. -/
theorem IsDGAlgebra.isDGAlgebra_connectionChange_iff (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 1) :
    IsDGAlgebra 𝒜 (TauCeti.connectionChange 𝒜 d a) ↔ mcCurvature d a ∈ Subring.center A := by
  refine ⟨fun hTw ↦ Subring.mem_center_iff.mpr fun x ↦ ?_, fun hc ↦ ?_⟩
  · have hsq := hA.connectionChange_sq_apply ha x
    rw [hTw.sq_zero x] at hsq; exact (sub_eq_zero.mp hsq.symm).symm
  · exact { map_mem := (hA.isCurvedDGAlgebra_connectionChange ha).map_mem
            sq_zero := fun x ↦ by rw [hA.connectionChange_sq_apply ha x,
              (Subring.mem_center_iff.mp hc x).symm, sub_self]
            leibniz := (hA.isCurvedDGAlgebra_connectionChange ha).leibniz }

/-- **Sharp Flatness Characterization (`Subalgebra.center`)**: for `a ∈ 𝒜 1`,
`IsDGAlgebra 𝒜 (connectionChange 𝒜 d a) ↔ mcCurvature d a ∈ Subalgebra.center R A`. -/
theorem IsDGAlgebra.isDGAlgebra_connectionChange_iff_mem_center (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : a ∈ 𝒜 1) :
    IsDGAlgebra 𝒜 (TauCeti.connectionChange 𝒜 d a) ↔ mcCurvature d a ∈ Subalgebra.center R A := by
  rw [hA.isDGAlgebra_connectionChange_iff ha, Subalgebra.mem_center_iff, Subring.mem_center_iff]

/-- Every Maurer--Cartan element `a ∈ MC(A, d)` twists `(A, d)` into an uncurved differential
graded `R`-algebra `(A, d^a)`. -/
theorem IsMaurerCartan.isDGAlgebra_connectionChange (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : IsMaurerCartan 𝒜 d a) : IsDGAlgebra 𝒜 (TauCeti.connectionChange 𝒜 d a) :=
  (hA.isDGAlgebra_connectionChange_iff ha.mem_one).mpr (ha.mcCurvature_eq_zero ▸ zero_mem _)

/-- Canonical identity equivalence between differential graded algebra structures on `(A, 𝒜)` with
equal differentials `d₁ = d₂`. -/
def DGAlgEquiv.ofDifferentialEq {d₁ d₂ : A →ₗ[R] A} {h₁ : IsDGAlgebra 𝒜 d₁}
    {h₂ : IsDGAlgebra 𝒜 d₂} (hd : d₁ = d₂) : DGAlgEquiv h₁ h₂ :=
  { toAlgEquiv := AlgEquiv.refl, map_mem' := fun hx ↦ hx, map_d' := fun x ↦ by simp [hd] }

/-- Underlying `AlgEquiv` equality for `DGAlgEquiv.ofDifferentialEq`. -/
theorem DGAlgEquiv.ofDifferentialEq_def {d₁ d₂ : A →ₗ[R] A} {h₁ : IsDGAlgebra 𝒜 d₁}
    {h₂ : IsDGAlgebra 𝒜 d₂} (hd : d₁ = d₂) :
    (DGAlgEquiv.ofDifferentialEq (h₁ := h₁) (h₂ := h₂) hd).toAlgEquiv = AlgEquiv.refl := rfl

/-- Pointwise evaluation of `DGAlgEquiv.ofDifferentialEq hd` is the identity map. -/
@[simp, grind =]
theorem DGAlgEquiv.ofDifferentialEq_apply {d₁ d₂ : A →ₗ[R] A} {h₁ : IsDGAlgebra 𝒜 d₁}
    {h₂ : IsDGAlgebra 𝒜 d₂} (hd : d₁ = d₂) (x : A) :
    DGAlgEquiv.ofDifferentialEq (h₁ := h₁) (h₂ := h₂) hd x = x := rfl
end BianchiAndFlatness

section Functoriality
namespace DGAlgHom
variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

/-- Morphisms of differential graded algebras preserve Maurer--Cartan curvature elements. -/
theorem map_mcCurvature (f : DGAlgHom hA hB) (a : A) :
    f (mcCurvature dA a) = mcCurvature dB (f a) := by
  rw [mcCurvature_def, mcCurvature_def, map_add, f.map_d, map_pow]

/-- Morphisms of differential graded algebras map Maurer--Cartan elements to Maurer--Cartan
elements. -/
theorem isMaurerCartan_map (f : DGAlgHom hA hB) {a : A} (ha : IsMaurerCartan 𝒜 dA a) :
    IsMaurerCartan ℬ dB (f a) :=
  ⟨GradedFunLike.map_mem f ha.mem_one,
    by rw [← f.map_mcCurvature, ha.mcCurvature_eq_zero, map_zero]⟩

/-- A morphism `f : (A, d_A) → (B, d_B)` twists along `a ∈ MC(A, d_A)` to a morphism
`f : (A, d_A^a) → (B, d_B^(f a))` of twisted differential graded algebras. -/
def twistMaurerCartan (f : DGAlgHom hA hB) {a : A} (ha : IsMaurerCartan 𝒜 dA a) :
    DGAlgHom (ha.isDGAlgebra_connectionChange hA)
      ((f.isMaurerCartan_map ha).isDGAlgebra_connectionChange hB) where
  toGradedAlgHom := f.toGradedAlgHom
  map_d' x := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous p x =>
      obtain ⟨x, hx⟩ := x; simp only [coe_toGradedAlgHom]
      rw [connectionChange_apply_of_mem ℬ (GradedFunLike.map_mem f hx),
        connectionChange_apply_of_mem 𝒜 hx]
      simpa only [map_sub, map_add, map_mul, Units.smul_def, map_zsmul] using
        congrArg (fun y ↦ y + f a * f x - p.negOnePow • (f x * f a)) (f.map_d x)
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Underlying `GradedAlgHom` equality for `DGAlgHom.twistMaurerCartan`. -/
theorem twistMaurerCartan_def (f : DGAlgHom hA hB) {a : A} (ha : IsMaurerCartan 𝒜 dA a) :
    (f.twistMaurerCartan ha).toGradedAlgHom = f.toGradedAlgHom := rfl

/-- Pointwise evaluation of `f.twistMaurerCartan ha` at `x` equals `f x`. -/
@[simp, grind =]
theorem twistMaurerCartan_apply (f : DGAlgHom hA hB) {a : A} (ha : IsMaurerCartan 𝒜 dA a)
    (x : A) : f.twistMaurerCartan ha x = f x := rfl

/-- The function coercion of `f.twistMaurerCartan ha` coincides with `f`. -/
@[simp]
theorem coe_twistMaurerCartan (f : DGAlgHom hA hB) {a : A} (ha : IsMaurerCartan 𝒜 dA a) :
    ⇑(f.twistMaurerCartan ha) = f := rfl

/-- Twisting `DGAlgHom.id hA` at `a ∈ MC(A, d_A)` yields the canonical identity morphism. -/
@[simp]
theorem twistMaurerCartan_id {a : A} (ha : IsMaurerCartan 𝒜 dA a) :
    (DGAlgHom.id hA).twistMaurerCartan ha =
      (DGAlgEquiv.ofDifferentialEq (h₁ := ha.isDGAlgebra_connectionChange hA)
        (by simp)).toDGAlgHom := by ext x; simp

/-- Twisting morphisms of differential graded algebras respects composition. -/
@[simp]
theorem twistMaurerCartan_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) {a : A}
    (ha : IsMaurerCartan 𝒜 dA a) : (g.comp f).twistMaurerCartan ha =
      (DGAlgEquiv.ofDifferentialEq (by simp)).toDGAlgHom.comp
        ((g.twistMaurerCartan (f.isMaurerCartan_map ha)).comp (f.twistMaurerCartan ha)) := by
  ext x; simp
end DGAlgHom
end Functoriality

/-! ### 3. Degree-zero gauge transformations, covariance, and twisted conjugation equivalences -/

section GaugeTheory
variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

private lemma gradeZero_unit_mul_inv (u : (𝒜 0)ˣ) :
    ((u : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) = 1 :=
  congrArg (Subtype.val : 𝒜 0 → A) (Units.mul_inv u)

private lemma gradeZero_inv_mul_unit (u : (𝒜 0)ˣ) :
    (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * ((u : 𝒜 0) : A) = 1 :=
  congrArg (Subtype.val : 𝒜 0 → A) (Units.inv_mul u)

/-- The **affine gauge transformation** `u ↦ (a ↦ u * a * u⁻¹ - d u * u⁻¹)` of a degree-`0` unit
`u : (𝒜 0)ˣ` on `A` with respect to `d : A →ₗ[R] A`. -/
def gaugeTransform (d : A →ₗ[R] A) (u : (𝒜 0)ˣ) (a : A) : A :=
  ((u : 𝒜 0) : A) * a * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) -
    d ((u : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)

/-- Definitional formula for `gaugeTransform`. -/
theorem gaugeTransform_def (d : A →ₗ[R] A) (u : (𝒜 0)ˣ) (a : A) :
    gaugeTransform d u a = ((u : 𝒜 0) : A) * a * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) -
      d ((u : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := rfl

/-- Evaluating `gaugeTransform d u` at `0` yields the pure gauge term `-(d u * u⁻¹)`. -/
theorem gaugeTransform_zero_right (d : A →ₗ[R] A) (u : (𝒜 0)ˣ) :
    gaugeTransform d u 0 = -(d ((u : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)) := by
  simp [gaugeTransform_def]

variable (𝒜) in
/-- Two elements `a, b : A` are **gauge equivalent** in `(A, 𝒜, d)` if some `u : (𝒜 0)ˣ` satisfies
`gaugeTransform d u a = b`. -/
def IsGaugeEquivalent (d : A →ₗ[R] A) (a b : A) : Prop := ∃ u : (𝒜 0)ˣ, gaugeTransform d u a = b

variable (𝒜) in
/-- Definitional unfolding of `IsGaugeEquivalent`. -/
theorem isGaugeEquivalent_def (d : A →ₗ[R] A) (a b : A) :
    IsGaugeEquivalent 𝒜 d a b = (∃ u : (𝒜 0)ˣ, gaugeTransform d u a = b) := rfl

/-- Characterization of `IsGaugeEquivalent` by existence of a degree-`0` gauge unit `u`. -/
@[simp, grind =]
theorem isGaugeEquivalent_iff {a b : A} :
    IsGaugeEquivalent 𝒜 d a b ↔ ∃ u : (𝒜 0)ˣ, gaugeTransform d u a = b := Iff.rfl

/-- Derivative formula `d (u⁻¹) = -(u⁻¹ * d u * u⁻¹)` for any degree-`0` unit `u : (𝒜 0)ˣ`. -/
theorem IsDGAlgebra.map_inv_gradeZero_unit (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) :
    d (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) =
      -((((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * d ((u : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)) := by
  let u₀ : A := ((u : 𝒜 0) : A); let v₀ : A := (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)
  have hd1 : d u₀ * v₀ + u₀ * d v₀ = 0 := by
    rw [← hA.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (u : 𝒜 0).property v₀,
      gradeZero_unit_mul_inv u, hA.map_one_eq_zero]
  have hmul := congrArg (v₀ * ·) hd1
  rw [mul_add, mul_zero, ← mul_assoc v₀ u₀, gradeZero_inv_mul_unit u, one_mul, ← mul_assoc] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

/-- Identity action law `gaugeTransform d 1 a = a`. -/
@[simp]
theorem IsDGAlgebra.gaugeTransform_one (hA : IsDGAlgebra 𝒜 d) (a : A) :
    gaugeTransform d (1 : (𝒜 0)ˣ) a = a := by
  change ((1 : 𝒜 0) : A) * a * ((1 : 𝒜 0) : A) - d ((1 : 𝒜 0) : A) * ((1 : 𝒜 0) : A) = a
  simp [hA.map_one_eq_zero]

/-- Multiplicative left-action law `gaugeTransform d (u * v) a =
gaugeTransform d u (gaugeTransform d v a)` for `u, v : (𝒜 0)ˣ`. -/
theorem IsDGAlgebra.gaugeTransform_mul (hA : IsDGAlgebra 𝒜 d) (u v : (𝒜 0)ˣ) (a : A) :
    gaugeTransform d (u * v) a = gaugeTransform d u (gaugeTransform d v a) := by
  let u₀ : A := ((u : 𝒜 0) : A); let v₀ : A := ((v : 𝒜 0) : A)
  let ui : A := (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A); let vi : A := (((v⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)
  have hv : v₀ * vi = 1 := gradeZero_unit_mul_inv v
  have hduv : d (((u * v : (𝒜 0)ˣ) : 𝒜 0) : A) = d u₀ * v₀ + u₀ * d v₀ :=
    hA.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (u : 𝒜 0).property v₀
  have hinv : ((((u * v)⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) = vi * ui := by rw [mul_inv_rev]; rfl
  have hcoe : (((u * v : (𝒜 0)ˣ) : 𝒜 0) : A) = u₀ * v₀ := rfl
  rw [gaugeTransform_def, gaugeTransform_def, gaugeTransform_def, hduv, hinv, hcoe]
  calc (u₀ * v₀) * a * (vi * ui) - (d u₀ * v₀ + u₀ * d v₀) * (vi * ui)
      = u₀ * (v₀ * a * vi - d v₀ * vi) * ui - d u₀ * (v₀ * vi) * ui := by noncomm_ring
    _ = u₀ * (v₀ * a * vi - d v₀ * vi) * ui - d u₀ * ui := by rw [hv, mul_one]

/-- Left cancellation of `gaugeTransform d u⁻¹` with `gaugeTransform d u`. -/
@[simp]
theorem IsDGAlgebra.gaugeTransform_inv_gaugeTransform (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ)
    (a : A) : gaugeTransform d u⁻¹ (gaugeTransform d u a) = a := by
  rw [← hA.gaugeTransform_mul, inv_mul_cancel, hA.gaugeTransform_one]

/-- Right cancellation of `gaugeTransform d u` with `gaugeTransform d u⁻¹`. -/
@[simp]
theorem IsDGAlgebra.gaugeTransform_gaugeTransform_inv (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ)
    (a : A) : gaugeTransform d u (gaugeTransform d u⁻¹ a) = a := by
  rw [← hA.gaugeTransform_mul, mul_inv_cancel, hA.gaugeTransform_one]

/-- Affine gauge transformations preserve the homogeneous degree-`1` submodule `𝒜 1`. -/
theorem IsDGAlgebra.gaugeTransform_mem_one (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) {a : A}
    (ha : a ∈ 𝒜 1) : gaugeTransform d u a ∈ 𝒜 1 := by
  rw [gaugeTransform_def]
  have hu1 : ((u : 𝒜 0) : A) * a ∈ 𝒜 1 := by
      simpa using SetLike.mul_mem_graded (u : 𝒜 0).property ha
  exact sub_mem (by simpa using SetLike.mul_mem_graded hu1 ((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0).property)
    (by simpa using SetLike.mul_mem_graded (hA.map_mem (u : 𝒜 0).property) ((u⁻¹ :
        (𝒜 0)ˣ) : 𝒜 0).property)

/-- `gaugeTransform d u a` belongs to `𝒜 1` iff `a ∈ 𝒜 1`. -/
@[simp]
theorem IsDGAlgebra.gaugeTransform_mem_one_iff (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) (a : A) :
    gaugeTransform d u a ∈ 𝒜 1 ↔ a ∈ 𝒜 1 :=
  ⟨fun h ↦ by simpa [hA.gaugeTransform_inv_gaugeTransform] using hA.gaugeTransform_mem_one u⁻¹ h,
    fun h ↦ hA.gaugeTransform_mem_one u h⟩

/-- Gauge equivalence is reflexive on any differential graded algebra. -/
theorem IsGaugeEquivalent.refl (hA : IsDGAlgebra 𝒜 d) (a : A) : IsGaugeEquivalent 𝒜 d a a :=
  ⟨1, hA.gaugeTransform_one a⟩

/-- Gauge equivalence is symmetric on any differential graded algebra. -/
theorem IsGaugeEquivalent.symm (hA : IsDGAlgebra 𝒜 d) {a b : A} (h : IsGaugeEquivalent 𝒜 d a b) :
    IsGaugeEquivalent 𝒜 d b a := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u⁻¹, hA.gaugeTransform_inv_gaugeTransform u a⟩

/-- Gauge equivalence is transitive on any differential graded algebra. -/
theorem IsGaugeEquivalent.trans (hA : IsDGAlgebra 𝒜 d) {a b c : A}
    (h₁ : IsGaugeEquivalent 𝒜 d a b) (h₂ : IsGaugeEquivalent 𝒜 d b c) :
    IsGaugeEquivalent 𝒜 d a c := by
  obtain ⟨u, rfl⟩ := h₁; obtain ⟨v, rfl⟩ := h₂; exact ⟨v * u, hA.gaugeTransform_mul v u a⟩

/-- Gauge equivalence `IsGaugeEquivalent 𝒜 d` is an equivalence relation on `A`. -/
theorem equivalence_isGaugeEquivalent (hA : IsDGAlgebra 𝒜 d) :
    Equivalence (IsGaugeEquivalent 𝒜 d) :=
  ⟨fun a ↦ .refl hA a, fun h ↦ h.symm hA, fun h₁ h₂ ↦ h₁.trans hA h₂⟩

/-- **Operator Intertwining Formula**: conjugating `connectionChange 𝒜 d a` by `u : (𝒜 0)ˣ` yields
`connectionChange 𝒜 d (gaugeTransform d u a)`. -/
theorem IsDGAlgebra.conj_connectionChange (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) (a x : A) :
    ((u : 𝒜 0) : A) *
        TauCeti.connectionChange 𝒜 d a ((((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * x * ((u : 𝒜 0) : A)) *
        (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) =
      TauCeti.connectionChange 𝒜 d (gaugeTransform d u a) x := by
  let u₀ : A := ((u : 𝒜 0) : A); let v₀ : A := (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)
  have huv : u₀ * v₀ = 1 := gradeZero_unit_mul_inv u
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy =>
    simp only [mul_add, add_mul] at hx hy ⊢
    calc u₀ * TauCeti.connectionChange 𝒜 d a (v₀ * x * u₀ + v₀ * y * u₀) * v₀
        = u₀ * TauCeti.connectionChange 𝒜 d a (v₀ * x * u₀) * v₀ +
            u₀ * TauCeti.connectionChange 𝒜 d a (v₀ * y * u₀) * v₀ := by rw [map_add]; noncomm_ring
      _ = TauCeti.connectionChange 𝒜 d (gaugeTransform d u a) x +
            TauCeti.connectionChange 𝒜 d (gaugeTransform d u a) y := by rw [hx, hy]
      _ = TauCeti.connectionChange 𝒜 d (gaugeTransform d u a) (x + y) := (map_add _ x y).symm
  | @homogeneous p x =>
    obtain ⟨x, hx⟩ := x; simp only
    have hvx : v₀ * x ∈ 𝒜 p := by
        simpa using SetLike.mul_mem_graded ((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0).property hx
    have hvxu : v₀ * x * u₀ ∈ 𝒜 p := by simpa using SetLike.mul_mem_graded hvx (u : 𝒜 0).property
    have hdvxu : d (v₀ * x * u₀) =
        (-(v₀ * d u₀ * v₀) * x + v₀ * d x) * u₀ + p.negOnePow • (v₀ * x * d u₀) := by
      rw [hA.leibniz hvx u₀,
        hA.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero ((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0).property x,
        hA.map_inv_gradeZero_unit u]
    rw [connectionChange_apply_of_mem 𝒜 hvxu, connectionChange_apply_of_mem 𝒜 hx, hdvxu,
      gaugeTransform_def]
    change u₀ * (((-(v₀ * d u₀ * v₀) * x + v₀ * d x) * u₀ + p.negOnePow • (v₀ * x * d u₀)) +
        a * (v₀ * x * u₀) - p.negOnePow • (v₀ * x * u₀ * a)) * v₀ =
      d x + (u₀ * a * v₀ - d u₀ * v₀) * x - p.negOnePow • (x * (u₀ * a * v₀ - d u₀ * v₀))
    rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
      simp only [hp, Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul]
    · rw [show u₀ * (((-(v₀ * d u₀ * v₀) * x + v₀ * d x) * u₀ + v₀ * x * d u₀) +
            a * (v₀ * x * u₀) - v₀ * x * u₀ * a) * v₀ =
          -((u₀ * v₀) * d u₀ * v₀ * x * (u₀ * v₀)) + (u₀ * v₀) * d x * (u₀ * v₀) +
            (u₀ * v₀) * x * d u₀ * v₀ + u₀ * a * v₀ * x * (u₀ * v₀) -
            (u₀ * v₀) * x * u₀ * a * v₀ by noncomm_ring, huv]; noncomm_ring
    · rw [show u₀ * (((-(v₀ * d u₀ * v₀) * x + v₀ * d x) * u₀ + -(v₀ * x * d u₀)) +
            a * (v₀ * x * u₀) - -(v₀ * x * u₀ * a)) * v₀ =
          -((u₀ * v₀) * d u₀ * v₀ * x * (u₀ * v₀)) + (u₀ * v₀) * d x * (u₀ * v₀) -
            (u₀ * v₀) * x * d u₀ * v₀ + u₀ * a * v₀ * x * (u₀ * v₀) +
            (u₀ * v₀) * x * u₀ * a * v₀ by noncomm_ring, huv]; noncomm_ring

/-- **Curvature Covariance**: for `u : (𝒜 0)ˣ` and `a ∈ 𝒜 1`,
`mcCurvature d (gaugeTransform d u a) = u * mcCurvature d a * u⁻¹`. -/
theorem IsDGAlgebra.mcCurvature_gaugeTransform (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) {a : A}
    (ha : a ∈ 𝒜 1) : mcCurvature d (gaugeTransform d u a) =
      ((u : 𝒜 0) : A) * mcCurvature d a * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := by
  let u₀ : A := ((u : 𝒜 0) : A); let v₀ : A := (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)
  have hvu : v₀ * u₀ = 1 := gradeZero_inv_mul_unit u
  have hua : u₀ * a ∈ 𝒜 1 := by simpa using SetLike.mul_mem_graded (u : 𝒜 0).property ha
  have hdu : d u₀ ∈ 𝒜 1 := by simpa using hA.map_mem (u : 𝒜 0).property
  have hd_uav : d (u₀ * a * v₀) = (d u₀ * a + u₀ * d a) * v₀ + u₀ * a * (v₀ * d u₀ * v₀) := by
    rw [hA.leibniz hua v₀, hA.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (u : 𝒜 0).property a,
      hA.map_inv_gradeZero_unit u, Int.negOnePow_one, Units.neg_smul, one_smul, mul_neg, neg_neg]
  have hd_duv : d (d u₀ * v₀) = d u₀ * (v₀ * d u₀ * v₀) := by
    rw [hA.leibniz hdu v₀, hA.sq_zero u₀, zero_mul, zero_add, hA.map_inv_gradeZero_unit u,
      Int.negOnePow_one, Units.neg_smul, one_smul, mul_neg, neg_neg]
  rw [mcCurvature_def, mcCurvature_def, gaugeTransform_def, map_sub, hd_uav, hd_duv]
  change (d u₀ * a + u₀ * d a) * v₀ + u₀ * a * (v₀ * d u₀ * v₀) - d u₀ * (v₀ * d u₀ * v₀) +
      (u₀ * a * v₀ - d u₀ * v₀) ^ 2 = u₀ * (d a + a ^ 2) * v₀
  calc (d u₀ * a + u₀ * d a) * v₀ + u₀ * a * (v₀ * d u₀ * v₀) - d u₀ * (v₀ * d u₀ * v₀) +
        (u₀ * a * v₀ - d u₀ * v₀) ^ 2
      = d u₀ * a * v₀ + u₀ * d a * v₀ + u₀ * a * (v₀ * u₀) * a * v₀ -
          d u₀ * (v₀ * u₀) * a * v₀ := by noncomm_ring
    _ = u₀ * (d a + a ^ 2) * v₀ := by rw [hvu]; noncomm_ring

/-- Affine gauge transformations preserve the Maurer--Cartan locus for arbitrary `a : A`. -/
@[simp, grind =]
theorem IsDGAlgebra.isMaurerCartan_gaugeTransform_iff (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ)
    (a : A) : IsMaurerCartan 𝒜 d (gaugeTransform d u a) ↔ IsMaurerCartan 𝒜 d a := by
  have fwd : ∀ (v : (𝒜 0)ˣ) {x : A},
      IsMaurerCartan 𝒜 d x → IsMaurerCartan 𝒜 d (gaugeTransform d v x) :=
    fun v {_} hx ↦ ⟨hA.gaugeTransform_mem_one v hx.mem_one, by
      rw [hA.mcCurvature_gaugeTransform v hx.mem_one, hx.mcCurvature_eq_zero, mul_zero, zero_mul]⟩
  exact ⟨fun h ↦ by simpa [hA.gaugeTransform_inv_gaugeTransform] using fwd u⁻¹ h, fun h ↦ fwd u h⟩

/-- Scalar action of `(𝒜 0)ˣ` on `↥(maurerCartanSet 𝒜 d)` by affine gauge transformations. -/
@[instance_reducible]
def maurerCartanSMul (hA : IsDGAlgebra 𝒜 d) : SMul (𝒜 0)ˣ ↥(maurerCartanSet 𝒜 d) where
  smul u a := ⟨gaugeTransform d u a.val,
      (hA.isMaurerCartan_gaugeTransform_iff u a.val).mpr a.property⟩

/-- Left multiplicative group action of `(𝒜 0)ˣ` on `↥(maurerCartanSet 𝒜 d)` by affine gauge
transformations. -/
@[instance_reducible]
def maurerCartanMulAction (hA : IsDGAlgebra 𝒜 d) : MulAction (𝒜 0)ˣ ↥(maurerCartanSet 𝒜 d) :=
  let _ := maurerCartanSMul hA
  { one_smul := fun a ↦ Subtype.ext (hA.gaugeTransform_one a.val)
    mul_smul := fun u v a ↦ Subtype.ext (hA.gaugeTransform_mul u v a.val) }

/-- Coercion of the gauge action `u • a` on `↥(maurerCartanSet 𝒜 d)` equals
`gaugeTransform d u a.1`. -/
@[simp]
theorem coe_maurerCartanSMul (hA : IsDGAlgebra 𝒜 d) (u : (𝒜 0)ˣ) (a : ↥(maurerCartanSet 𝒜 d)) :
    let _ := maurerCartanSMul hA; ((u • a : ↥(maurerCartanSet 𝒜 d)) : A) =
        gaugeTransform d u a.val :=
  rfl

/-- The gauge equivalence `Setoid` on `↥(maurerCartanSet 𝒜 d)` induced by `IsGaugeEquivalent`. -/
@[instance_reducible]
def maurerCartanSetoid (hA : IsDGAlgebra 𝒜 d) : Setoid ↥(maurerCartanSet 𝒜 d) :=
  { r := fun a b ↦ IsGaugeEquivalent 𝒜 d a.val b.val
    iseqv := ⟨fun a ↦ .refl hA a.val, fun h ↦ h.symm hA, fun h₁ h₂ ↦ h₁.trans hA h₂⟩ }

/-- Definitional relation of `maurerCartanSetoid`. -/
theorem maurerCartanSetoid_def (hA : IsDGAlgebra 𝒜 d) (a b : ↥(maurerCartanSet 𝒜 d)) :
    (maurerCartanSetoid hA).r a b = IsGaugeEquivalent 𝒜 d a.val b.val := rfl

/-- Equivalence relation `a ≈ b` under `maurerCartanSetoid hA` is `IsGaugeEquivalent 𝒜 d a.1 b.1`.
-/
@[simp]
theorem maurerCartanSetoid_rel_iff (hA : IsDGAlgebra 𝒜 d) {a b : ↥(maurerCartanSet 𝒜 d)} :
    let _ := maurerCartanSetoid hA; a ≈ b ↔ IsGaugeEquivalent 𝒜 d a.val b.val := Iff.rfl

/-! #### Inner conjugation and twisted differential graded algebra equivalences -/

/-- Inner conjugation `Ad_u(x) := u * x * u⁻¹` by `u : (𝒜 0)ˣ` as an `R`-algebra automorphism. -/
def gradeZeroConjAlgEquiv (u : (𝒜 0)ˣ) : A ≃ₐ[R] A :=
  let u₀ : A := ((u : 𝒜 0) : A); let v₀ : A := (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)
  { toFun := fun x ↦ u₀ * x * v₀, invFun := fun x ↦ v₀ * x * u₀
    left_inv := fun x ↦ by
      dsimp only; rw [show v₀ * (u₀ * x * v₀) * u₀ = (v₀ * u₀) * x * (v₀ * u₀) by noncomm_ring,
        gradeZero_inv_mul_unit u, one_mul, mul_one]
    right_inv := fun x ↦ by
      dsimp only; rw [show u₀ * (v₀ * x * u₀) * v₀ = (u₀ * v₀) * x * (u₀ * v₀) by noncomm_ring,
        gradeZero_unit_mul_inv u, one_mul, mul_one]
    map_mul' := fun x y ↦ by
      rw [show (u₀ * x * v₀) * (u₀ * y * v₀) = u₀ * x * (v₀ * u₀) * y * v₀ by noncomm_ring,
        gradeZero_inv_mul_unit u]; noncomm_ring
    map_add' := fun _ _ ↦ by noncomm_ring
    map_smul' := fun r x ↦ by rw [mul_smul_comm, smul_mul_assoc] }

/-- Underlying function formula for `gradeZeroConjAlgEquiv`. -/
theorem gradeZeroConjAlgEquiv_def (u : (𝒜 0)ˣ) :
    ⇑(gradeZeroConjAlgEquiv u) = fun x ↦ ((u : 𝒜 0) : A) * x * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := rfl

/-- Pointwise evaluation of `gradeZeroConjAlgEquiv u` at `x` is `u * x * u⁻¹`. -/
@[simp, grind =]
theorem gradeZeroConjAlgEquiv_apply (u : (𝒜 0)ˣ) (x : A) :
    gradeZeroConjAlgEquiv u x = ((u : 𝒜 0) : A) * x * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := rfl

/-- The inverse of `gradeZeroConjAlgEquiv u` is `gradeZeroConjAlgEquiv u⁻¹`. -/
@[simp, grind =]
theorem gradeZeroConjAlgEquiv_symm (u : (𝒜 0)ˣ) :
    (gradeZeroConjAlgEquiv u).symm = gradeZeroConjAlgEquiv u⁻¹ := by
  ext x; change (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * x * ((u : 𝒜 0) : A) =
    (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * x * ((((u⁻¹⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A))
  rw [inv_inv]

/-- Conjugation by `1 : (𝒜 0)ˣ` is the identity algebra equivalence `AlgEquiv.refl`. -/
@[simp]
theorem gradeZeroConjAlgEquiv_one : gradeZeroConjAlgEquiv (1 : (𝒜 0)ˣ) = AlgEquiv.refl := by
  ext x; change ((1 : 𝒜 0) : A) * x * ((1 : 𝒜 0) : A) = x; simp

/-- Multiplicativity of `gradeZeroConjAlgEquiv`: conjugation by `u * v` composes `v` then `u`. -/
@[simp]
theorem gradeZeroConjAlgEquiv_mul (u v : (𝒜 0)ˣ) :
    gradeZeroConjAlgEquiv (u * v) = (gradeZeroConjAlgEquiv v).trans (gradeZeroConjAlgEquiv u) := by
  ext x
  have hinv : ((((u * v)⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) =
      (((v⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := by rw [mul_inv_rev]; rfl
  simp only [gradeZeroConjAlgEquiv_apply, AlgEquiv.trans_apply, hinv]
  change ((u : 𝒜 0) : A) * ((v : 𝒜 0) : A) * x *
      ((((v⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A)) = _
  noncomm_ring

/-- Inner conjugation by `u : (𝒜 0)ˣ` preserves every homogeneous piece `𝒜 p`. -/
theorem gradeZeroConjAlgEquiv_map_mem (u : (𝒜 0)ˣ) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) :
    gradeZeroConjAlgEquiv u x ∈ 𝒜 p := by
  have hux : ((u : 𝒜 0) : A) * x ∈ 𝒜 p := by
      simpa using SetLike.mul_mem_graded (u : 𝒜 0).property hx
  simpa [gradeZeroConjAlgEquiv_apply] using SetLike.mul_mem_graded hux ((u⁻¹ :
      (𝒜 0)ˣ) : 𝒜 0).property

/-- **Twisted Conjugation Isomorphism**: for `a ∈ MC(A, d)` and `u : (𝒜 0)ˣ`, inner conjugation
`Ad_u(x) = u * x * u⁻¹` is an isomorphism of twisted differential graded `R`-algebras
`(A, d^a) ≃ (A, d^(gaugeTransform d u a))`. -/
def gaugeConjDGAlgEquiv (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) : DGAlgEquiv (ha.isDGAlgebra_connectionChange hA)
      ((hA.isMaurerCartan_gaugeTransform_iff u a).mpr ha |>.isDGAlgebra_connectionChange hA) where
  toAlgEquiv := gradeZeroConjAlgEquiv u
  map_mem' hx := gradeZeroConjAlgEquiv_map_mem u hx
  map_d' x := by
    rw [← hA.conj_connectionChange u a (gradeZeroConjAlgEquiv u x)]
    have hcancel : (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * gradeZeroConjAlgEquiv u x * ((u : 𝒜 0) : A) =
        x := (gradeZeroConjAlgEquiv u).left_inv x
    rw [hcancel]; rfl

/-- Underlying function equality for `gaugeConjDGAlgEquiv`. -/
theorem gaugeConjDGAlgEquiv_def (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) : ⇑(gaugeConjDGAlgEquiv hA ha u) = gradeZeroConjAlgEquiv u := rfl

/-- The underlying `AlgEquiv` of `gaugeConjDGAlgEquiv hA ha u` is `gradeZeroConjAlgEquiv u`. -/
@[simp]
theorem gaugeConjDGAlgEquiv_toAlgEquiv (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) : (gaugeConjDGAlgEquiv hA ha u).toAlgEquiv = gradeZeroConjAlgEquiv u := rfl

/-- Pointwise evaluation of `gaugeConjDGAlgEquiv hA ha u` at `x` is `u * x * u⁻¹`. -/
@[simp, grind =]
theorem gaugeConjDGAlgEquiv_apply (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) (x : A) :
    gaugeConjDGAlgEquiv hA ha u x = ((u : 𝒜 0) : A) * x * (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := rfl

/-- The inverse of `gaugeConjDGAlgEquiv hA ha u` is `gaugeConjDGAlgEquiv` for `u⁻¹` up to
`gaugeTransform d u⁻¹ (gaugeTransform d u a) = a`. -/
@[simp]
theorem gaugeConjDGAlgEquiv_symm (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) : (gaugeConjDGAlgEquiv hA ha u).symm =
      (gaugeConjDGAlgEquiv hA ((hA.isMaurerCartan_gaugeTransform_iff u a).mpr ha) u⁻¹).trans
        (DGAlgEquiv.ofDifferentialEq (by rw [hA.gaugeTransform_inv_gaugeTransform])) := by
  ext x; exact DFunLike.congr_fun (gradeZeroConjAlgEquiv_symm u) x

/-- Pointwise evaluation of `(gaugeConjDGAlgEquiv hA ha u).symm` at `x` is `u⁻¹ * x * u`. -/
theorem gaugeConjDGAlgEquiv_symm_apply (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u : (𝒜 0)ˣ) (x : A) :
    (gaugeConjDGAlgEquiv hA ha u).symm x = (((u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) * x * ((u : 𝒜 0) : A) := rfl

/-- At `u = 1`, `gaugeConjDGAlgEquiv hA ha 1` is the canonical identity equivalence along
`gaugeTransform d 1 a = a`. -/
@[simp]
theorem gaugeConjDGAlgEquiv_one (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a) :
    gaugeConjDGAlgEquiv hA ha 1 = DGAlgEquiv.ofDifferentialEq (by rw [hA.gaugeTransform_one]) := by
  ext x; change ((1 : 𝒜 0) : A) * x * ((1 : 𝒜 0) : A) = x; simp

/-- Multiplicative composition law for `gaugeConjDGAlgEquiv` along `u * v`. -/
@[simp]
theorem gaugeConjDGAlgEquiv_mul (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : IsMaurerCartan 𝒜 d a)
    (u v : (𝒜 0)ˣ) : gaugeConjDGAlgEquiv hA ha (u * v) =
      ((gaugeConjDGAlgEquiv hA ha v).trans
        (gaugeConjDGAlgEquiv hA ((hA.isMaurerCartan_gaugeTransform_iff v a).mpr ha) u)).trans
          (DGAlgEquiv.ofDifferentialEq (by rw [← hA.gaugeTransform_mul])) := by
  ext x; exact DFunLike.congr_fun (gradeZeroConjAlgEquiv_mul u v) x

/-- **Twisted Graded Cohomology Algebra Isomorphism**: for `a ∈ MC(A, d)` and `u : (𝒜 0)ˣ`, inner
conjugation induces `H(Ad_u) : H(A, d^a) ≃ₐ[R] H(A, d^(gaugeTransform d u a))`. -/
noncomputable def gaugeConjCohomologyAlgEquiv (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : IsMaurerCartan 𝒜 d a) (u : (𝒜 0)ˣ) :
    (ha.isDGAlgebra_connectionChange hA).Cohomology ≃ₐ[R]
      (((hA.isMaurerCartan_gaugeTransform_iff u a).mpr ha).isDGAlgebra_connectionChange
        hA).Cohomology := (gaugeConjDGAlgEquiv hA ha u).cohomologyAlgEquiv

/-- Definitional formula for `gaugeConjCohomologyAlgEquiv`. -/
theorem gaugeConjCohomologyAlgEquiv_def (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : IsMaurerCartan 𝒜 d a) (u : (𝒜 0)ˣ) :
    gaugeConjCohomologyAlgEquiv hA ha u = (gaugeConjDGAlgEquiv hA ha u).cohomologyAlgEquiv := rfl

/-- Pointwise evaluation of `gaugeConjCohomologyAlgEquiv hA ha u` equals the cohomology map of
`gaugeConjDGAlgEquiv hA ha u`. -/
@[simp, grind =]
theorem gaugeConjCohomologyAlgEquiv_apply (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : IsMaurerCartan 𝒜 d a) (u : (𝒜 0)ˣ)
    (x : (ha.isDGAlgebra_connectionChange hA).Cohomology) :
    gaugeConjCohomologyAlgEquiv hA ha u x =
      (gaugeConjDGAlgEquiv hA ha u).toDGAlgHom.cohomologyMap x := rfl

/-- `gaugeConjCohomologyAlgEquiv` maps each degree-`p` cohomology piece onto the degree-`p`
cohomology piece of the gauge-transformed twist. -/
theorem map_cohomologyGrading_gaugeConjCohomologyAlgEquiv (hA : IsDGAlgebra 𝒜 d) {a : A}
    (ha : IsMaurerCartan 𝒜 d a) (u : (𝒜 0)ˣ) (p : ℤ) :
    ((ha.isDGAlgebra_connectionChange hA).cohomologyGrading p).map
        (gaugeConjCohomologyAlgEquiv hA ha u).toLinearMap =
      (((hA.isMaurerCartan_gaugeTransform_iff u a).mpr ha).isDGAlgebra_connectionChange
        hA).cohomologyGrading p := (gaugeConjDGAlgEquiv hA ha u).map_cohomologyGrading_eq p
end GaugeTheory

/-! ### 4. Nontrivial separation and gauge witnesses -/

section SeparationWitnesses
private abbrev mcWitnessCarrier (R : Type uR) := TrivSqZeroExt R (R × (R × R × R) × R)

private def mcWitnessPiece (R : Type uR) [CommRing R] (p : ℤ) :
    Submodule R (mcWitnessCarrier R) :=
  if p = 0 then
    { carrier := {z | z.snd.2 = 0}, zero_mem' := rfl
      add_mem' := fun {_ _} ha hb ↦ by simp_all, smul_mem' := fun _ {_} ha ↦ by simp_all }
  else if p = 1 then
    { carrier := {z | z.fst = 0 ∧ z.snd.1 = 0 ∧ z.snd.2.2 = 0}, zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun {_ _} ha hb ↦ by simp_all, smul_mem' := fun _ {_} ha ↦ by simp_all }
  else if p = 2 then
    { carrier := {z | z.fst = 0 ∧ z.snd.1 = 0 ∧ z.snd.2.1 = 0}, zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun {_ _} ha hb ↦ by simp_all, smul_mem' := fun _ {_} ha ↦ by simp_all }
  else ⊥

private lemma mem_mcWitnessPiece_zero {R : Type uR} [CommRing R] {z : mcWitnessCarrier R} :
    z ∈ mcWitnessPiece R 0 ↔ z.snd.2 = 0 := Iff.rfl

private lemma mem_mcWitnessPiece_one {R : Type uR} [CommRing R] {z : mcWitnessCarrier R} :
    z ∈ mcWitnessPiece R 1 ↔ z.fst = 0 ∧ z.snd.1 = 0 ∧ z.snd.2.2 = 0 := Iff.rfl

private lemma mem_mcWitnessPiece_two {R : Type uR} [CommRing R] {z : mcWitnessCarrier R} :
    z ∈ mcWitnessPiece R 2 ↔ z.fst = 0 ∧ z.snd.1 = 0 ∧ z.snd.2.1 = 0 := Iff.rfl

private lemma mcWitnessPiece_eq_bot {R : Type uR} [CommRing R] {p : ℤ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2) : mcWitnessPiece R p = ⊥ := by
  simp [mcWitnessPiece, hp0, hp1, hp2]

private lemma fst_eq_zero_of_mem_mcWitnessPiece {R : Type uR} [CommRing R] {p : ℤ} (hp0 : p ≠ 0)
    {a : mcWitnessCarrier R} (ha : a ∈ mcWitnessPiece R p) : a.fst = 0 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · exact (mem_mcWitnessPiece_one.mp ha).1
  · rcases eq_or_ne p 2 with rfl | hp2
    · exact (mem_mcWitnessPiece_two.mp ha).1
    · rw [(Submodule.eq_bot_iff _).mp (mcWitnessPiece_eq_bot hp0 hp1 hp2) a ha]; rfl

private lemma mul_mem_mcWitnessPiece_of_zero_left {R : Type uR} [CommRing R] {j : ℤ}
    {a b : mcWitnessCarrier R} (ha : a ∈ mcWitnessPiece R 0) (hb : b ∈ mcWitnessPiece R j) :
    a * b ∈ mcWitnessPiece R j := by
  have ha0 := mem_mcWitnessPiece_zero.mp ha
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [mem_mcWitnessPiece_zero]
    ext <;> simp [TrivSqZeroExt.snd_mul, ha0, mem_mcWitnessPiece_zero.mp hb]
  · rcases eq_or_ne j 1 with rfl | hj1
    · obtain ⟨hbf, hbs1, hbs22⟩ := mem_mcWitnessPiece_one.mp hb
      rw [mem_mcWitnessPiece_one]
      simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hbf, hbs1, hbs22]
    · rcases eq_or_ne j 2 with rfl | hj2
      · obtain ⟨hbf, hbs1, hbs21⟩ := mem_mcWitnessPiece_two.mp hb
        rw [mem_mcWitnessPiece_two]
        exact ⟨by simp [hbf], by simp [hbf, hbs1],
          by ext <;> simp [TrivSqZeroExt.snd_mul, hbf, hbs21]⟩
      · rw [(Submodule.eq_bot_iff _).mp (mcWitnessPiece_eq_bot hj0 hj1 hj2) b hb, mul_zero]
        exact zero_mem _

@[instance_reducible]
private noncomputable def gradedAlgebraMcWitnessPiece (R : Type uR) [CommRing R] :
    GradedAlgebra (mcWitnessPiece R) := by
  let proj0 : mcWitnessCarrier R →ₗ[R] ↥(mcWitnessPiece R 0) :=
    ⟨⟨fun z ↦ ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd.1, (0, 0, 0), 0),
        mem_mcWitnessPiece_zero.mpr (by simp)⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let proj1 : mcWitnessCarrier R →ₗ[R] ↥(mcWitnessPiece R 1) :=
    ⟨⟨fun z ↦ ⟨TrivSqZeroExt.inr (0, z.snd.2.1, 0), ⟨rfl, rfl, rfl⟩⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let proj2 : mcWitnessCarrier R →ₗ[R] ↥(mcWitnessPiece R 2) :=
    ⟨⟨fun z ↦ ⟨TrivSqZeroExt.inr (0, (0, 0, 0), z.snd.2.2), ⟨rfl, rfl, rfl⟩⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let dec : mcWitnessCarrier R →ₗ[R] ⨁ p : ℤ, ↥(mcWitnessPiece R p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(mcWitnessPiece R p)) 0).comp proj0 +
      (DirectSum.lof R ℤ (fun p ↦ ↥(mcWitnessPiece R p)) 1).comp proj1 +
      (DirectSum.lof R ℤ (fun p ↦ ↥(mcWitnessPiece R p)) 2).comp proj2
  have hdec : DirectSum.Decomposition (mcWitnessPiece R) :=
    DirectSum.Decomposition.ofLinearMap (mcWitnessPiece R) dec
      (LinearMap.ext fun _ ↦ by ext <;> simp [dec, proj0, proj1, proj2])
      (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rcases eq_or_ne k 0 with rfl | hk0
        · have hx0 := mem_mcWitnessPiece_zero.mp x.property
          have hx21 : x.val.snd.2.1 = 0 := congrArg Prod.fst hx0
          have hx22 : x.val.snd.2.2 = 0 := congrArg Prod.snd hx0
          simp [dec, show proj0 x.val = x from Subtype.ext (by ext <;> simp [proj0, hx21, hx22]),
            show proj1 x.val = 0 from Subtype.ext (by ext <;> simp [proj1, hx21]),
            show proj2 x.val = 0 from Subtype.ext (by ext <;> simp [proj2, hx22])]
        · rcases eq_or_ne k 1 with rfl | hk1
          · obtain ⟨hxf, hxs1, hxs22⟩ := mem_mcWitnessPiece_one.mp x.property
            simp [dec, show proj0 x.val = 0 from Subtype.ext (by ext <;> simp [proj0, hxf, hxs1]),
              show proj1 x.val = x from Subtype.ext (by ext <;> simp [proj1, hxf, hxs1, hxs22]),
              show proj2 x.val = 0 from Subtype.ext (by ext <;> simp [proj2, hxs22])]
          · rcases eq_or_ne k 2 with rfl | hk2
            · obtain ⟨hxf, hxs1, hxs21⟩ := mem_mcWitnessPiece_two.mp x.property
              simp [dec, show proj0 x.val = 0 from Subtype.ext (by ext <;> simp [proj0, hxf, hxs1]),
                show proj1 x.val = 0 from Subtype.ext (by ext <;> simp [proj1, hxs21]),
                show proj2 x.val = x from Subtype.ext (by ext <;> simp [proj2, hxf, hxs1, hxs21])]
            · have hx_bot : x = 0 := Subtype.ext
                ((Submodule.eq_bot_iff _).mp (mcWitnessPiece_eq_bot hk0 hk1 hk2) x.val x.property)
              subst hx_bot; simp)
  exact
    { one_mem := mem_mcWitnessPiece_zero.mpr rfl
      mul_mem := fun i j a b ha hb ↦ by
        rcases eq_or_ne i 0 with rfl | hi0
        · simpa using mul_mem_mcWitnessPiece_of_zero_left ha hb
        · rcases eq_or_ne j 0 with rfl | hj0
          · rw [add_zero, mul_comm]; exact mul_mem_mcWitnessPiece_of_zero_left hb ha
          · rw [show a * b = 0 by ext <;> simp [fst_eq_zero_of_mem_mcWitnessPiece hi0 ha,
              fst_eq_zero_of_mem_mcWitnessPiece hj0 hb]]
            exact zero_mem _
      __ := hdec }

private def mcWitnessDiff (R : Type uR) [CommRing R] :
    mcWitnessCarrier R →ₗ[R] mcWitnessCarrier R where
  toFun z := TrivSqZeroExt.inr (0, (z.snd.1, 0, 0), z.snd.2.1.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem isDGAlgebra_mcWitness (R : Type uR) [CommRing R] :
    let _ := gradedAlgebraMcWitnessPiece R
    IsDGAlgebra (mcWitnessPiece R) (mcWitnessDiff R) := by
  let _ := gradedAlgebraMcWitnessPiece R
  refine { map_mem := fun {p a} ha ↦ ?_, sq_zero := fun _ ↦ by ext <;> simp [mcWitnessDiff],
           leibniz := fun {p a} ha b ↦ ?_ }
  · rcases eq_or_ne p 0 with rfl | hp0
    · exact mem_mcWitnessPiece_one.mpr ⟨rfl, rfl,
        congrArg (fun q : (R × R × R) × R ↦ q.1.2.1) (mem_mcWitnessPiece_zero.mp ha)⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · exact mem_mcWitnessPiece_two.mpr ⟨rfl, rfl,
          by simp [mcWitnessDiff, (mem_mcWitnessPiece_one.mp ha).2.1]⟩
      · rcases eq_or_ne p 2 with rfl | hp2
        · obtain ⟨_, has1, has21⟩ := mem_mcWitnessPiece_two.mp ha
          have has2121 : a.snd.2.1.2.1 = 0 := congrArg (fun q : R × R × R ↦ q.2.1) has21
          rw [show mcWitnessDiff R a = 0 by ext <;> simp [mcWitnessDiff, has1, has2121]]
          exact zero_mem _
        · rw [(Submodule.eq_bot_iff _).mp (mcWitnessPiece_eq_bot hp0 hp1 hp2) a ha, map_zero]
          exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · have ha2121 : a.snd.2.1.2.1 = 0 :=
        congrArg (fun q : (R × R × R) × R ↦ q.1.2.1) (mem_mcWitnessPiece_zero.mp ha)
      ext <;> simp [mcWitnessDiff, ha2121, mul_comm, add_comm]
    · have haf := fst_eq_zero_of_mem_mcWitnessPiece hp0 ha
      rw [show a * mcWitnessDiff R b = 0 by ext <;> simp [mcWitnessDiff, haf], smul_zero, add_zero]
      rcases eq_or_ne p 1 with rfl | hp1
      · ext <;> simp [mcWitnessDiff, haf, (mem_mcWitnessPiece_one.mp ha).2.1, mul_comm]
      · rcases eq_or_ne p 2 with rfl | hp2
        · obtain ⟨_, has1, has21⟩ := mem_mcWitnessPiece_two.mp ha
          have has2121 : a.snd.2.1.2.1 = 0 := congrArg (fun q : R × R × R ↦ q.2.1) has21
          ext <;> simp [mcWitnessDiff, haf, has1, has2121]
        · rw [(Submodule.eq_bot_iff _).mp (mcWitnessPiece_eq_bot hp0 hp1 hp2) a ha]; simp

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` possessing a nonzero Maurer--Cartan element `a ≠ 0`. -/
theorem exists_nontrivial_isMaurerCartan_ne_zero (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A) (a : A),
      IsDGAlgebra 𝒜 d ∧ IsMaurerCartan 𝒜 d a ∧ a ≠ 0 := by
  let _ : GradedAlgebra (mcWitnessPiece R) := gradedAlgebraMcWitnessPiece R
  let a : mcWitnessCarrier R := TrivSqZeroExt.inr (0, (1, 0, 0), 0)
  exact ⟨mcWitnessCarrier R, inferInstance, inferInstance, inferInstance, mcWitnessPiece R,
    gradedAlgebraMcWitnessPiece R, mcWitnessDiff R, a, isDGAlgebra_mcWitness R,
    ⟨⟨rfl, rfl, rfl⟩, by rw [mcCurvature_eq_add_mul_self]; ext <;> simp [a, mcWitnessDiff]⟩,
    fun h ↦ one_ne_zero (α := R) (congrArg (fun z : mcWitnessCarrier R ↦ z.snd.2.1.1) h)⟩

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a homogeneous degree-`1` element `a ∈ 𝒜 1` failing `IsMaurerCartan`. -/
theorem exists_mem_one_not_isMaurerCartan (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A) (a : A),
      IsDGAlgebra 𝒜 d ∧ a ∈ 𝒜 1 ∧ ¬ IsMaurerCartan 𝒜 d a := by
  let _ : GradedAlgebra (mcWitnessPiece R) := gradedAlgebraMcWitnessPiece R
  let a : mcWitnessCarrier R := TrivSqZeroExt.inr (0, (0, 1, 0), 0)
  have hnot : ¬ IsMaurerCartan (mcWitnessPiece R) (mcWitnessDiff R) a := fun h ↦ by
    have hcurv := congrArg (fun z : mcWitnessCarrier R ↦ z.snd.2.2) h.mcCurvature_eq_zero
    simp [a, mcCurvature_eq_add_mul_self, mcWitnessDiff] at hcurv
  exact ⟨mcWitnessCarrier R, inferInstance, inferInstance, inferInstance, mcWitnessPiece R,
    gradedAlgebraMcWitnessPiece R, mcWitnessDiff R, a, isDGAlgebra_mcWitness R,
    ⟨rfl, rfl, rfl⟩, hnot⟩

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and two distinct Maurer--Cartan elements `a ≠ b` that are gauge
equivalent. -/
theorem exists_ne_isMaurerCartan_isGaugeEquivalent (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A) (a b : A),
      IsDGAlgebra 𝒜 d ∧ a ∈ maurerCartanSet 𝒜 d ∧ b ∈ maurerCartanSet 𝒜 d ∧ a ≠ b ∧
        IsGaugeEquivalent 𝒜 d a b := by
  let _ : GradedAlgebra (mcWitnessPiece R) := gradedAlgebraMcWitnessPiece R
  have hDG : IsDGAlgebra (mcWitnessPiece R) (mcWitnessDiff R) := isDGAlgebra_mcWitness R
  let u : (mcWitnessPiece R 0)ˣ :=
    { val := ⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1, (0, 0, 0), 0),
        mem_mcWitnessPiece_zero.mpr (by simp)⟩
      inv := ⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-1, (0, 0, 0), 0),
        mem_mcWitnessPiece_zero.mpr (by simp)⟩
      val_inv := Subtype.ext (by ext <;> simp)
      inv_val := Subtype.ext (by ext <;> simp) }
  let b : mcWitnessCarrier R := gaugeTransform (mcWitnessDiff R) u 0
  have hne : (0 : mcWitnessCarrier R) ≠ b := fun h ↦ by
    have hcoord := congrArg (fun z : mcWitnessCarrier R ↦ z.snd.2.1.1) h
    simp [b, gaugeTransform_def, u, mcWitnessDiff] at hcoord
  exact ⟨mcWitnessCarrier R, inferInstance, inferInstance, inferInstance, mcWitnessPiece R,
    gradedAlgebraMcWitnessPiece R, mcWitnessDiff R, 0, b, hDG, isMaurerCartan_zero _ _,
    (hDG.isMaurerCartan_gaugeTransform_iff u 0).mpr (isMaurerCartan_zero _ _), hne, ⟨u, rfl⟩⟩

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and two Maurer--Cartan elements `a, b ∈ maurerCartanSet 𝒜 d` that are not
gauge equivalent (`¬ IsGaugeEquivalent 𝒜 d a b`). -/
theorem exists_isMaurerCartan_not_isGaugeEquivalent (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A) (a b : A),
      IsDGAlgebra 𝒜 d ∧ a ∈ maurerCartanSet 𝒜 d ∧ b ∈ maurerCartanSet 𝒜 d ∧
        ¬ IsGaugeEquivalent 𝒜 d a b := by
  let _ : GradedAlgebra (mcWitnessPiece R) := gradedAlgebraMcWitnessPiece R
  let b : mcWitnessCarrier R := TrivSqZeroExt.inr (0, (0, 0, 1), 0)
  have hnot : ¬ IsGaugeEquivalent (mcWitnessPiece R) (mcWitnessDiff R) 0 b := by
    rintro ⟨u, hu⟩
    have hcoord := congrArg (fun z : mcWitnessCarrier R ↦ z.snd.2.1.2.2) hu
    simp [b, gaugeTransform_def, mcWitnessDiff] at hcoord
  exact ⟨mcWitnessCarrier R, inferInstance, inferInstance, inferInstance, mcWitnessPiece R,
    gradedAlgebraMcWitnessPiece R, mcWitnessDiff R, 0, b, isDGAlgebra_mcWitness R,
    isMaurerCartan_zero _ _,
    ⟨⟨rfl, rfl, rfl⟩, by rw [mcCurvature_eq_add_mul_self]; ext <;> simp [b, mcWitnessDiff]⟩, hnot⟩
end SeparationWitnesses
end TauCeti

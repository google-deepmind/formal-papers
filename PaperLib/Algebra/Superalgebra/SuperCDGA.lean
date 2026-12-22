module

public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Supercommutative Differential Graded Algebras, Semi-Free Models, and Augmentations

`ZMod 2`-graded supercommutative differential graded algebras (super-CDGAs), cohomology and
augmentations, canonical semi-free models `SemiFreeAlgebra R ι₀ ι₁`, coordinate shifts and
linearized differentials, the finite-dimensional Nullstellensatz augmentation theorem,
functoriality along generator maps, and a `ℤ`-graded counterexample.

## Main declarations

- `IsSuperDGAlgebra`, `superCycles`, `superBoundaries`, `SuperCohomology`,
  `subsingleton_superCohomology_iff_one_mem_range`, `IsSuperAugmentation`,
  `nontrivial_superCohomology_of_isSuperAugmentation`, `IsSuperDGAlgebra.map_pow_of_mem_zero`,
  `IsSuperDGAlgebra.one_mem_range_of_map_eq_one_add_nilpotent`
- `SemiFreeAlgebra`, `semiFreeGrading`, `evenGen`, `oddGen`, `semiFreeBodyProj`,
  `semiFreeEvenIncl`, `ker_semiFreeBodyProj_eq_bodyIdeal`, `semiFreeEval`, `augmentationIdeal`,
  `augmentationLocus`, `mem_augmentationLocus_iff_isSuperAugmentation`
- `semiFreeShift`, `shiftedDiff`, `linearizedDiff`, `linearizedDiff_comp_self`,
  `tfae_semiFree_augmentation_finite`, `semiFreeMap`
- `intGradedCounterexampleAlgebra`, `intGradedCounterexampleDiff`,
  `not_exists_intGraded_augmentation_counterexample`

## References

* Russell Avdek, Youlin Li, Zhengyi Zhou, *Algebraic overtwistedness of contact $(+1)$-surgeries
  via augmented Floer theories*, arXiv:2610.19333 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace Superalgebra

/-! ### Super-CDGAs, cohomology, augmentations, and nilpotent inversion -/

section SuperCDGA

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
/-- A `ZMod 2`-graded differential graded algebra structure on `(A, 𝒜)`: an odd (`ZMod 2`-degree
`1`) superderivation `d : A →ₗ[R] A` with `d ∘ d = 0`. -/
def IsSuperDGAlgebra (d : A →ₗ[R] A) : Prop := IsSuperderivation 𝒜 1 d ∧ d.comp d = 0

theorem isSuperDGAlgebra_def (d : A →ₗ[R] A) :
    IsSuperDGAlgebra 𝒜 d = (IsSuperderivation 𝒜 1 d ∧ d.comp d = 0) := rfl

@[simp, grind =] theorem isSuperDGAlgebra_iff {d : A →ₗ[R] A} :
    IsSuperDGAlgebra 𝒜 d ↔ IsSuperderivation 𝒜 1 d ∧ ∀ x : A, d (d x) = 0 :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, LinearMap.congr_fun h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, LinearMap.ext h₂⟩⟩

variable {𝒜}
theorem IsSuperDGAlgebra.isSuperderivation {d : A →ₗ[R] A} (hd : IsSuperDGAlgebra 𝒜 d) :
    IsSuperderivation 𝒜 1 d := hd.1

theorem IsSuperDGAlgebra.sq_zero {d : A →ₗ[R] A} (hd : IsSuperDGAlgebra 𝒜 d) (x : A) :
    d (d x) = 0 := LinearMap.congr_fun hd.2 x

theorem isSuperDGAlgebra_zero (𝒜 : ZMod 2 → Submodule R A) :
    IsSuperDGAlgebra 𝒜 (0 : A →ₗ[R] A) := ⟨isSuperderivation_zero 𝒜 1, LinearMap.ext fun _ ↦ rfl⟩

/-- The `R`-submodule of cycles `ker d` of a super-DG differential `d`. -/
def superCycles (_𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) : Submodule R A := LinearMap.ker d

theorem superCycles_def (𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) :
    superCycles 𝒜 d = LinearMap.ker d := rfl

@[simp, grind =] theorem mem_superCycles_iff {d : A →ₗ[R] A} {x : A} :
    x ∈ superCycles 𝒜 d ↔ d x = 0 := Iff.rfl

/-- The `R`-submodule of boundaries `range d` of a super-DG differential `d`. -/
def superBoundaries (_𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) : Submodule R A :=
  LinearMap.range d

theorem superBoundaries_def (𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) :
    superBoundaries 𝒜 d = LinearMap.range d := rfl

@[simp, grind =] theorem mem_superBoundaries_iff {d : A →ₗ[R] A} {x : A} :
    x ∈ superBoundaries 𝒜 d ↔ ∃ y : A, d y = x := Iff.rfl

/-- The cohomology `R`-module `ker d ⧸ (range d).comap (ker d).subtype` of `(A, 𝒜, d)`. -/
abbrev SuperCohomology (𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) : Type _ :=
  ↥(superCycles 𝒜 d) ⧸ (superBoundaries 𝒜 d).comap (superCycles 𝒜 d).subtype

theorem IsSuperDGAlgebra.map_proj [DirectSum.Decomposition 𝒜] {d : A →ₗ[R] A}
    (hd : IsSuperDGAlgebra 𝒜 d) (i : ZMod 2) (x : A) : d (proj 𝒜 i x) = proj 𝒜 (i + 1) (d x) := by
  simpa only [proj_apply] using hd.isSuperderivation.isHomogeneous.map_decompose i x

/-- **Unit-exactness criterion**: `SuperCohomology 𝒜 d` is subsingleton iff `1 ∈ range d`. -/
theorem subsingleton_superCohomology_iff_one_mem_range [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hd : IsSuperDGAlgebra 𝒜 d) :
    Subsingleton (SuperCohomology 𝒜 d) ↔ (1 : A) ∈ LinearMap.range d := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  refine ⟨fun h ↦ h ⟨1, hd.isSuperderivation.map_one⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hdx1 : d (proj 𝒜 1 x) = 1 := by
    rw [hd.map_proj 1 x, show (1 : ZMod 2) + 1 = 0 by decide, hx,
      proj_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]
  exact show y ∈ LinearMap.range d from ⟨proj 𝒜 1 x * y, by
    rw [hd.isSuperderivation.leibniz (proj_mem 𝒜 1 x) y, hdx1, one_mul,
      mem_superCycles_iff.mp hy, mul_zero, smul_zero, add_zero]⟩

/-- An `R`-algebra homomorphism `ε : A →ₐ[R] R` is a **super-augmentation** of `(A, 𝒜, d)` if it
annihilates `𝒜 1` and `range d`. -/
def IsSuperAugmentation (𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) (ε : A →ₐ[R] R) : Prop :=
  (∀ x ∈ 𝒜 1, ε x = 0) ∧ (∀ x : A, ε (d x) = 0)

theorem isSuperAugmentation_def (𝒜 : ZMod 2 → Submodule R A) (d : A →ₗ[R] A) (ε : A →ₐ[R] R) :
    IsSuperAugmentation 𝒜 d ε = ((∀ x ∈ 𝒜 1, ε x = 0) ∧ (∀ x : A, ε (d x) = 0)) := rfl

@[simp, grind =] theorem isSuperAugmentation_iff {d : A →ₗ[R] A} {ε : A →ₐ[R] R} :
    IsSuperAugmentation 𝒜 d ε ↔ (∀ x ∈ 𝒜 1, ε x = 0) ∧ (∀ x : A, ε (d x) = 0) := Iff.rfl

/-- Over a nontrivial ring `R`, a super-augmentation prevents `1` from being a boundary. -/
theorem one_notMem_range_of_isSuperAugmentation [Nontrivial R] {d : A →ₗ[R] A} {ε : A →ₐ[R] R}
    (hε : IsSuperAugmentation 𝒜 d ε) : (1 : A) ∉ LinearMap.range d := by
  rintro ⟨x, hx⟩; have h0 := hε.2 x; rw [hx, map_one] at h0; exact one_ne_zero h0

/-- Over a nontrivial ring `R`, existence of a super-augmentation implies nontrivial cohomology. -/
theorem nontrivial_superCohomology_of_isSuperAugmentation [Nontrivial R] [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (hd : IsSuperDGAlgebra 𝒜 d)
    (haug : ∃ ε : A →ₐ[R] R, IsSuperAugmentation 𝒜 d ε) : Nontrivial (SuperCohomology 𝒜 d) := by
  obtain ⟨_, hε⟩ := haug
  rw [← not_subsingleton_iff_nontrivial, subsingleton_superCohomology_iff_one_mem_range hd]
  exact one_notMem_range_of_isSuperAugmentation hε

/-- **Even power rule**: in a supercommutative super-DG algebra, `z ∈ 𝒜 0` satisfies
`d (z ^ (k + 1)) = (k + 1) • (z ^ k * d z)`. -/
theorem IsSuperDGAlgebra.map_pow_of_mem_zero [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    {d : A →ₗ[R] A} (hd : IsSuperDGAlgebra 𝒜 d) {z : A} (hz : z ∈ 𝒜 0) (k : ℕ) :
    d (z ^ (k + 1)) = (k + 1) • (z ^ k * d z) := by
  have hcomm := commute_of_mem_zero hz (d z)
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : (k + 1 + 1) • (z ^ (k + 1) * d z) =
        z ^ (k + 1) * d z + (k + 1) • (z ^ (k + 1) * d z) := by rw [add_nsmul, one_nsmul, add_comm]
    rw [pow_succ' z (k + 1), hd.isSuperderivation.leibniz hz (z ^ (k + 1)), koszulSign_zero_right,
      one_smul, (hcomm.pow_left (k + 1)).symm.eq, ih, mul_smul_comm, ← mul_assoc, ← pow_succ' z k,
      hadd]

/-- **Nilpotent-inversion lemma**: in a supercommutative super-DG algebra, if `d x = 1 + z` for
an even nilpotent `z ∈ 𝒜 0`, then `1 ∈ LinearMap.range d`. -/
theorem IsSuperDGAlgebra.one_mem_range_of_map_eq_one_add_nilpotent [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] {d : A →ₗ[R] A} (hd : IsSuperDGAlgebra 𝒜 d) {x z : A}
    (hz0 : z ∈ 𝒜 0) (hznil : IsNilpotent z) (hx : d x = 1 + z) : (1 : A) ∈ LinearMap.range d := by
  obtain ⟨m, hm⟩ := hznil
  have hdz : d z = 0 := by
    have h0 := hd.sq_zero x; rwa [hx, map_add, hd.isSuperderivation.map_one, zero_add] at h0
  have hzpow_mem : ∀ j : ℕ, z ^ j ∈ 𝒜 0 := fun j ↦ Nat.rec (by simpa using SetLike.one_mem_graded 𝒜)
    (fun _ ih ↦ by rw [pow_succ, ← add_zero (0 : ZMod 2)]; exact SetLike.mul_mem_graded ih hz0) j
  have hdzpow : ∀ j : ℕ, d (z ^ j) = 0 := fun j ↦ Nat.casesOn j
    (by simpa using hd.isSuperderivation.map_one)
    (fun j ↦ by rw [hd.map_pow_of_mem_zero hz0 j, hdz, mul_zero, smul_zero])
  have hpow : ∀ j : ℕ, (-z) ^ j = (-1 : R) ^ j • z ^ j := fun j ↦ Nat.rec (by simp)
    (fun _ ih ↦ by
      rw [pow_succ, pow_succ, pow_succ, ih, mul_neg, smul_mul_assoc, ← neg_smul, mul_neg_one]) j
  refine ⟨∑ j ∈ Finset.range m, ((-1 : R) ^ j • z ^ j) * x, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun j _ ↦ show d (((-1 : R) ^ j • z ^ j) * x) =
      (-z) ^ j - (-z) ^ (j + 1) by
    rw [smul_mul_assoc, map_smul, hd.isSuperderivation.leibniz (hzpow_mem j) x, hdzpow j,
      zero_mul, zero_add, koszulSign_zero_right, one_smul, hx, ← smul_mul_assoc, ← hpow j,
      mul_add, mul_one, pow_succ, mul_neg, sub_neg_eq_add],
    Finset.sum_range_sub', pow_zero, neg_pow, hm, mul_zero, sub_zero]

end SuperCDGA

/-! ### Canonical semi-free supercommutative algebras -/

section SemiFreeDef

/-- Canonical semi-free supercommutative `R`-algebra on even indeterminates `ι₀` and odd
indeterminates `ι₁`: `MvPolynomial ι₀ R ⊗[R] ExteriorAlgebra R (ι₁ →₀ R)`. -/
abbrev SemiFreeAlgebra (R : Type*) [CommRing R] (ι₀ ι₁ : Type*) : Type _ :=
  MvPolynomial ι₀ R ⊗[R] ExteriorAlgebra R (ι₁ →₀ R)

variable (R : Type*) [CommRing R] (ι₀ ι₁ : Type*)

/-- Canonical `ZMod 2`-grading on `SemiFreeAlgebra R ι₀ ι₁` by base-changing `evenOdd`. -/
noncomputable def semiFreeGrading (i : ZMod 2) : Submodule R (SemiFreeAlgebra R ι₀ ι₁) :=
  ((CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i).baseChange
    (MvPolynomial ι₀ R)).restrictScalars R

theorem semiFreeGrading_def (i : ZMod 2) :
    semiFreeGrading R ι₀ ι₁ i =
      ((CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i).baseChange
        (MvPolynomial ι₀ R)).restrictScalars R := rfl

theorem tmul_mem_semiFreeGrading {i : ZMod 2} (p : MvPolynomial ι₀ R)
    {w : ExteriorAlgebra R (ι₁ →₀ R)}
    (hw : w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i) :
    (p ⊗ₜ[R] w : SemiFreeAlgebra R ι₀ ι₁) ∈ semiFreeGrading R ι₀ ι₁ i :=
  Submodule.tmul_mem_baseChange_of_mem p hw

/-- `GradedAlgebra` instance for `semiFreeGrading R ι₀ ι₁`. -/
noncomputable instance instGradedAlgebraSemiFreeGrading :
    GradedAlgebra (semiFreeGrading R ι₀ ι₁) :=
  inferInstanceAs (GradedAlgebra
    (fun i ↦ ((CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i).baseChange
      (MvPolynomial ι₀ R)).restrictScalars R))

private theorem semiFreeGrading_induction {i : ZMod 2} (P : SemiFreeAlgebra R ι₀ ι₁ → Prop)
    (htmul : ∀ (p : MvPolynomial ι₀ R) (w : ExteriorAlgebra R (ι₁ →₀ R)),
      w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i → P (p ⊗ₜ[R] w))
    (hadd : ∀ x y, P x → P y → P (x + y))
    {a : SemiFreeAlgebra R ι₀ ι₁} (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) : P a := by
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ ha; clear ha
  induction t using TensorProduct.inductionOn with
  | tmul p w => rw [Submodule.coe_toBaseChange_tmul]; exact htmul p w.val w.property
  | add _ _ hx hy => rw [map_add, Submodule.coe_add]; exact hadd _ _ hx hy

/-- Supercommutativity of `semiFreeGrading R ι₀ ι₁`. -/
instance instIsSuperCommutativeSemiFreeGrading : IsSuperCommutative (semiFreeGrading R ι₀ ι₁) where
  mul_comm_koszul i j _ b ha hb :=
    semiFreeGrading_induction R ι₀ ι₁ (fun x ↦ x * b = koszulSign i j • (b * x))
      (fun p₁ w₁ hw₁ ↦ semiFreeGrading_induction R ι₀ ι₁
        (fun y ↦ (p₁ ⊗ₜ[R] w₁) * y = koszulSign i j • (y * (p₁ ⊗ₜ[R] w₁)))
        (fun p₂ w₂ hw₂ ↦ by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_comm p₁ p₂, IsSuperCommutative.mul_comm_koszul hw₁ hw₂]
          rcases Int.units_eq_one_or (koszulSign i j) with h | h <;>
            simp [h, TensorProduct.tmul_neg])
        (fun _ _ hy₁ hy₂ ↦ by rw [mul_add, add_mul, smul_add, hy₁, hy₂]) hb)
      (fun _ _ hx₁ hx₂ ↦ by rw [add_mul, mul_add, smul_add, hx₁, hx₂]) ha

variable {R ι₀ ι₁}

/-- Even generator `X i ⊗ₜ 1` of `SemiFreeAlgebra R ι₀ ι₁`. -/
noncomputable def evenGen (i : ι₀) : SemiFreeAlgebra R ι₀ ι₁ :=
  MvPolynomial.X i ⊗ₜ[R] (1 : ExteriorAlgebra R (ι₁ →₀ R))

theorem evenGen_def (i : ι₀) :
    evenGen (R := R) (ι₁ := ι₁) i = MvPolynomial.X i ⊗ₜ[R] (1 : ExteriorAlgebra R (ι₁ →₀ R)) := rfl

theorem evenGen_mem_zero (i : ι₀) : evenGen (R := R) (ι₁ := ι₁) i ∈ semiFreeGrading R ι₀ ι₁ 0 :=
  tmul_mem_semiFreeGrading R ι₀ ι₁ (MvPolynomial.X i) (SetLike.one_mem_graded _)

/-- Odd generator `1 ⊗ₜ ι (single j 1)` of `SemiFreeAlgebra R ι₀ ι₁`. -/
noncomputable def oddGen (j : ι₁) : SemiFreeAlgebra R ι₀ ι₁ :=
  (1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single j (1 : R))

theorem oddGen_def (j : ι₁) :
    oddGen (R := R) (ι₀ := ι₀) j =
      (1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) := rfl

theorem oddGen_mem_one (j : ι₁) : oddGen (R := R) (ι₀ := ι₀) j ∈ semiFreeGrading R ι₀ ι₁ 1 :=
  tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ _)

@[simp, grind =] theorem oddGen_sq (j : ι₁) : oddGen (R := R) (ι₀ := ι₀) j ^ 2 = 0 := by
  rw [sq, oddGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.tmul_zero]

/-- Extensionality for `R`-algebra homomorphisms out of `SemiFreeAlgebra R ι₀ ι₁` on generators. -/
theorem semiFree_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] B}
    (h0 : ∀ i : ι₀, f (evenGen i) = g (evenGen i))
    (h1 : ∀ j : ι₁, f (oddGen j) = g (oddGen j)) : f = g := by
  apply Algebra.TensorProduct.ext
  · exact MvPolynomial.algHom_ext fun i ↦ by simpa [evenGen_def] using h0 i
  · refine ExteriorAlgebra.hom_ext <| Finsupp.lhom_ext fun j r ↦ ?_
    rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul]
    exact congrArg (r • ·) (h1 j)

variable (R ι₀ ι₁)

/-- Canonical inclusion `MvPolynomial ι₀ R →ₐ[R] SemiFreeAlgebra R ι₀ ι₁` (`p ↦ p ⊗ₜ 1`). -/
noncomputable def semiFreeEvenIncl : MvPolynomial ι₀ R →ₐ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  Algebra.TensorProduct.includeLeft

theorem semiFreeEvenIncl_def : semiFreeEvenIncl R ι₀ ι₁ = Algebra.TensorProduct.includeLeft := rfl

@[simp, grind =] theorem semiFreeEvenIncl_apply (p : MvPolynomial ι₀ R) :
    semiFreeEvenIncl R ι₀ ι₁ p = p ⊗ₜ[R] (1 : ExteriorAlgebra R (ι₁ →₀ R)) := rfl

@[grind =] theorem semiFreeEvenIncl_X (i : ι₀) :
    semiFreeEvenIncl R ι₀ ι₁ (MvPolynomial.X i) = evenGen i := rfl

theorem semiFreeEvenIncl_mem_zero (p : MvPolynomial ι₀ R) :
    semiFreeEvenIncl R ι₀ ι₁ p ∈ semiFreeGrading R ι₀ ι₁ 0 :=
  tmul_mem_semiFreeGrading R ι₀ ι₁ p (SetLike.one_mem_graded _)

/-- Canonical body projection `SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] MvPolynomial ι₀ R` sending
`p ⊗ₜ w ↦ (exteriorAugmentation R _ w) • p`. -/
noncomputable def semiFreeBodyProj : SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] MvPolynomial ι₀ R :=
  Algebra.TensorProduct.lift (AlgHom.id R (MvPolynomial ι₀ R))
    ((Algebra.ofId R (MvPolynomial ι₀ R)).comp (exteriorAugmentation R (ι₁ →₀ R)))
    fun _ _ ↦ Commute.all _ _

theorem semiFreeBodyProj_def :
    semiFreeBodyProj R ι₀ ι₁ = Algebra.TensorProduct.lift (AlgHom.id R (MvPolynomial ι₀ R))
      ((Algebra.ofId R (MvPolynomial ι₀ R)).comp (exteriorAugmentation R (ι₁ →₀ R)))
      fun _ _ ↦ Commute.all _ _ := rfl

@[simp, grind =] theorem semiFreeBodyProj_tmul (p : MvPolynomial ι₀ R)
    (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    semiFreeBodyProj R ι₀ ι₁ (p ⊗ₜ[R] w) = (exteriorAugmentation R (ι₁ →₀ R) w) • p := by
  rw [semiFreeBodyProj_def, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, mul_comm, Algebra.smul_def]

@[simp, grind =] theorem semiFreeBodyProj_evenGen (i : ι₀) :
    semiFreeBodyProj R ι₀ ι₁ (evenGen i) = MvPolynomial.X i := by
  rw [evenGen_def, semiFreeBodyProj_tmul, map_one, one_smul]

@[simp, grind =] theorem semiFreeBodyProj_oddGen (j : ι₁) :
    semiFreeBodyProj R ι₀ ι₁ (oddGen j) = 0 := by
  rw [oddGen_def, semiFreeBodyProj_tmul, exteriorAugmentation_ι, zero_smul]

@[simp, grind =] theorem semiFreeBodyProj_comp_semiFreeEvenIncl :
    (semiFreeBodyProj R ι₀ ι₁).comp (semiFreeEvenIncl R ι₀ ι₁) =
      AlgHom.id R (MvPolynomial ι₀ R) := by ext i; simp

@[grind =] theorem semiFreeBodyProj_semiFreeEvenIncl (p : MvPolynomial ι₀ R) :
    semiFreeBodyProj R ι₀ ι₁ (semiFreeEvenIncl R ι₀ ι₁ p) = p :=
  AlgHom.congr_fun (semiFreeBodyProj_comp_semiFreeEvenIncl R ι₀ ι₁) p

theorem semiFreeBodyProj_eq_zero_of_mem_one {x : SemiFreeAlgebra R ι₀ ι₁}
    (hx : x ∈ semiFreeGrading R ι₀ ι₁ 1) : semiFreeBodyProj R ι₀ ι₁ x = 0 :=
  semiFreeGrading_induction R ι₀ ι₁ (fun y ↦ semiFreeBodyProj R ι₀ ι₁ y = 0)
    (fun _ w hw ↦ by
      have hker : exteriorAugmentation R (ι₁ →₀ R) w = 0 :=
        show w ∈ RingHom.ker (exteriorAugmentation R (ι₁ →₀ R)).toRingHom by
          rw [← bodyIdeal_exteriorAlgebra_eq_ker]; exact mem_bodyIdeal_of_mem_one hw
      rw [semiFreeBodyProj_tmul, hker, zero_smul])
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add, hy₁, hy₂, add_zero]) hx

/-- `ker semiFreeBodyProj = bodyIdeal (semiFreeGrading R ι₀ ι₁)`. -/
theorem ker_semiFreeBodyProj_eq_bodyIdeal :
    RingHom.ker (semiFreeBodyProj R ι₀ ι₁).toRingHom = bodyIdeal (semiFreeGrading R ι₀ ι₁) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (bodyIdeal_le_iff.mpr fun _ ↦ semiFreeBodyProj_eq_zero_of_mem_one R ι₀ ι₁)
  have hsub : ∀ y : SemiFreeAlgebra R ι₀ ι₁,
      y - semiFreeEvenIncl R ι₀ ι₁ (semiFreeBodyProj R ι₀ ι₁ y) ∈
        bodyIdeal (semiFreeGrading R ι₀ ι₁) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ => simpa only [map_add, add_sub_add_comm] using add_mem hy₁ hy₂
    | tmul p w =>
      rw [semiFreeBodyProj_tmul, semiFreeEvenIncl_apply]
      have hw : w - algebraMap R _ (exteriorAugmentation R (ι₁ →₀ R) w) ∈
          bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R))) := by
        rw [bodyIdeal_exteriorAlgebra_eq_ker, RingHom.mem_ker]
        exact show exteriorAugmentation R (ι₁ →₀ R) _ = 0 by
          rw [map_sub, AlgHom.commutes]; exact sub_self _
      rw [show p ⊗ₜ[R] w - ((exteriorAugmentation R (ι₁ →₀ R) w) • p) ⊗ₜ[R] (1 : _) =
          p ⊗ₜ[R] (w - algebraMap R _ (exteriorAugmentation R (ι₁ →₀ R) w)) by
        rw [TensorProduct.tmul_sub, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']]
      rw [bodyIdeal_def] at hw ⊢
      refine Submodule.span_induction
        (fun _ hu ↦ mem_bodyIdeal_of_mem_one (tmul_mem_semiFreeGrading R ι₀ ι₁ p hu)) (by simp)
        (fun _ _ _ _ hu₁ hu₂ ↦ by rw [TensorProduct.tmul_add]; exact add_mem hu₁ hu₂)
        (fun c u _ hu ↦ by
          rw [show p ⊗ₜ[R] (c • u) = ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] c) * (p ⊗ₜ[R] u) by
            rw [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
          exact (bodyIdeal _).mul_mem_left _ hu) hw
  change semiFreeBodyProj R ι₀ ι₁ x = 0 at hx; simpa only [hx, map_zero, sub_zero] using hsub x

/-- When `2` is invertible in `R`, every element in `ker semiFreeBodyProj` is nilpotent. -/
theorem isNilpotent_of_semiFreeBodyProj_eq_zero [Invertible (2 : R)]
    {z : SemiFreeAlgebra R ι₀ ι₁} (hz : semiFreeBodyProj R ι₀ ι₁ z = 0) : IsNilpotent z :=
  isNilpotent_of_mem_bodyIdeal (by rw [← ker_semiFreeBodyProj_eq_bodyIdeal]; exact hz)
end SemiFreeDef

/-! ### Augmentations, augmentation locus, coordinate shift, and linearized differential -/

section SemiFreeAugmentations
variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}

/-- Canonical evaluation `SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] R` (`evenGen i ↦ a i`, `oddGen j ↦ 0`). -/
noncomputable def semiFreeEval (a : ι₀ → R) : SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] R :=
  (MvPolynomial.aeval a).comp (semiFreeBodyProj R ι₀ ι₁)

theorem semiFreeEval_def (a : ι₀ → R) :
    semiFreeEval (ι₁ := ι₁) a = (MvPolynomial.aeval a).comp (semiFreeBodyProj R ι₀ ι₁) := rfl

@[simp, grind =] theorem semiFreeEval_evenGen (a : ι₀ → R) (i : ι₀) :
    semiFreeEval (ι₁ := ι₁) a (evenGen i) = a i := by
  rw [semiFreeEval_def, AlgHom.comp_apply, semiFreeBodyProj_evenGen, MvPolynomial.aeval_X]

@[simp, grind =] theorem semiFreeEval_oddGen (a : ι₀ → R) (j : ι₁) :
    semiFreeEval (ι₁ := ι₁) a (oddGen j) = 0 := by
  rw [semiFreeEval_def, AlgHom.comp_apply, semiFreeBodyProj_oddGen, map_zero]

theorem semiFreeEval_eq_zero_of_mem_one (a : ι₀ → R) {x : SemiFreeAlgebra R ι₀ ι₁}
    (hx : x ∈ semiFreeGrading R ι₀ ι₁ 1) : semiFreeEval a x = 0 := by
  rw [semiFreeEval_def, AlgHom.comp_apply, semiFreeBodyProj_eq_zero_of_mem_one R ι₀ ι₁ hx, map_zero]

/-- Every `ε : SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] R` vanishing on odd elements is a `semiFreeEval`. -/
theorem eq_semiFreeEval_of_map_one_eq_zero {ε : SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] R}
    (hodd : ∀ x ∈ semiFreeGrading R ι₀ ι₁ 1, ε x = 0) :
    ε = semiFreeEval (fun i ↦ ε (evenGen i)) :=
  semiFree_algHom_ext (fun _ ↦ by simp) fun j ↦ by
    rw [semiFreeEval_oddGen]; exact hodd _ (oddGen_mem_one j)

/-- Augmentation ideal of `d` in `MvPolynomial ι₀ R`, generated by
`semiFreeBodyProj (d (oddGen j))`. -/
noncomputable def augmentationIdeal
    (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁) : Ideal (MvPolynomial ι₀ R) :=
  Ideal.span (Set.range fun j : ι₁ ↦ semiFreeBodyProj R ι₀ ι₁ (d (oddGen j)))

theorem augmentationIdeal_def (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁) :
    augmentationIdeal d =
      Ideal.span (Set.range fun j : ι₁ ↦ semiFreeBodyProj R ι₀ ι₁ (d (oddGen j))) := rfl

theorem semiFreeBodyProj_map_oddGen_mem_augmentationIdeal
    (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁) (j : ι₁) :
    semiFreeBodyProj R ι₀ ι₁ (d (oddGen j)) ∈ augmentationIdeal d := Ideal.subset_span ⟨j, rfl⟩

/-- Augmentation locus `MvPolynomial.zeroLocus K (augmentationIdeal d) ⊆ (ι₀ → K)`. -/
noncomputable def augmentationLocus {K : Type*} [Field K]
    (d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁) : Set (ι₀ → K) :=
  MvPolynomial.zeroLocus K (augmentationIdeal d)

theorem augmentationLocus_def {K : Type*} [Field K]
    (d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁) :
    augmentationLocus d = MvPolynomial.zeroLocus K (augmentationIdeal d) := rfl

/-- `semiFreeEval a` is a super-augmentation iff `MvPolynomial.aeval a` annihilates
`augmentationIdeal d`. -/
theorem isSuperAugmentation_semiFreeEval_iff
    {d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d) (a : ι₀ → R) :
    IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a) ↔
      ∀ p ∈ augmentationIdeal d, MvPolynomial.aeval a p = 0 := by
  refine ⟨fun haug p hp ↦ Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ by
        simpa only [← hj, semiFreeEval_def, AlgHom.comp_apply] using haug.2 (oddGen j))
      (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hp,
    fun hvan ↦ ⟨fun _ ↦ semiFreeEval_eq_zero_of_mem_one a, fun x ↦ ?_⟩⟩
  have h0 : ∀ p : MvPolynomial ι₀ R, semiFreeEval a (d (semiFreeEvenIncl R ι₀ ι₁ p)) = 0 :=
    fun p ↦ semiFreeEval_eq_zero_of_mem_one a
      (by simpa using hd.isSuperderivation.map_mem (semiFreeEvenIncl_mem_zero R ι₀ ι₁ p))
  have hdm : ∀ m : ι₁ →₀ R,
      semiFreeEval a (d ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m)) = 0 := fun m ↦ by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hm₁ hm₂ => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hm₁, hm₂, add_zero]
    | single j r =>
      rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp,
        map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
      change r * semiFreeEval a (d (oddGen j)) = 0
      rw [semiFreeEval_def, AlgHom.comp_apply,
        hvan _ (semiFreeBodyProj_map_oddGen_mem_augmentationIdeal d j), mul_zero]
  have h1 : ∀ w : ExteriorAlgebra R (ι₁ →₀ R),
      semiFreeEval a (d ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w)) = 0 := fun w ↦ by
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [show (1 : MvPolynomial ι₀ R) ⊗ₜ[R] algebraMap R _ r =
            algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
            Algebra.algebraMap_eq_smul_one]; rfl,
        hd.isSuperderivation.map_algebraMap, map_zero]
    | add _ _ hw₁ hw₂ => rw [TensorProduct.tmul_add, map_add, map_add, hw₁, hw₂, add_zero]
    | ι_mul w m ih =>
      have hm1 : ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m :
          SemiFreeAlgebra R ι₀ ι₁) ∈ semiFreeGrading R ι₀ ι₁ 1 :=
        tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m)
      rw [show (1 : MvPolynomial ι₀ R) ⊗ₜ[R] (ExteriorAlgebra.ι R m * w) =
            ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) *
              ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        hd.isSuperderivation.leibniz hm1, map_add, map_mul, hdm m, zero_mul, zero_add,
        koszulSign_one_one, Units.neg_smul, one_smul, map_neg, map_mul, ih, mul_zero, neg_zero]
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂, add_zero]
  | tmul p w =>
    rw [show (p ⊗ₜ[R] w : SemiFreeAlgebra R ι₀ ι₁) =
          semiFreeEvenIncl R ι₀ ι₁ p * ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) by
        rw [semiFreeEvenIncl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      hd.isSuperderivation.leibniz (semiFreeEvenIncl_mem_zero R ι₀ ι₁ p), map_add, map_mul,
      h0 p, zero_mul, zero_add, koszulSign_zero_right, one_smul, map_mul, h1 w, mul_zero]

/-- Over a field `K`, `a ∈ augmentationLocus d` iff `semiFreeEval a` is a super-augmentation. -/
@[grind =] theorem mem_augmentationLocus_iff_isSuperAugmentation {K : Type*} [Field K]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d) {a : ι₀ → K} :
    a ∈ augmentationLocus d ↔ IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d (semiFreeEval a) :=
  (isSuperAugmentation_semiFreeEval_iff hd a).symm

/-- Coordinate shift `R`-algebra endomorphism `F_a` on `SemiFreeAlgebra R ι₀ ι₁`. -/
noncomputable def semiFreeShiftHom (a : ι₀ → R) :
    SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  Algebra.TensorProduct.map
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) (AlgHom.id R _)

private theorem semiFreeShiftHom_comp (a b : ι₀ → R) :
    (semiFreeShiftHom (ι₁ := ι₁) a).comp (semiFreeShiftHom b) = semiFreeShiftHom (a + b) :=
  semiFree_algHom_ext (fun i ↦ by
    simp only [semiFreeShiftHom, AlgHom.comp_apply, AlgHom.id_apply, evenGen_def,
      Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, Pi.add_apply]
    rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      add_assoc, ← MvPolynomial.C_eq_smul_one, ← map_add]) fun _ ↦ by
    simp [semiFreeShiftHom, oddGen_def]

/-- Coordinate shift `R`-algebra automorphism `F_a` sending
`evenGen i ↦ evenGen i + algebraMap R _ (a i)` and fixing `oddGen j`. -/
noncomputable def semiFreeShift (a : ι₀ → R) :
    SemiFreeAlgebra R ι₀ ι₁ ≃ₐ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  AlgEquiv.ofAlgHom (semiFreeShiftHom a) (semiFreeShiftHom (-a))
    (by rw [semiFreeShiftHom_comp, add_neg_cancel]
        exact semiFree_algHom_ext (fun _ ↦ by simp [semiFreeShiftHom, evenGen_def]) fun _ ↦ by
          simp [semiFreeShiftHom, oddGen_def])
    (by rw [semiFreeShiftHom_comp, neg_add_cancel]
        exact semiFree_algHom_ext (fun _ ↦ by simp [semiFreeShiftHom, evenGen_def]) fun _ ↦ by
          simp [semiFreeShiftHom, oddGen_def])

theorem semiFreeShift_toAlgHom (a : ι₀ → R) :
    (semiFreeShift (ι₁ := ι₁) a).toAlgHom = semiFreeShiftHom a := rfl

@[simp, grind =] theorem semiFreeShift_tmul (a : ι₀ → R) (p : MvPolynomial ι₀ R)
    (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    semiFreeShift a (p ⊗ₜ[R] w) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) p ⊗ₜ[R] w := rfl

@[simp, grind =] theorem semiFreeShift_evenGen (a : ι₀ → R) (i : ι₀) :
    semiFreeShift (ι₁ := ι₁) a (evenGen i) =
      evenGen i + algebraMap R (SemiFreeAlgebra R ι₀ ι₁) (a i) := by
  rw [evenGen_def, semiFreeShift_tmul, MvPolynomial.aeval_X, TensorProduct.add_tmul,
    Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one, ← TensorProduct.smul_tmul']; rfl

@[simp, grind =] theorem semiFreeShift_oddGen (a : ι₀ → R) (j : ι₁) :
    semiFreeShift (ι₁ := ι₁) a (oddGen j) = oddGen j := by
  rw [oddGen_def, semiFreeShift_tmul, map_one]

@[simp, grind =] theorem semiFreeShift_symm (a : ι₀ → R) :
    (semiFreeShift (ι₁ := ι₁) a).symm = semiFreeShift (-a) :=
  AlgEquiv.coe_toAlgHom_injective <| semiFree_algHom_ext (fun _ ↦ rfl) fun _ ↦ rfl

theorem semiFreeShift_mem (a : ι₀ → R) {k : ZMod 2} {x : SemiFreeAlgebra R ι₀ ι₁}
    (hx : x ∈ semiFreeGrading R ι₀ ι₁ k) : semiFreeShift a x ∈ semiFreeGrading R ι₀ ι₁ k :=
  semiFreeGrading_induction R ι₀ ι₁ (fun y ↦ semiFreeShift a y ∈ semiFreeGrading R ι₀ ι₁ k)
    (fun _ _ hw ↦ tmul_mem_semiFreeGrading R ι₀ ι₁ _ hw)
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add]; exact add_mem hy₁ hy₂) hx

@[simp, grind =] theorem semiFreeEval_zero_comp_semiFreeShift (a : ι₀ → R) :
    (semiFreeEval (ι₁ := ι₁) 0).comp (semiFreeShift a).toAlgHom = semiFreeEval a :=
  semiFree_algHom_ext (fun i ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, semiFreeShift_evenGen, map_add,
      semiFreeEval_evenGen, Pi.zero_apply, AlgHom.commutes, semiFreeEval_evenGen]
    exact zero_add (a i)) fun _ ↦ by simp

@[simp, grind =] theorem semiFreeEval_comp_semiFreeShift_neg (a : ι₀ → R) :
    (semiFreeEval (ι₁ := ι₁) a).comp (semiFreeShift (-a)).toAlgHom = semiFreeEval 0 :=
  semiFree_algHom_ext (fun i ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, semiFreeShift_evenGen, map_add,
      semiFreeEval_evenGen, Pi.neg_apply, AlgHom.commutes, semiFreeEval_evenGen, Pi.zero_apply]
    exact add_neg_cancel (a i)) fun _ ↦ by simp

/-- The shifted differential `∂_a := F_a ∘ d ∘ F_{-a}` on `SemiFreeAlgebra R ι₀ ι₁`. -/
noncomputable def shiftedDiff (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁)
    (a : ι₀ → R) : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  (semiFreeShift a).toLinearMap.comp (d.comp (semiFreeShift (-a)).toLinearMap)

theorem shiftedDiff_def (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁) (a : ι₀ → R) :
    shiftedDiff d a =
      (semiFreeShift a).toLinearMap.comp (d.comp (semiFreeShift (-a)).toLinearMap) := rfl

@[simp, grind =] theorem shiftedDiff_apply
    (d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁)
    (a : ι₀ → R) (x : SemiFreeAlgebra R ι₀ ι₁) :
    shiftedDiff d a x = semiFreeShift a (d (semiFreeShift (-a) x)) := rfl

/-- Conjugating a super-DG differential by `semiFreeShift a` preserves `IsSuperDGAlgebra`. -/
theorem isSuperDGAlgebra_shiftedDiff
    {d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d) (a : ι₀ → R) :
    IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) (shiftedDiff d a) := by
  rw [isSuperDGAlgebra_iff]
  refine ⟨isSuperderivation_iff.mpr ⟨LinearMap.isHomogeneous_def.mpr fun k x hx ↦
    semiFreeShift_mem a (hd.isSuperderivation.map_mem (semiFreeShift_mem (-a) hx)),
    fun k x hx y ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [shiftedDiff_apply, map_mul]
    rw [hd.isSuperderivation.leibniz (semiFreeShift_mem (-a) hx) (semiFreeShift (-a) y),
      map_add, map_mul, Units.smul_def, map_zsmul, ← Units.smul_def, map_mul,
      ← semiFreeShift_symm a, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · simp only [shiftedDiff_apply, ← semiFreeShift_symm a, AlgEquiv.symm_apply_apply,
      hd.sq_zero, map_zero]

/-- If `semiFreeEval a` is a super-augmentation of `d`, then
`semiFreeEval 0 (shiftedDiff d a x) = 0`. -/
theorem semiFreeEval_zero_shiftedDiff_eq_zero
    {d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁} {a : ι₀ → R}
    (haug : IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a))
    (x : SemiFreeAlgebra R ι₀ ι₁) : semiFreeEval 0 (shiftedDiff d a x) = 0 := by
  have h := AlgHom.congr_fun (semiFreeEval_zero_comp_semiFreeShift (ι₁ := ι₁) a)
    (d (semiFreeShift (-a) x))
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h; rw [shiftedDiff_apply, h]; exact haug.2 _

section OriginCotangent
variable (R ι₀ ι₁)
/-- Augmentation ideal `ker (semiFreeEval 0)` at the origin of `SemiFreeAlgebra R ι₀ ι₁`. -/
noncomputable def originAugIdeal : Ideal (SemiFreeAlgebra R ι₀ ι₁) :=
  RingHom.ker (semiFreeEval (R := R) (ι₀ := ι₀) (ι₁ := ι₁) 0).toRingHom

theorem originAugIdeal_def :
    originAugIdeal R ι₀ ι₁ =
      RingHom.ker (semiFreeEval (R := R) (ι₀ := ι₀) (ι₁ := ι₁) 0).toRingHom := rfl

/-- Square `I²` viewed as an `R`-submodule of `I = originAugIdeal R ι₀ ι₁`. -/
noncomputable def originAugIdealSq : Submodule R ↥(originAugIdeal R ι₀ ι₁) :=
  (originAugIdeal R ι₀ ι₁ * originAugIdeal R ι₀ ι₁).restrictScalars R |>.comap
    ((originAugIdeal R ι₀ ι₁).restrictScalars R).subtype

/-- The linearized complex space `I ⧸ I²` at the origin (`I = originAugIdeal R ι₀ ι₁`). -/
abbrev SemiFreeCotangent : Type _ := ↥(originAugIdeal R ι₀ ι₁) ⧸ originAugIdealSq R ι₀ ι₁
end OriginCotangent

@[simp, grind =] theorem mem_originAugIdeal_iff {x : SemiFreeAlgebra R ι₀ ι₁} :
    x ∈ originAugIdeal R ι₀ ι₁ ↔ semiFreeEval 0 x = 0 := Iff.rfl

section LinearizedDiff
variable {d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁} {a : ι₀ → R}
theorem shiftedDiff_mem_originAugIdeal_sq (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d)
    (haug : IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a))
    {x : SemiFreeAlgebra R ι₀ ι₁} (hx : x ∈ originAugIdeal R ι₀ ι₁ * originAugIdeal R ι₀ ι₁) :
    shiftedDiff d a x ∈ originAugIdeal R ι₀ ι₁ * originAugIdeal R ι₀ ι₁ := by
  have hd' := isSuperDGAlgebra_shiftedDiff hd a
  refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_)
    fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv
  have hu1 : proj (semiFreeGrading R ι₀ ι₁) 1 u ∈ originAugIdeal R ι₀ ι₁ :=
    semiFreeEval_eq_zero_of_mem_one 0 (proj_mem _ 1 u)
  have hu0 : proj (semiFreeGrading R ι₀ ι₁) 0 u ∈ originAugIdeal R ι₀ ι₁ := by
    have hu' : semiFreeEval 0 (proj (semiFreeGrading R ι₀ ι₁) 0 u +
        proj (semiFreeGrading R ι₀ ι₁) 1 u) = 0 := by
      rw [proj_zero_add_proj_one]; exact mem_originAugIdeal_iff.mp hu
    rwa [map_add, mem_originAugIdeal_iff.mp hu1, add_zero] at hu'
  have hpiece : ∀ (k : ZMod 2) {w : SemiFreeAlgebra R ι₀ ι₁},
      w ∈ semiFreeGrading R ι₀ ι₁ k → w ∈ originAugIdeal R ι₀ ι₁ →
      shiftedDiff d a (w * v) ∈ originAugIdeal R ι₀ ι₁ * originAugIdeal R ι₀ ι₁ := by
    intro k w hwk hwm
    rw [hd'.isSuperderivation.leibniz hwk v]
    refine add_mem (Submodule.mul_mem_mul
      (mem_originAugIdeal_iff.mpr (semiFreeEval_zero_shiftedDiff_eq_zero haug w)) hv) ?_
    have hmul := Submodule.mul_mem_mul hwm
      (mem_originAugIdeal_iff.mpr (semiFreeEval_zero_shiftedDiff_eq_zero haug v))
    rcases Int.units_eq_one_or (koszulSign 1 k) with h | h
    · simpa [h] using hmul
    · simpa [h] using neg_mem hmul
  rw [← proj_zero_add_proj_one (semiFreeGrading R ι₀ ι₁) u, add_mul, map_add]
  exact add_mem (hpiece 0 (proj_mem _ 0 u) hu0) (hpiece 1 (proj_mem _ 1 u) hu1)

/-- The **linearized differential** `∂_{a, 1}` on `SemiFreeCotangent R ι₀ ι₁ = I ⧸ I²`. -/
noncomputable def linearizedDiff (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d)
    (haug : IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a)) :
    SemiFreeCotangent R ι₀ ι₁ →ₗ[R] SemiFreeCotangent R ι₀ ι₁ :=
  Submodule.mapQ (originAugIdealSq R ι₀ ι₁) (originAugIdealSq R ι₀ ι₁)
    (((shiftedDiff d a).comp ((originAugIdeal R ι₀ ι₁).restrictScalars R).subtype).codRestrict
      ((originAugIdeal R ι₀ ι₁).restrictScalars R)
      fun x ↦ semiFreeEval_zero_shiftedDiff_eq_zero haug x.val)
    (fun _ hx ↦ shiftedDiff_mem_originAugIdeal_sq hd haug hx)

@[simp, grind =] theorem linearizedDiff_mk (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d)
    (haug : IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a))
    (x : ↥(originAugIdeal R ι₀ ι₁)) :
    linearizedDiff hd haug (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨shiftedDiff d a x.val,
        semiFreeEval_zero_shiftedDiff_eq_zero haug x.val⟩ := rfl

/-- The linearized differential squares to zero: `∂_{a, 1} ∘ ∂_{a, 1} = 0`. -/
@[simp, grind =] theorem linearizedDiff_comp_self
    (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) d)
    (haug : IsSuperAugmentation (semiFreeGrading R ι₀ ι₁) d (semiFreeEval a)) :
    (linearizedDiff hd haug).comp (linearizedDiff hd haug) = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (originAugIdealSq R ι₀ ι₁) q
  simp only [LinearMap.comp_apply, linearizedDiff_mk, LinearMap.zero_apply]
  have h0 : (⟨shiftedDiff d a (shiftedDiff d a x.val),
      semiFreeEval_zero_shiftedDiff_eq_zero haug _⟩ : ↥(originAugIdeal R ι₀ ι₁)) = 0 :=
    Subtype.ext ((isSuperDGAlgebra_shiftedDiff hd a).sq_zero x.val)
  rw [h0]; rfl
end LinearizedDiff
end SemiFreeAugmentations

/-! ### Finite-dimensional Nullstellensatz augmentation theorem -/

section Nullstellensatz
/-- **Finite-Dimensional Nullstellensatz Augmentation Theorem**: over an algebraically closed
field `K` with `Invertible (2 : K)` and `[Finite ι₀]`, the five conditions are equivalent:
(1) `1 ∈ augmentationIdeal d`, (2) `augmentationLocus d = ∅`, (3) no super-augmentation exists,
(4) `1 ∈ LinearMap.range d`, (5) `Subsingleton (SuperCohomology (semiFreeGrading K ι₀ ι₁) d)`. -/
theorem tfae_semiFree_augmentation_finite {K : Type*} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {ι₀ ι₁ : Type*} [Finite ι₀]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d) :
    List.TFAE
      [ (1 : MvPolynomial ι₀ K) ∈ augmentationIdeal d,
        augmentationLocus d = ∅,
        ¬ ∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K,
            IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε,
        (1 : SemiFreeAlgebra K ι₀ ι₁) ∈ LinearMap.range d,
        Subsingleton (SuperCohomology (semiFreeGrading K ι₀ ι₁) d) ] := by
  tfae_have 1 → 2 := fun h1 ↦ Set.eq_empty_of_forall_notMem fun a ha ↦ by
    have h0 := ha 1 h1; rw [map_one] at h0; exact one_ne_zero h0
  tfae_have 2 → 1 := fun hempty ↦ by
    have hrad : (1 : MvPolynomial ι₀ K) ∈ (augmentationIdeal d).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K),
        ← augmentationLocus_def, hempty, MvPolynomial.vanishingIdeal_empty]
      trivial
    obtain ⟨n, hn⟩ := hrad; simpa only [one_pow] using hn
  tfae_have 2 → 3 := fun hempty ⟨ε, hε⟩ ↦ by
    have hmem : (fun i ↦ ε (evenGen i)) ∈ augmentationLocus d :=
      (mem_augmentationLocus_iff_isSuperAugmentation hd).mpr
        (eq_semiFreeEval_of_map_one_eq_zero hε.1 ▸ hε)
    rwa [hempty] at hmem
  tfae_have 3 → 2 := fun hno ↦ Set.eq_empty_of_forall_notMem fun a ha ↦
    hno ⟨semiFreeEval a, (mem_augmentationLocus_iff_isSuperAugmentation hd).mp ha⟩
  tfae_have 1 → 4 := fun h1 ↦ by
    have hlift : ∀ p ∈ augmentationIdeal d,
        ∃ x : SemiFreeAlgebra K ι₀ ι₁,
          x ∈ semiFreeGrading K ι₀ ι₁ 1 ∧ semiFreeBodyProj K ι₀ ι₁ (d x) = p := by
      intro p hp; rw [augmentationIdeal_def] at hp
      refine Submodule.span_induction ?_ ⟨0, zero_mem _, by simp⟩
        (fun _ _ _ _ ⟨x₁, hx₁, hp₁⟩ ⟨x₂, hx₂, hp₂⟩ ↦
          ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [map_add, map_add, hp₁, hp₂]⟩) ?_ hp
      · rintro _ ⟨j, rfl⟩; exact ⟨oddGen j, oddGen_mem_one j, rfl⟩
      · rintro q _ _ ⟨x, hx, hp⟩
        have hdq : d (semiFreeEvenIncl K ι₀ ι₁ q) ∈ semiFreeGrading K ι₀ ι₁ 1 := by
          simpa using hd.isSuperderivation.map_mem (semiFreeEvenIncl_mem_zero K ι₀ ι₁ q)
        refine ⟨semiFreeEvenIncl K ι₀ ι₁ q * x,
          by simpa using SetLike.mul_mem_graded (semiFreeEvenIncl_mem_zero K ι₀ ι₁ q) hx, ?_⟩
        rw [hd.isSuperderivation.leibniz (semiFreeEvenIncl_mem_zero K ι₀ ι₁ q) x,
          koszulSign_zero_right, one_smul, map_add, map_mul, map_mul,
          semiFreeBodyProj_eq_zero_of_mem_one K ι₀ ι₁ hdq,
          zero_mul, zero_add, semiFreeBodyProj_semiFreeEvenIncl, hp, smul_eq_mul]
    obtain ⟨x, hx1, hPx⟩ := hlift 1 h1
    exact hd.one_mem_range_of_map_eq_one_add_nilpotent (x := x)
      (sub_mem (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        hd.isSuperderivation.map_mem hx1) (SetLike.one_mem_graded _))
      (isNilpotent_of_semiFreeBodyProj_eq_zero K ι₀ ι₁ (by simp [hPx])) (by simp)
  tfae_have 4 → 3 := fun h1 ⟨ε, hε⟩ ↦ one_notMem_range_of_isSuperAugmentation hε h1
  tfae_have 4 ↔ 5 := (subsingleton_superCohomology_iff_one_mem_range hd).symm
  tfae_finish
end Nullstellensatz

/-! ### Functoriality of `SemiFreeAlgebra` along generator maps -/

section Functoriality
variable {R : Type*} [CommRing R] {ι₀ ι₁ ι₀' ι₁' : Type*}
/-- Functorial `R`-algebra homomorphism `SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] SemiFreeAlgebra R ι₀' ι₁'`
induced by maps `f₀ : ι₀ → ι₀'` and `f₁ : ι₁ → ι₁'`. -/
noncomputable def semiFreeMap (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') :
    SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] SemiFreeAlgebra R ι₀' ι₁' :=
  Algebra.TensorProduct.map (MvPolynomial.rename f₀)
    (ExteriorAlgebra.map (Finsupp.lmapDomain R R f₁))

theorem semiFreeMap_def (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') :
    semiFreeMap (R := R) f₀ f₁ = Algebra.TensorProduct.map (MvPolynomial.rename f₀)
      (ExteriorAlgebra.map (Finsupp.lmapDomain R R f₁)) := rfl

@[simp, grind =] theorem semiFreeMap_tmul (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁')
    (p : MvPolynomial ι₀ R) (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    semiFreeMap f₀ f₁ (p ⊗ₜ[R] w) = MvPolynomial.rename f₀ p ⊗ₜ[R]
      ExteriorAlgebra.map (Finsupp.lmapDomain R R f₁) w := rfl

@[simp, grind =] theorem semiFreeMap_evenGen (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') (i : ι₀) :
    semiFreeMap (R := R) f₀ f₁ (evenGen i) = evenGen (f₀ i) := by
  rw [evenGen_def, semiFreeMap_tmul, MvPolynomial.rename_X, map_one, evenGen_def]

@[simp, grind =] theorem semiFreeMap_oddGen (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') (j : ι₁) :
    semiFreeMap (R := R) f₀ f₁ (oddGen j) = oddGen (f₁ j) := by
  rw [oddGen_def, semiFreeMap_tmul, map_one, ExteriorAlgebra.map_apply_ι,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, oddGen_def]

@[simp, grind =] theorem semiFreeMap_id :
    semiFreeMap (R := R) (id : ι₀ → ι₀) (id : ι₁ → ι₁) = AlgHom.id R (SemiFreeAlgebra R ι₀ ι₁) :=
  semiFree_algHom_ext (fun _ ↦ by simp) fun _ ↦ by simp

@[simp, grind =] theorem semiFreeMap_comp {ι₀'' ι₁'' : Type*} (g₀ : ι₀' → ι₀'') (g₁ : ι₁' → ι₁'')
    (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') :
    (semiFreeMap (R := R) g₀ g₁).comp (semiFreeMap f₀ f₁) = semiFreeMap (g₀ ∘ f₀) (g₁ ∘ f₁) :=
  semiFree_algHom_ext (fun _ ↦ by simp) fun _ ↦ by simp

/-- `semiFreeMap f₀ f₁` preserves the `ZMod 2`-grading `semiFreeGrading`. -/
theorem semiFreeMap_mem (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') {k : ZMod 2}
    {x : SemiFreeAlgebra R ι₀ ι₁} (hx : x ∈ semiFreeGrading R ι₀ ι₁ k) :
    semiFreeMap f₀ f₁ x ∈ semiFreeGrading R ι₀' ι₁' k := by
  refine semiFreeGrading_induction R ι₀ ι₁
    (fun y ↦ semiFreeMap f₀ f₁ y ∈ semiFreeGrading R ι₀' ι₁' k) (fun p w hw ↦ ?_)
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add]; exact add_mem hy₁ hy₂) hx
  rw [semiFreeMap_tmul]; refine tmul_mem_semiFreeGrading R ι₀' ι₁' _ ?_
  induction w, hw using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases eq_zero_or_eq_one k with rfl | rfl
    · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes]; exact SetLike.algebraMap_mem_graded _ r
    · obtain ⟨m, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [ExteriorAlgebra.map_apply_ι]; exact CliffordAlgebra.ι_mem_evenOdd_one _ _
  | add _ _ _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
  | ι_mul_ι_mul m₁ m₂ u _ ih =>
    change ExteriorAlgebra.map (Finsupp.lmapDomain R R f₁)
      (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * u) ∈ _
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    simpa using SetLike.mul_mem_graded
      (odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one _ _)
        (CliffordAlgebra.ι_mem_evenOdd_one _ _)) ih

@[simp, grind =] theorem semiFreeBodyProj_comp_semiFreeMap (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁') :
    (semiFreeBodyProj R ι₀' ι₁').comp (semiFreeMap f₀ f₁) =
      (MvPolynomial.rename f₀).comp (semiFreeBodyProj R ι₀ ι₁) :=
  semiFree_algHom_ext (fun _ ↦ by simp) fun _ ↦ by simp

@[simp, grind =] theorem semiFreeEval_comp_semiFreeMap (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁')
    (a : ι₀' → R) : (semiFreeEval a).comp (semiFreeMap f₀ f₁) = semiFreeEval (a ∘ f₀) :=
  semiFree_algHom_ext (fun _ ↦ by simp) fun _ ↦ by simp
end Functoriality

/-! ### `ℤ`-graded counterexample and `ℂ`-witnesses -/

section CounterexampleAndWitnesses
private theorem isSuperDGAlgebra_mulLeft_tensor_contractLeft {R ι₀ ι₁ : Type*} [CommRing R]
    (c : MvPolynomial ι₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁)
      (TensorProduct.map (LinearMap.mulLeft R c)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι₁ →₀ R))) φ)) := by
  let D : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁ :=
    TensorProduct.map (LinearMap.mulLeft R c)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι₁ →₀ R))) φ)
  change IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) D; rw [isSuperDGAlgebra_iff]
  refine ⟨isSuperderivation_iff.mpr ⟨LinearMap.isHomogeneous_def.mpr fun k x hx ↦
    semiFreeGrading_induction R ι₀ ι₁ (fun z ↦ D z ∈ semiFreeGrading R ι₀ ι₁ (k + 1))
      (fun _ _ hw ↦ tmul_mem_semiFreeGrading R ι₀ ι₁ _
        ((isSuperderivation_contractLeft φ).map_mem hw))
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hx, fun k x hx y ↦ ?_⟩, fun x ↦ ?_⟩
  · refine semiFreeGrading_induction R ι₀ ι₁
      (fun z ↦ D (z * y) = D z * y + koszulSign 1 k • (z * D y)) (fun p₁ w₁ hw₁ ↦ ?_)
      (fun _ _ hu₁ hu₂ ↦ by
        rw [add_mul, map_add, hu₁, hu₂, map_add, add_mul, add_mul, smul_add]; abel) hx
    induction y using TensorProduct.inductionOn with
    | add _ _ hv₁ hv₂ => rw [mul_add, map_add, hv₁, hv₂, map_add, mul_add, mul_add, smul_add]; abel
    | tmul p₂ w₂ =>
      simp only [D, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply]
      rw [(isSuperderivation_contractLeft φ).leibniz hw₁ w₂, TensorProduct.tmul_add,
        show c * (p₁ * p₂) = (c * p₁) * p₂ by ring]
      congr 1; rw [show (c * p₁) * p₂ = p₁ * (c * p₂) by ring]
      rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;> simp [h, TensorProduct.tmul_neg]
  · induction x using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | tmul _ _ =>
      simp only [D, TensorProduct.map_tmul, CliffordAlgebra.contractLeft_contractLeft,
        TensorProduct.tmul_zero]

/-- `ℤ`-graded commutative algebra `R[y, z] ⊗_R Λ_R(x)` with `|y| = 2`, `|z| = -2`, `|x| = 1`. -/
abbrev intGradedCounterexampleAlgebra (R : Type*) [CommRing R] : Type _ :=
  SemiFreeAlgebra R Bool Unit

/-- Weight function on `Bool` for the `ℤ`-graded counterexample: `false ↦ 2`, `true ↦ -2`. -/
def counterexampleWeight : Bool → ℤ | false => 2 | true => -2

section CounterexampleRing
variable (R : Type*) [CommRing R]
/-- Explicit `ℤ`-grading on `intGradedCounterexampleAlgebra R` (`p ⊗ₜ 1` of weight `n` plus
`q ⊗ₜ x` of weight `n - 1`). -/
noncomputable def intGradedCounterexampleGrading (n : ℤ) :
    Submodule R (intGradedCounterexampleAlgebra R) :=
  ((MvPolynomial.weightedHomogeneousSubmodule R counterexampleWeight n).map
      ((TensorProduct.mk R (MvPolynomial Bool R) (ExteriorAlgebra R (Unit →₀ R))).flip 1)) ⊔
    ((MvPolynomial.weightedHomogeneousSubmodule R counterexampleWeight (n - 1)).map
      ((TensorProduct.mk R (MvPolynomial Bool R) (ExteriorAlgebra R (Unit →₀ R))).flip
        (ExteriorAlgebra.ι R (Finsupp.single () (1 : R)))))

/-- The odd generator `x` (degree `1`) of `intGradedCounterexampleAlgebra R`. -/
noncomputable def counterexampleX : intGradedCounterexampleAlgebra R := oddGen (ι₀ := Bool) ()

/-- The even generator `y` (degree `2`) of `intGradedCounterexampleAlgebra R`. -/
noncomputable def counterexampleY : intGradedCounterexampleAlgebra R := evenGen (ι₁ := Unit) false

/-- The even generator `z` (degree `-2`) of `intGradedCounterexampleAlgebra R`. -/
noncomputable def counterexampleZ : intGradedCounterexampleAlgebra R := evenGen (ι₁ := Unit) true

theorem counterexampleX_mem_one : counterexampleX R ∈ intGradedCounterexampleGrading R 1 :=
  Submodule.mem_sup_right ⟨1, by
    rw [sub_self, SetLike.mem_coe, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_one R counterexampleWeight, rfl⟩

theorem counterexampleY_mem_two : counterexampleY R ∈ intGradedCounterexampleGrading R 2 :=
  Submodule.mem_sup_left ⟨MvPolynomial.X false,
    (MvPolynomial.mem_weightedHomogeneousSubmodule R counterexampleWeight 2 _).mpr
      (MvPolynomial.isWeightedHomogeneous_X R counterexampleWeight false), rfl⟩

theorem counterexampleZ_mem_neg_two : counterexampleZ R ∈ intGradedCounterexampleGrading R (-2) :=
  Submodule.mem_sup_left ⟨MvPolynomial.X true,
    (MvPolynomial.mem_weightedHomogeneousSubmodule R counterexampleWeight (-2) _).mpr
      (MvPolynomial.isWeightedHomogeneous_X R counterexampleWeight true), rfl⟩

/-- Differential `∂` on `intGradedCounterexampleAlgebra R` (`∂ x = 1 + y * z`, `∂ y = ∂ z = 0`). -/
noncomputable def intGradedCounterexampleDiff :
    intGradedCounterexampleAlgebra R →ₗ[R] intGradedCounterexampleAlgebra R :=
  TensorProduct.map
    (LinearMap.mulLeft R (1 + MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool R))
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Unit →₀ R)))
      (FunLike.evalLinearMap R (Unit →₀ R) ()))

theorem intGradedCounterexampleDiff_def :
    intGradedCounterexampleDiff R =
      TensorProduct.map
        (LinearMap.mulLeft R
          (1 + MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool R))
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Unit →₀ R)))
          (FunLike.evalLinearMap R (Unit →₀ R) ())) := rfl

private lemma contractLeft_lapply_one :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Unit →₀ R)))
      (FunLike.evalLinearMap R (Unit →₀ R) ()) (1 : ExteriorAlgebra R (Unit →₀ R)) = 0 :=
  (isSuperderivation_contractLeft (R := R) (M := Unit →₀ R)
    (FunLike.evalLinearMap R (Unit →₀ R) ())).map_one

@[simp, grind =] theorem intGradedCounterexampleDiff_X :
    intGradedCounterexampleDiff R (counterexampleX R) =
      1 + counterexampleY R * counterexampleZ R := by
  rw [intGradedCounterexampleDiff_def, counterexampleX, oddGen_def, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, mul_one,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (Unit →₀ R)), FunLike.evalLinearMap_apply,
    Finsupp.single_eq_same, map_one, TensorProduct.add_tmul, counterexampleY, counterexampleZ,
    evenGen_def, evenGen_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl

@[simp, grind =] theorem intGradedCounterexampleDiff_Y :
    intGradedCounterexampleDiff R (counterexampleY R) = 0 := by
  rw [intGradedCounterexampleDiff_def, counterexampleY, evenGen_def, TensorProduct.map_tmul,
    contractLeft_lapply_one R, TensorProduct.tmul_zero]

@[simp, grind =] theorem intGradedCounterexampleDiff_Z :
    intGradedCounterexampleDiff R (counterexampleZ R) = 0 := by
  rw [intGradedCounterexampleDiff_def, counterexampleZ, evenGen_def, TensorProduct.map_tmul,
    contractLeft_lapply_one R, TensorProduct.tmul_zero]

theorem isSuperDGAlgebra_intGradedCounterexampleDiff :
    IsSuperDGAlgebra (semiFreeGrading R Bool Unit) (intGradedCounterexampleDiff R) :=
  isSuperDGAlgebra_mulLeft_tensor_contractLeft _ _

/-- `intGradedCounterexampleDiff R` has homological degree `-1` on the `ℤ`-grading. -/
theorem intGradedCounterexampleDiff_mem_sub_one (n : ℤ)
    {a : intGradedCounterexampleAlgebra R} (ha : a ∈ intGradedCounterexampleGrading R n) :
    intGradedCounterexampleDiff R a ∈ intGradedCounterexampleGrading R (n - 1) := by
  rw [intGradedCounterexampleGrading, Submodule.mem_sup] at ha
  obtain ⟨_, ⟨p, _, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ := ha
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply, map_add]
  rw [show intGradedCounterexampleDiff R (p ⊗ₜ[R] (1 : ExteriorAlgebra R (Unit →₀ R))) = 0 by
      rw [intGradedCounterexampleDiff_def, TensorProduct.map_tmul, contractLeft_lapply_one R,
        TensorProduct.tmul_zero], zero_add]
  refine Submodule.mem_sup_left ⟨(1 + MvPolynomial.X false * MvPolynomial.X true) * q, ?_, ?_⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_weightedHomogeneousSubmodule] at hq ⊢
    have hmul : MvPolynomial.IsWeightedHomogeneous counterexampleWeight
        (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool R) 0 := by
      simpa [counterexampleWeight] using
        (MvPolynomial.isWeightedHomogeneous_X R counterexampleWeight false).mul
          (MvPolynomial.isWeightedHomogeneous_X R counterexampleWeight true)
    simpa using ((MvPolynomial.isWeightedHomogeneous_one R counterexampleWeight).add hmul).mul hq
  · simp only [LinearMap.flip_apply, TensorProduct.mk_apply, intGradedCounterexampleDiff_def,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply,
      CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (Unit →₀ R)),
      FunLike.evalLinearMap_apply, Finsupp.single_eq_same, map_one]

/-- The `ZMod 2`-graded augmentation `y ↦ 1, z ↦ -1, x ↦ 0` on the counterexample CDGA. -/
theorem isSuperAugmentation_intGradedCounterexample :
    IsSuperAugmentation (semiFreeGrading R Bool Unit) (intGradedCounterexampleDiff R)
      (semiFreeEval (fun b : Bool ↦ if b then (-1 : R) else 1)) := by
  rw [isSuperAugmentation_semiFreeEval_iff (isSuperDGAlgebra_intGradedCounterexampleDiff R)]
  refine fun p hp ↦ Submodule.span_induction (by
      rintro _ ⟨⟨⟩, rfl⟩
      change MvPolynomial.aeval (fun b : Bool ↦ if b then (-1 : R) else 1)
        (semiFreeBodyProj R Bool Unit (intGradedCounterexampleDiff R (counterexampleX R))) = 0
      rw [intGradedCounterexampleDiff_X, map_add, map_one, map_mul, counterexampleY,
        counterexampleZ, semiFreeBodyProj_evenGen, semiFreeBodyProj_evenGen]; simp)
    (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hp

/-- Over any nontrivial `R`, `1` is not a boundary in `intGradedCounterexampleAlgebra R`. -/
theorem one_notMem_range_intGradedCounterexampleDiff [Nontrivial R] :
    (1 : intGradedCounterexampleAlgebra R) ∉ LinearMap.range (intGradedCounterexampleDiff R) :=
  one_notMem_range_of_isSuperAugmentation (isSuperAugmentation_intGradedCounterexample R)

/-- Over any nontrivial `R`, `intGradedCounterexampleAlgebra R` admits no `ℤ`-graded augmentation,
even though its cohomology is nontrivial and it admits a `ZMod 2`-graded augmentation. -/
theorem not_exists_intGraded_augmentation_counterexample [Nontrivial R] :
    ¬ ∃ ε : intGradedCounterexampleAlgebra R →ₐ[R] R,
        (∀ n : ℤ, n ≠ 0 → ∀ a ∈ intGradedCounterexampleGrading R n, ε a = 0) ∧
        (∀ a : intGradedCounterexampleAlgebra R, ε (intGradedCounterexampleDiff R a) = 0) := by
  rintro ⟨ε, hdeg, hdiff⟩
  have hy := hdeg 2 (by decide) (counterexampleY R) (counterexampleY_mem_two R)
  have h0 := hdiff (counterexampleX R)
  rw [intGradedCounterexampleDiff_X, map_add, map_one, map_mul, hy, zero_mul, add_zero] at h0
  exact one_ne_zero h0
end CounterexampleRing

/-- Positive witness for `tfae_semiFree_augmentation_finite` over `ℂ` (zero differential). -/
theorem exists_semiFree_complex_augmentation_witness :
    ∃ d : SemiFreeAlgebra ℂ Unit Unit →ₗ[ℂ] SemiFreeAlgebra ℂ Unit Unit,
      IsSuperDGAlgebra (semiFreeGrading ℂ Unit Unit) d ∧
        (∃ ε : SemiFreeAlgebra ℂ Unit Unit →ₐ[ℂ] ℂ,
          IsSuperAugmentation (semiFreeGrading ℂ Unit Unit) d ε) ∧
        Nontrivial (SuperCohomology (semiFreeGrading ℂ Unit Unit) d) :=
  have haug : IsSuperAugmentation (semiFreeGrading ℂ Unit Unit) 0 (semiFreeEval 0) :=
    ⟨fun _ ↦ semiFreeEval_eq_zero_of_mem_one 0, fun _ ↦ by simp⟩
  ⟨0, isSuperDGAlgebra_zero _, ⟨semiFreeEval 0, haug⟩,
    nontrivial_superCohomology_of_isSuperAugmentation (isSuperDGAlgebra_zero _) ⟨_, haug⟩⟩

/-- Negative witness for `tfae_semiFree_augmentation_finite` over `ℂ` (`d (oddGen ()) = 1`). -/
theorem exists_semiFree_complex_acyclic_witness :
    ∃ d : SemiFreeAlgebra ℂ Unit Unit →ₗ[ℂ] SemiFreeAlgebra ℂ Unit Unit,
      IsSuperDGAlgebra (semiFreeGrading ℂ Unit Unit) d ∧
        (¬ ∃ ε : SemiFreeAlgebra ℂ Unit Unit →ₐ[ℂ] ℂ,
          IsSuperAugmentation (semiFreeGrading ℂ Unit Unit) d ε) ∧
        Subsingleton (SuperCohomology (semiFreeGrading ℂ Unit Unit) d) := by
  let d : SemiFreeAlgebra ℂ Unit Unit →ₗ[ℂ] SemiFreeAlgebra ℂ Unit Unit :=
    TensorProduct.map (LinearMap.mulLeft ℂ (1 : MvPolynomial Unit ℂ))
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Unit →₀ ℂ)))
        (FunLike.evalLinearMap ℂ (Unit →₀ ℂ) ()))
  have hd := isSuperDGAlgebra_mulLeft_tensor_contractLeft (ι₀ := Unit) (ι₁ := Unit) 1
    (FunLike.evalLinearMap ℂ (Unit →₀ ℂ) ())
  have h1 : (1 : SemiFreeAlgebra ℂ Unit Unit) ∈ LinearMap.range d :=
    ⟨oddGen (), by
      simp only [d, oddGen_def, TensorProduct.map_tmul, LinearMap.mulLeft_apply, one_mul,
        CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (Unit →₀ ℂ)),
        FunLike.evalLinearMap_apply, Finsupp.single_eq_same, map_one]; rfl⟩
  exact ⟨d, hd, ((tfae_semiFree_augmentation_finite hd).out 4 3).mp h1,
    (subsingleton_superCohomology_iff_one_mem_range hd).mpr h1⟩
end CounterexampleAndWitnesses

end Superalgebra

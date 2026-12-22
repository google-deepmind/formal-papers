module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Rescale

import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
import PaperLib.RingTheory.Jacobian.PolyImageDim
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Quasihomogeneous Non-Degeneracy, Diagonal Fixed Loci, and Combinatorial Support Criteria

This module develops the algebraic and combinatorial theory of origin non-degeneracy for
multivariate and weighted-homogeneous polynomials:

1. **Origin critical non-degeneracy and diagonal symmetries**:
   `MvPolynomial.IsNonDegenerateAtOrigin`, rescaling invariance
   (`MvPolynomial.isNonDegenerateAtOrigin_rescale_iff`), and the Ebeling--Takahashi fixed-locus
   restriction `MvPolynomial.fixedLocusRestrict`
   (`MvPolynomial.IsNonDegenerateAtOrigin.fixedLocusRestrict`).
2. **Hertling--Kurbel combinatorial support conditions**: `MvPolynomial.supportedIn`,
   `MvPolynomial.weightedLattice`, `MvPolynomial.shiftSupport`, `MvPolynomial.SatisfiesC1`,
   `MvPolynomial.SatisfiesC1Prime`, `MvPolynomial.SatisfiesC2`, `MvPolynomial.SatisfiesC2Prime`,
   and their four-way equivalence (`MvPolynomial.tfae_combinatorialConditions`).
3. **Necessity of `(C1)`**: Krull's height theorem and Hilbert's Nullstellensatz show origin
   non-degeneracy over `[IsAlgClosed K]` forces `SatisfiesC1` on `f.support`
   (`MvPolynomial.satisfiesC1_of_isNonDegenerateAtOrigin`).
4. **Sufficiency of `(C1)`**: in characteristic zero, `SatisfiesC1` implies
   principal-Zariski-open non-degeneracy of `polyOfCoeff R c` via the affine polynomial-image
   Jacobian rank bound (`MvPolynomial.exists_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1`,
   `MvPolynomial.exists_forall_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1`,
   `MvPolynomial.tfae_isNonDegenerateAtOrigin_polyOfCoeff`).
5. **Concrete witnesses**: positive check on `X₀³ + X₁²` (`MvPolynomial.cuspWitnessPoly`) and
   sharpness counterexample on `X₀⁶ X₃ + X₁⁹ X₂ + X₂³ X₃ + X₃⁷`
   (`MvPolynomial.hkDegenerateWitnessPoly`) with failing set `{0, 2}`.

## Main declarations

- `MvPolynomial.IsNonDegenerateAtOrigin`, `MvPolynomial.isNonDegenerateAtOrigin_rescale_iff`,
  `MvPolynomial.fixedLocusRestrict`, `MvPolynomial.IsNonDegenerateAtOrigin.fixedLocusRestrict`.
- `MvPolynomial.supportedIn`, `MvPolynomial.weightedLattice`, `MvPolynomial.shiftSupport`,
  `MvPolynomial.SatisfiesC1At`, `MvPolynomial.SatisfiesC1`, `MvPolynomial.SatisfiesC1Prime`,
  `MvPolynomial.SatisfiesC2At`, `MvPolynomial.SatisfiesC2`, `MvPolynomial.SatisfiesC2Prime`,
  `MvPolynomial.tfae_combinatorialConditions`.
- `MvPolynomial.satisfiesC1_of_isNonDegenerateAtOrigin`,
  `MvPolynomial.satisfiesC2_of_isNonDegenerateAtOrigin`.
- `MvPolynomial.polyOfCoeff`, `MvPolynomial.weight_pos_of_satisfiesC1`,
  `MvPolynomial.exists_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1`,
  `MvPolynomial.exists_forall_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1`,
  `MvPolynomial.tfae_isNonDegenerateAtOrigin_polyOfCoeff`.
- `MvPolynomial.cuspWitnessPoly`, `MvPolynomial.hkDegenerateWitnessPoly`,
  `MvPolynomial.not_satisfiesC1At_hkDegenerateWitnessPoly`,
  `MvPolynomial.not_isNonDegenerateAtOrigin_hkDegenerateWitnessPoly`.

## References

* Anton Rarovskii, *Non-invertible quasihomogeneous singularities and their Landau-Ginzburg
  orbifolds*, arXiv:2405.17091 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function Matrix

namespace MvPolynomial

/-! ### 1. Origin critical non-degeneracy and Ebeling--Takahashi fixed-locus restriction -/

section OriginNonDegeneracy
variable {σ K : Type*}

private lemma extend_subtype_zero (σ K : Type*) {p : σ → Prop} [Zero K] :
    Function.extend (Subtype.val : {i // p i} → σ) (0 : {i // p i} → K) (0 : σ → K) = 0 := by
  refine _root_.funext fun i ↦ ?_
  by_cases hi : p i
  · exact Subtype.val_injective.extend_apply (0 : {k // p k} → K) (0 : σ → K) ⟨i, hi⟩
  · exact Function.extend_apply' _ _ _ fun ⟨⟨_, hk⟩, heq⟩ ↦ hi (heq ▸ hk)

/-- A multivariate polynomial `f ∈ K[X_σ]` is non-degenerate at the origin if `0 : σ → K` is the
unique affine critical point of `f`, i.e. `(∀ i, eval x (pderiv i f) = 0) ↔ x = 0`. -/
def IsNonDegenerateAtOrigin [CommSemiring K] (f : MvPolynomial σ K) : Prop :=
  ∀ x : σ → K, (∀ i : σ, eval x (pderiv i f) = 0) ↔ x = 0

/-- Definitional expansion of `MvPolynomial.IsNonDegenerateAtOrigin`. -/
theorem isNonDegenerateAtOrigin_def [CommSemiring K] (f : MvPolynomial σ K) :
    f.IsNonDegenerateAtOrigin = (∀ x : σ → K, (∀ i : σ, eval x (pderiv i f) = 0) ↔ x = 0) := by
  rfl

/-- Characterization of `MvPolynomial.IsNonDegenerateAtOrigin`. -/
theorem isNonDegenerateAtOrigin_iff [CommSemiring K] {f : MvPolynomial σ K} :
    f.IsNonDegenerateAtOrigin ↔ ∀ x : σ → K, (∀ i : σ, eval x (pderiv i f) = 0) ↔ x = 0 := by rfl

/-- Any critical point of a polynomial satisfying `IsNonDegenerateAtOrigin` equals `0`. -/
theorem IsNonDegenerateAtOrigin.eq_zero_of_pderiv [CommSemiring K] {f : MvPolynomial σ K}
    (hf : f.IsNonDegenerateAtOrigin) {x : σ → K} (hx : ∀ i : σ, eval x (pderiv i f) = 0) :
    x = 0 := (hf x).mp hx

/-- Every coordinate partial derivative of a polynomial satisfying `IsNonDegenerateAtOrigin`
vanishes at `0`. -/
theorem IsNonDegenerateAtOrigin.eval_zero_pderiv [CommSemiring K] {f : MvPolynomial σ K}
    (hf : f.IsNonDegenerateAtOrigin) (i : σ) : eval 0 (pderiv i f) = 0 := (hf 0).mpr rfl i

/-- Over a field, diagonal variable rescaling by nonzero scalars preserves and reflects
`IsNonDegenerateAtOrigin`. -/
theorem isNonDegenerateAtOrigin_rescale_iff [Field K] {c : σ → K} (hc : ∀ i, c i ≠ 0)
    (f : MvPolynomial σ K) :
    (rescale c f).IsNonDegenerateAtOrigin ↔ f.IsNonDegenerateAtOrigin := by
  have hev : ∀ (x : σ → K) (i : σ),
      eval x (pderiv i (rescale c f)) = c i * eval (fun j ↦ c j * x j) (pderiv i f) := fun x i ↦ by
    rw [pderiv_rescale, map_mul, eval_C]
    simpa [aeval_eq_eval, smul_eq_mul] using congrArg (c i * ·) (aeval_rescale c x (pderiv i f))
  have h0_mul : (fun j : σ ↦ c j * (0 : K)) = 0 := _root_.funext fun _ ↦ mul_zero _
  refine ⟨fun h x ↦ ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩, fun h x ↦ ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩⟩
  · have hcx : (fun j ↦ (c j)⁻¹ * x j) = 0 := (h fun j ↦ (c j)⁻¹ * x j).mp fun i ↦ by
      have hmul : (fun j ↦ c j * ((c j)⁻¹ * x j)) = x :=
        _root_.funext fun j ↦ by rw [← mul_assoc, mul_inv_cancel₀ (hc j), one_mul]
      rw [hev, hmul, hx i, mul_zero]
    exact _root_.funext fun j ↦ by simpa [inv_eq_zero, hc j] using congrFun hcx j
  · subst hx0; have h0 := h.eval_zero_pderiv i
    rw [hev, show (fun j ↦ c j * (0 : σ → K) j) = 0 from h0_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hc i)
  · have hcx : (fun j ↦ c j * x j) = 0 := (h fun j ↦ c j * x j).mp fun i ↦
      (mul_eq_zero.mp (hev x i ▸ hx i)).resolve_left (hc i)
    exact _root_.funext fun j ↦ by simpa [hc j] using congrFun hcx j
  · subst hx0
    rw [hev, show (fun j ↦ c j * (0 : σ → K) j) = 0 from h0_mul, h.eval_zero_pderiv i, mul_zero]

/-- Restriction of `f : MvPolynomial σ K` to the fixed coordinate subspace `{x | g • x = x}` of a
diagonal action `g : σ → K`, sending `X i` to `X ⟨i, h⟩` when `h : g i = 1` and to `0` otherwise. -/
noncomputable def fixedLocusRestrict [CommSemiring K] (g : σ → K) (f : MvPolynomial σ K) :
    MvPolynomial {i : σ // g i = 1} K := by
  classical exact aeval (fun i ↦ if h : g i = 1 then X ⟨i, h⟩ else 0) f

/-- Definitional expansion of `MvPolynomial.fixedLocusRestrict`. -/
theorem fixedLocusRestrict_def [CommSemiring K] (g : σ → K) [DecidablePred fun i ↦ g i = 1]
    (f : MvPolynomial σ K) :
    fixedLocusRestrict g f = aeval (fun i ↦ if h : g i = 1 then X ⟨i, h⟩ else 0) f := by
  unfold fixedLocusRestrict; congr 1; refine algHom_ext fun i ↦ ?_; simp only [aeval_X]
  split_ifs <;> rfl

@[simp, grind =] theorem fixedLocusRestrict_C [CommSemiring K] (g : σ → K) (a : K) :
    fixedLocusRestrict g (C a) = C a := by classical simp [fixedLocusRestrict_def]

@[simp] theorem fixedLocusRestrict_zero [CommSemiring K] (g : σ → K) :
    fixedLocusRestrict g (0 : MvPolynomial σ K) = 0 := by classical simp [fixedLocusRestrict_def]

@[simp] theorem fixedLocusRestrict_one [CommSemiring K] (g : σ → K) :
    fixedLocusRestrict g (1 : MvPolynomial σ K) = 1 := by classical simp [fixedLocusRestrict_def]

@[simp] theorem fixedLocusRestrict_add [CommSemiring K] (g : σ → K) (p q : MvPolynomial σ K) :
    fixedLocusRestrict g (p + q) = fixedLocusRestrict g p + fixedLocusRestrict g q := by
  classical simp [fixedLocusRestrict_def]

@[simp] theorem fixedLocusRestrict_mul [CommSemiring K] (g : σ → K) (p q : MvPolynomial σ K) :
    fixedLocusRestrict g (p * q) = fixedLocusRestrict g p * fixedLocusRestrict g q := by
  classical simp [fixedLocusRestrict_def]

@[simp, grind =] theorem fixedLocusRestrict_X_of_eq_one [CommSemiring K] {g : σ → K} {i : σ}
    (hi : g i = 1) : fixedLocusRestrict g (X i : MvPolynomial σ K) = X ⟨i, hi⟩ := by
  classical simp [fixedLocusRestrict_def, hi]

@[simp, grind =] theorem fixedLocusRestrict_X_of_ne_one [CommSemiring K] {g : σ → K} {i : σ}
    (hi : g i ≠ 1) : fixedLocusRestrict g (X i : MvPolynomial σ K) = 0 := by
  classical simp [fixedLocusRestrict_def, hi]

@[simp, grind =] theorem eval_fixedLocusRestrict [CommSemiring K] (g : σ → K)
    (f : MvPolynomial σ K) (y : {i : σ // g i = 1} → K) :
    eval y (fixedLocusRestrict g f) = eval (Function.extend Subtype.val y 0) f := by
  classical
  rw [fixedLocusRestrict_def]
  have h := AlgHom.congr_fun
    (comp_aeval (fun i ↦ if h : g i = 1 then (X ⟨i, h⟩ : MvPolynomial _ K) else 0) (aeval y)) f
  simp only [AlgHom.comp_apply, aeval_eq_eval] at h
  rw [h]; congr 2; refine _root_.funext fun i ↦ ?_
  by_cases hi : g i = 1
  · simp only [hi, ↓reduceDIte, eval_X]
    exact (Subtype.val_injective.extend_apply y (0 : σ → K) ⟨i, hi⟩).symm
  · simp only [hi, ↓reduceDIte, map_zero]
    exact (Function.extend_apply' y (0 : σ → K) i fun ⟨⟨_, hj⟩, heq⟩ ↦ hi (heq ▸ hj)).symm

@[simp, grind =] theorem pderiv_fixedLocusRestrict [CommSemiring K] (g : σ → K)
    (f : MvPolynomial σ K) (j : {i : σ // g i = 1}) :
    pderiv j (fixedLocusRestrict g f) = fixedLocusRestrict g (pderiv j.val f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp [ihp, ihq]
  | mul_X p k ih =>
    rw [fixedLocusRestrict_mul, pderiv_mul, pderiv_mul, fixedLocusRestrict_add,
      fixedLocusRestrict_mul, fixedLocusRestrict_mul, ih]
    by_cases hk : g k = 1
    · rw [fixedLocusRestrict_X_of_eq_one hk, pderiv_X, pderiv_X]
      by_cases hjk : j.val = k
      · have hjk' : j = ⟨k, hk⟩ := Subtype.ext hjk; subst hjk'; simp
      · have hjk' : (⟨k, hk⟩ : {i // g i = 1}) ≠ j := fun h ↦ hjk (congrArg Subtype.val h.symm)
        simp [Pi.single_eq_of_ne (Ne.symm hjk), Pi.single_eq_of_ne hjk']
    · have hjk : k ≠ j.val := fun h ↦ hk (h ▸ j.property)
      rw [fixedLocusRestrict_X_of_ne_one hk, pderiv_X, Pi.single_eq_of_ne hjk]; simp

/-- **Ebeling--Takahashi fixed-locus non-degeneracy preservation**: over a field `K`, if a diagonal
action `g : σ → K` with `∀ i, g i ≠ 0` leaves `f` invariant (`rescale g f = f`), then
`IsNonDegenerateAtOrigin f` implies `IsNonDegenerateAtOrigin (fixedLocusRestrict g f)`. -/
theorem IsNonDegenerateAtOrigin.fixedLocusRestrict [Field K] {f : MvPolynomial σ K} {g : σ → K}
    (hf : f.IsNonDegenerateAtOrigin) (hg : ∀ i, g i ≠ 0) (hfix : rescale g f = f) :
    (MvPolynomial.fixedLocusRestrict g f).IsNonDegenerateAtOrigin := by
  intro y; refine ⟨fun hy ↦ ?_, fun hy0 j ↦ ?_⟩
  · let x : σ → K := Function.extend Subtype.val y 0
    have hgx : (fun i ↦ g i * x i) = x := _root_.funext fun i ↦ by
      by_cases hi : g i = 1
      · rw [hi, one_mul]
      · have hx0 : x i = 0 :=
          Function.extend_apply' y (0 : σ → K) i fun ⟨⟨_, hj⟩, heq⟩ ↦ hi (heq ▸ hj)
        rw [hx0, mul_zero]
    have hx_crit : ∀ j : σ, eval x (pderiv j f) = 0 := fun j ↦ by
      by_cases hj : g j = 1
      · have hyj := hy ⟨j, hj⟩; rwa [pderiv_fixedLocusRestrict, eval_fixedLocusRestrict] at hyj
      · have hp := pderiv_rescale g j f; rw [hfix] at hp
        have hres : rescale g (pderiv j f) = C (g j)⁻¹ * pderiv j f := by
          nth_rw 2 [hp]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hg j), map_one, one_mul]
        have hev : eval x (rescale g (pderiv j f)) = (g j)⁻¹ * eval x (pderiv j f) := by
          rw [hres, map_mul, eval_C]
        have haev : eval x (rescale g (pderiv j f)) = eval x (pderiv j f) := by
          simpa [aeval_eq_eval, smul_eq_mul, hgx] using aeval_rescale g x (pderiv j f)
        rw [haev] at hev
        have hsub : ((g j)⁻¹ - 1) * eval x (pderiv j f) = 0 := by linear_combination -hev
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (inv_ne_one.mpr hj))
    have hx0 : x = 0 := hf.eq_zero_of_pderiv hx_crit
    exact _root_.funext fun j ↦ by
      have hj := congrFun hx0 j.val
      rwa [show x j.val = y j from Subtype.val_injective.extend_apply y (0 : σ → K) j,
        Pi.zero_apply] at hj
  · subst hy0; rw [pderiv_fixedLocusRestrict, eval_fixedLocusRestrict, extend_subtype_zero σ K]
    exact hf.eval_zero_pderiv j.val
end OriginNonDegeneracy

/-! ### 2. Hertling--Kurbel combinatorial conditions `(C1)`, `(C1)'`, `(C2)`, `(C2)'` -/

section CombinatorialConditions
variable {ι : Type*}

/-- Monomial exponent vectors in `ι →₀ ℕ` supported inside `J : Finset ι`. -/
def supportedIn (J : Finset ι) : Set (ι →₀ ℕ) := {α | ∀ i, i ∉ J → α i = 0}

/-- Definitional expansion of `MvPolynomial.supportedIn`. -/
theorem supportedIn_def (J : Finset ι) : supportedIn J = {α | ∀ i, i ∉ J → α i = 0} := by rfl

@[simp] theorem mem_supportedIn_iff {J : Finset ι} {α : ι →₀ ℕ} :
    α ∈ supportedIn J ↔ ∀ i, i ∉ J → α i = 0 := by rfl

/-- `supportedIn` is monotone with respect to subset inclusion on `Finset ι`. -/
theorem supportedIn_mono {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) : supportedIn J₁ ⊆ supportedIn J₂ :=
  fun _ hα i hi ↦ hα i fun hi₁ ↦ hi (h hi₁)

/-- Monomial exponent vectors in `ι →₀ ℕ` of weighted degree `k` with respect to `v : ι → ℕ`. -/
def weightedLattice (v : ι → ℕ) (k : ℕ) : Set (ι →₀ ℕ) := {α | Finsupp.weight v α = k}

/-- Definitional expansion of `MvPolynomial.weightedLattice`. -/
theorem weightedLattice_def (v : ι → ℕ) (k : ℕ) :
    weightedLattice v k = {α | Finsupp.weight v α = k} := by rfl

@[simp, grind =] theorem mem_weightedLattice_iff {v : ι → ℕ} {k : ℕ} {α : ι →₀ ℕ} :
    α ∈ weightedLattice v k ↔ Finsupp.weight v α = k := by rfl

/-- Downward coordinate shift `R_k = {α ∈ ℕ^ι | α + e_k ∈ R}` of `R` along `k : ι`. -/
def shiftSupport (R : Set (ι →₀ ℕ)) (k : ι) : Set (ι →₀ ℕ) := {α | α + Finsupp.single k 1 ∈ R}

/-- Definitional expansion of `MvPolynomial.shiftSupport`. -/
theorem shiftSupport_def (R : Set (ι →₀ ℕ)) (k : ι) :
    shiftSupport R k = {α | α + Finsupp.single k 1 ∈ R} := by rfl

@[simp, grind =] theorem mem_shiftSupport_iff {R : Set (ι →₀ ℕ)} {k : ι} {α : ι →₀ ℕ} :
    α ∈ shiftSupport R k ↔ α + Finsupp.single k 1 ∈ R := by rfl

/-- Hertling--Kurbel condition `(C1)` at `J : Finset ι`: either `R` meets `supportedIn J`, or there
exists `K` disjoint from `J` with `K.card = J.card` such that `shiftSupport R k` meets
`supportedIn J` for every `k ∈ K`. -/
def SatisfiesC1At (R : Set (ι →₀ ℕ)) (J : Finset ι) : Prop :=
  (∃ α ∈ R, α ∈ supportedIn J) ∨
    ∃ K : Finset ι, Disjoint K J ∧ K.card = J.card ∧
      ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J

/-- Definitional expansion of `MvPolynomial.SatisfiesC1At`. -/
theorem satisfiesC1At_def (R : Set (ι →₀ ℕ)) (J : Finset ι) :
    SatisfiesC1At R J = ((∃ α ∈ R, α ∈ supportedIn J) ∨
      ∃ K : Finset ι, Disjoint K J ∧ K.card = J.card ∧
        ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J) := by rfl

/-- Characterization of `MvPolynomial.SatisfiesC1At`. -/
theorem satisfiesC1At_iff {R : Set (ι →₀ ℕ)} {J : Finset ι} :
    SatisfiesC1At R J ↔ (∃ α ∈ R, α ∈ supportedIn J) ∨
      ∃ K : Finset ι, Disjoint K J ∧ K.card = J.card ∧
        ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J := by rfl

/-- Hertling--Kurbel combinatorial condition `(C1)`: `SatisfiesC1At R J` holds for all nonempty
`J : Finset ι`. -/
def SatisfiesC1 (R : Set (ι →₀ ℕ)) : Prop := ∀ J : Finset ι, J.Nonempty → SatisfiesC1At R J

/-- Definitional expansion of `MvPolynomial.SatisfiesC1`. -/
theorem satisfiesC1_def (R : Set (ι →₀ ℕ)) :
    SatisfiesC1 R = ∀ J : Finset ι, J.Nonempty → SatisfiesC1At R J := by rfl

/-- Characterization of `MvPolynomial.SatisfiesC1`. -/
theorem satisfiesC1_iff {R : Set (ι →₀ ℕ)} :
    SatisfiesC1 R ↔ ∀ J : Finset ι, J.Nonempty → SatisfiesC1At R J := by rfl

/-- Hertling--Kurbel half-cardinality condition `(C1)'`: `SatisfiesC1At R J` holds for all nonempty
`J : Finset ι` with `2 * J.card ≤ Fintype.card ι + 1`. -/
def SatisfiesC1Prime [Fintype ι] (R : Set (ι →₀ ℕ)) : Prop :=
  ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC1At R J

/-- Definitional expansion of `MvPolynomial.SatisfiesC1Prime`. -/
theorem satisfiesC1Prime_def [Fintype ι] (R : Set (ι →₀ ℕ)) :
    SatisfiesC1Prime R =
      ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC1At R J := by rfl

/-- Characterization of `MvPolynomial.SatisfiesC1Prime`. -/
theorem satisfiesC1Prime_iff [Fintype ι] {R : Set (ι →₀ ℕ)} :
    SatisfiesC1Prime R ↔
      ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC1At R J := by rfl

/-- Hertling--Kurbel condition `(C2)` at `J : Finset ι`: there exists `K : Finset ι` of cardinality
`J.card` such that `shiftSupport R k` meets `supportedIn J` for every `k ∈ K`. -/
def SatisfiesC2At (R : Set (ι →₀ ℕ)) (J : Finset ι) : Prop :=
  ∃ K : Finset ι, K.card = J.card ∧ ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J

/-- Definitional expansion of `MvPolynomial.SatisfiesC2At`. -/
theorem satisfiesC2At_def (R : Set (ι →₀ ℕ)) (J : Finset ι) :
    SatisfiesC2At R J =
      ∃ K : Finset ι, K.card = J.card ∧ ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J := by
  rfl

/-- Characterization of `MvPolynomial.SatisfiesC2At`. -/
theorem satisfiesC2At_iff {R : Set (ι →₀ ℕ)} {J : Finset ι} :
    SatisfiesC2At R J ↔
      ∃ K : Finset ι, K.card = J.card ∧ ∀ k ∈ K, ∃ α ∈ shiftSupport R k, α ∈ supportedIn J := by
  rfl

/-- Hertling--Kurbel combinatorial condition `(C2)`: `SatisfiesC2At R J` holds for all nonempty
`J : Finset ι`. -/
def SatisfiesC2 (R : Set (ι →₀ ℕ)) : Prop := ∀ J : Finset ι, J.Nonempty → SatisfiesC2At R J

/-- Definitional expansion of `MvPolynomial.SatisfiesC2`. -/
theorem satisfiesC2_def (R : Set (ι →₀ ℕ)) :
    SatisfiesC2 R = ∀ J : Finset ι, J.Nonempty → SatisfiesC2At R J := by rfl

/-- Characterization of `MvPolynomial.SatisfiesC2`. -/
theorem satisfiesC2_iff {R : Set (ι →₀ ℕ)} :
    SatisfiesC2 R ↔ ∀ J : Finset ι, J.Nonempty → SatisfiesC2At R J := by rfl

/-- Hertling--Kurbel half-cardinality condition `(C2)'`: `SatisfiesC2At R J` holds for all nonempty
`J : Finset ι` with `2 * J.card ≤ Fintype.card ι + 1`. -/
def SatisfiesC2Prime [Fintype ι] (R : Set (ι →₀ ℕ)) : Prop :=
  ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC2At R J

/-- Definitional expansion of `MvPolynomial.SatisfiesC2Prime`. -/
theorem satisfiesC2Prime_def [Fintype ι] (R : Set (ι →₀ ℕ)) :
    SatisfiesC2Prime R =
      ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC2At R J := by rfl

/-- Characterization of `MvPolynomial.SatisfiesC2Prime`. -/
theorem satisfiesC2Prime_iff [Fintype ι] {R : Set (ι →₀ ℕ)} :
    SatisfiesC2Prime R ↔
      ∀ J : Finset ι, J.Nonempty → 2 * J.card ≤ Fintype.card ι + 1 → SatisfiesC2At R J := by rfl

/-- `SatisfiesC2At R J` unconditionally implies `SatisfiesC1At R J` by splitting on `Disjoint K J`.
-/
theorem SatisfiesC2At.satisfiesC1At {R : Set (ι →₀ ℕ)} {J : Finset ι} (h : SatisfiesC2At R J) :
    SatisfiesC1At R J := by
  classical
  obtain ⟨K, hcard, hK⟩ := h
  by_cases hdisj : Disjoint K J
  · exact Or.inr ⟨K, hdisj, hcard, hK⟩
  · obtain ⟨k, hkK, hkJ⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨α, hα_shift, hα_supp⟩ := hK k hkK
    refine Or.inl ⟨α + Finsupp.single k 1, hα_shift, fun i hi ↦ ?_⟩
    simp [hα_supp i hi, Finsupp.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hkJ))]

/-- Equivalence of `SatisfiesC1` and `SatisfiesC1Prime` over any finite index set `ι`. -/
theorem satisfiesC1_iff_satisfiesC1Prime [Fintype ι] {R : Set (ι →₀ ℕ)} :
    SatisfiesC1 R ↔ SatisfiesC1Prime R := by
  classical
  refine ⟨fun h J hJ _ ↦ h J hJ, fun h J hJ ↦ ?_⟩
  by_cases hle : 2 * J.card ≤ Fintype.card ι + 1
  · exact h J hJ hle
  · push Not at hle
    set m := (Fintype.card ι + 1) / 2
    have hJ_le_N : J.card ≤ Fintype.card ι := J.card_le_univ
    obtain ⟨J₁, hJ₁_sub, hJ₁_card⟩ := Finset.exists_subset_card_eq (by omega : m ≤ J.card)
    rcases h J₁ (Finset.card_pos.mp (by omega)) (by omega) with
      ⟨α, hαR, hα⟩ | ⟨K₁, _, hK₁_card, hK₁⟩
    · exact Or.inl ⟨α, hαR, supportedIn_mono hJ₁_sub hα⟩
    · have hu : (J ∪ K₁).card ≤ Fintype.card ι := (J ∪ K₁).card_le_univ
      have hiu := Finset.card_union_add_card_inter J K₁
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (J ∩ K₁).card)
      obtain ⟨hkJ, hkK₁⟩ := Finset.mem_inter.mp hk
      obtain ⟨α, hα_shift, hα_supp⟩ := hK₁ k hkK₁
      refine Or.inl ⟨α + Finsupp.single k 1, hα_shift, fun i hi ↦ ?_⟩
      simp [supportedIn_mono hJ₁_sub hα_supp i hi,
        Finsupp.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hkJ))]

private lemma satisfiesC2_of_satisfiesC1 [Finite ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 R) :
    SatisfiesC2 R := by
  classical
  have := Fintype.ofFinite ι
  intro J hJ
  let K_max : Finset ι := Finset.univ.filter fun k ↦ ∃ α ∈ shiftSupport R k, α ∈ supportedIn J
  let J_bad : Finset ι := J \ K_max
  suffices hcard_le : J.card ≤ K_max.card by
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hcard_le
    exact ⟨K, hK_card, fun k hk ↦ (Finset.mem_filter.mp (hK_sub hk)).2⟩
  have hput_in_Kmax : ∀ (β : ι →₀ ℕ), β ∈ R → β ∈ supportedIn J → ∀ j, β j ≠ 0 → j ∈ K_max :=
    fun β hβR hβJ j hj ↦ by
      have hle : Finsupp.single j 1 ≤ β := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [Ne.symm hij]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, β - Finsupp.single j 1, ?_, fun i hi ↦ ?_⟩
      · rw [mem_shiftSupport_iff, tsub_add_cancel_of_le hle]; exact hβR
      · simp [hβJ i hi]
  by_cases hbad : J_bad.Nonempty
  · have hno_in : ¬ ∃ β ∈ R, β ∈ supportedIn J_bad := by
      rintro ⟨β, hβR, hβ_supp⟩; obtain ⟨j₀, _⟩ := hbad
      have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (hv j₀)
      have hβ_ne : β ≠ 0 := fun h0 ↦ by have hw := hR β hβR; rw [h0, map_zero] at hw; omega
      obtain ⟨j, hj_ne⟩ : ∃ j, β j ≠ 0 := by by_contra h; push Not at h; exact hβ_ne (Finsupp.ext h)
      have hj_bad : j ∈ J_bad := by by_contra hj_not; exact hj_ne (hβ_supp j hj_not)
      exact (Finset.mem_sdiff.mp hj_bad).2
        (hput_in_Kmax β hβR (supportedIn_mono Finset.sdiff_subset hβ_supp) j hj_ne)
    rcases hC1 J_bad hbad with h_in | ⟨K_bad, _, hK_card, hK_bad⟩
    · exact (hno_in h_in).elim
    · have hK_sub_max : K_bad ⊆ K_max := fun k hk ↦ by
        obtain ⟨α, hα_shift, hα_supp⟩ := hK_bad k hk
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, α, hα_shift, supportedIn_mono Finset.sdiff_subset hα_supp⟩
      have hK_disj_J : Disjoint K_bad J := Finset.disjoint_left.mpr fun k hkK hkJ ↦ by
        obtain ⟨α, hα_shift, hα_supp⟩ := hK_bad k hkK
        have hw : Finsupp.weight v (α + Finsupp.single k 1) = d := hR _ hα_shift
        rw [map_add, Finsupp.weight_single, one_smul] at hw; have hvk := hv k
        have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hw; omega
        obtain ⟨j, hj_ne⟩ : ∃ j, α j ≠ 0 := by
          by_contra h; push Not at h; exact hα_ne (Finsupp.ext h)
        have hj_bad : j ∈ J_bad := by by_contra hj_not; exact hj_ne (hα_supp j hj_not)
        let β : ι →₀ ℕ := α + Finsupp.single k 1
        have hβJ : β ∈ supportedIn J := fun i hi ↦ by
          simp [β, supportedIn_mono Finset.sdiff_subset hα_supp i hi,
            Finsupp.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hkJ))]
        have hβj : β j ≠ 0 := by rw [add_apply]; omega
        exact (Finset.mem_sdiff.mp hj_bad).2 (hput_in_Kmax β hα_shift hβJ j hβj)
      have hdisj_inter : Disjoint (J ∩ K_max) K_bad :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left hK_disj_J.symm
      have hunion_sub : (J ∩ K_max) ∪ K_bad ⊆ K_max :=
        Finset.union_subset Finset.inter_subset_right hK_sub_max
      have h1 := Finset.card_le_card hunion_sub
      rwa [Finset.card_union_of_disjoint hdisj_inter, hK_card,
        show J_bad = J \ K_max from rfl, Finset.card_inter_add_card_sdiff] at h1
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hbad
    exact Finset.card_le_card hbad

/-- **Hertling--Kurbel four-way combinatorial equivalence**: for weights `v : ι → ℕ` strictly
bounded by `d` and `R ⊆ weightedLattice v d`, the conditions `SatisfiesC1 R`, `SatisfiesC1Prime R`,
`SatisfiesC2 R`, and `SatisfiesC2Prime R` are pairwise equivalent. -/
theorem tfae_combinatorialConditions [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    List.TFAE [SatisfiesC1 R, SatisfiesC1Prime R, SatisfiesC2 R, SatisfiesC2Prime R] := by
  tfae_have 1 → 3 := satisfiesC2_of_satisfiesC1 hv hR
  tfae_have 3 → 4 := fun h J hJ _ ↦ h J hJ
  tfae_have 4 → 2 := fun h J hJ hle ↦ (h J hJ hle).satisfiesC1At
  tfae_have 2 → 1 := satisfiesC1_iff_satisfiesC1Prime.mpr
  tfae_finish

/-- Equivalence of `SatisfiesC1` and `SatisfiesC2` for degree-`d` weighted exponent sets. -/
theorem satisfiesC1_iff_satisfiesC2 [Finite ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    SatisfiesC1 R ↔ SatisfiesC2 R :=
  ⟨satisfiesC2_of_satisfiesC1 hv hR, fun h J hJ ↦ (h J hJ).satisfiesC1At⟩

/-- Equivalence of `SatisfiesC1` and `SatisfiesC2Prime` for degree-`d` weighted exponent sets. -/
theorem satisfiesC1_iff_satisfiesC2Prime [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    SatisfiesC1 R ↔ SatisfiesC2Prime R := (tfae_combinatorialConditions hv hR).out 1 4

/-- Equivalence of `SatisfiesC1Prime` and `SatisfiesC2` for degree-`d` weighted exponent sets. -/
theorem satisfiesC1Prime_iff_satisfiesC2 [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    SatisfiesC1Prime R ↔ SatisfiesC2 R := (tfae_combinatorialConditions hv hR).out 2 3

/-- Equivalence of `SatisfiesC1Prime` and `SatisfiesC2Prime` for degree-`d` weighted exponent sets.
-/
theorem satisfiesC1Prime_iff_satisfiesC2Prime [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    SatisfiesC1Prime R ↔ SatisfiesC2Prime R := (tfae_combinatorialConditions hv hR).out 2 4

/-- Equivalence of `SatisfiesC2` and `SatisfiesC2Prime` for degree-`d` weighted exponent sets. -/
theorem satisfiesC2_iff_satisfiesC2Prime [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    SatisfiesC2 R ↔ SatisfiesC2Prime R := (tfae_combinatorialConditions hv hR).out 3 4
end CombinatorialConditions

/-! ### 3. Necessity of combinatorial condition `(C1)` -/

section NecessityOfC1
variable {ι K : Type*} [Finite ι] [Field K] [IsAlgClosed K]

/-- **Necessity of `(C1)` for origin non-degeneracy**: over an algebraically closed
field `K`, if `f : MvPolynomial ι K` satisfies `IsNonDegenerateAtOrigin`, then its monomial
support `(f.support : Set (ι →₀ ℕ))` satisfies `SatisfiesC1`. -/
theorem satisfiesC1_of_isNonDegenerateAtOrigin {f : MvPolynomial ι K}
    (hf_nd : f.IsNonDegenerateAtOrigin) : SatisfiesC1 (f.support : Set (ι →₀ ℕ)) := by
  classical
  have := Fintype.ofFinite ι
  intro J hJ; by_contra hfail
  rw [satisfiesC1At_iff, not_or] at hfail; obtain ⟨hno_in, hno_out⟩ := hfail
  let K_J : Finset ι := (Finset.univ \ J).filter fun k ↦
    ∃ α ∈ shiftSupport (f.support : Set (ι →₀ ℕ)) k, α ∈ supportedIn J
  have hKJ_lt : K_J.card < J.card := by
    by_contra hge; push Not at hge
    obtain ⟨K₀, hK₀_sub, hK₀_card⟩ := Finset.exists_subset_card_eq hge
    exact hno_out ⟨K₀, Finset.disjoint_left.mpr fun k hkK₀ hkJ ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hK₀_sub hkK₀)).1).2 hkJ, hK₀_card,
      fun k hk ↦ (Finset.mem_filter.mp (hK₀_sub hk)).2⟩
  let restrictJ : MvPolynomial ι K →ₐ[K] MvPolynomial J K :=
    aeval fun i ↦ if hi : i ∈ J then X ⟨i, hi⟩ else 0
  have heval_restrictJ : ∀ (p : MvPolynomial ι K) (y : J → K),
      eval y (restrictJ p) = eval (Function.extend Subtype.val y 0) p := fun p y ↦ by
    have h := AlgHom.congr_fun
      (comp_aeval (fun i ↦ if hi : i ∈ J then (X ⟨i, hi⟩ : MvPolynomial J K) else 0) (aeval y)) p
    simp only [AlgHom.comp_apply, aeval_eq_eval] at h
    rw [show restrictJ p = _ from rfl, h]; congr 2; refine _root_.funext fun i ↦ ?_
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceDIte, eval_X]
      exact (Subtype.val_injective.extend_apply y (0 : ι → K) ⟨i, hi⟩).symm
    · simp only [hi, ↓reduceDIte, map_zero]
      exact (Function.extend_apply' y (0 : ι → K) i fun ⟨⟨_, hj⟩, heq⟩ ↦ hi (heq ▸ hj)).symm
  have hpderiv_zero_outside : ∀ k : ι, k ∉ K_J → restrictJ (pderiv k f) = 0 := fun k hk_not ↦ by
    rw [(pderiv k f).as_sum, map_sum]; refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hcoeff : (pderiv k f).coeff α ≠ 0 := mem_support_iff.mp hα
    rw [coeff_pderiv] at hcoeff
    have hmem_supp : α + Finsupp.single k 1 ∈ f.support :=
      mem_support_iff.mpr fun hc ↦ hcoeff (by simp [hc])
    have hnot_in_J : α ∉ supportedIn J := fun hαJ ↦ by
      by_cases hkJ : k ∈ J
      · refine hno_in ⟨α + Finsupp.single k 1, hmem_supp, fun i hi ↦ ?_⟩
        simp [hαJ i hi, Finsupp.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hkJ))]
      · exact hk_not (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkJ⟩, α, hmem_supp, hαJ⟩)
    rw [mem_supportedIn_iff] at hnot_in_J; push Not at hnot_in_J
    obtain ⟨i, hi_notJ, hαi⟩ := hnot_in_J
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hαi), mul_zero]
    simp [restrictJ, hi_notJ, zero_pow hαi]
  let S : Finset (MvPolynomial J K) := K_J.image fun k ↦ restrictJ (pderiv k f)
  let I : Ideal (MvPolynomial J K) := Ideal.span (S : Set (MvPolynomial J K))
  let m₀ : Ideal (MvPolynomial J K) := vanishingIdeal K {(0 : J → K)}
  have hI_le_m₀ : I ≤ m₀ := by
    rw [Ideal.span_le]; intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval, heval_restrictJ,
      extend_subtype_zero ι K]
    exact hf_nd.eval_zero_pderiv k
  obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le hI_le_m₀
  have hP_prime : P.IsPrime := hP_min.1.1
  have hP_ht : P.height ≤ (K_J.card : ℕ∞) := by
    refine (I.height_le_spanRank_toENat_of_mem_minimalPrimes P hP_min).trans ?_
    rw [I.spanRank_toENat_eq_iInf_finset_card]
    exact (iInf_le _ ⟨S, rfl⟩).trans (Nat.cast_le.mpr Finset.card_image_le)
  have hm₀_ht : m₀.height = (J.card : ℕ∞) := by
    let _ : Field (MvPolynomial J K ⧸ m₀) := Ideal.Quotient.field m₀
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K m₀
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      add_zero, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card,
      Fintype.card_coe] at hsum
    exact WithBot.coe_injective hsum
  have hP_ne_m₀ : P ≠ m₀ := fun heq ↦
    not_lt_of_ge (Nat.cast_le.mp (hm₀_ht ▸ heq ▸ hP_ht)) hKJ_lt
  obtain ⟨y, hyP, hy_ne⟩ : ∃ y ∈ zeroLocus K P, y ≠ (0 : J → K) := by
    by_contra hall; push Not at hall
    have hm₀_le_P : m₀ ≤ P := by
      have hv := vanishingIdeal_anti_mono (k := K)
        (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
      rwa [IsPrime.vanishingIdeal_zeroLocus P] at hv
    exact hP_ne_m₀ (le_antisymm hP_le hm₀_le_P)
  have hyI : y ∈ zeroLocus K I := zeroLocus_anti_mono hP_min.1.2 hyP
  have hx_crit : ∀ k : ι, eval (Function.extend Subtype.val y 0) (pderiv k f) = 0 := fun k ↦ by
    rw [← heval_restrictJ]
    by_cases hk : k ∈ K_J
    · simpa [aeval_eq_eval] using hyI _ (Ideal.subset_span (Finset.mem_image_of_mem _ hk))
    · rw [hpderiv_zero_outside k hk, map_zero]
  have hx0 : Function.extend Subtype.val y 0 = 0 := hf_nd.eq_zero_of_pderiv hx_crit
  exact hy_ne (_root_.funext fun j ↦ by
    have hj := congrFun hx0 j.val
    rwa [Subtype.val_injective.extend_apply y (0 : ι → K) j, Pi.zero_apply] at hj)

/-- Over an algebraically closed field, if `f` is weighted homogeneous of degree `d` with
`∀ i, v i < d` and non-degenerate at the origin, then `(f.support : Set (ι →₀ ℕ))` satisfies
`SatisfiesC2`. -/
theorem satisfiesC2_of_isNonDegenerateAtOrigin {v : ι → ℕ} {d : ℕ} {f : MvPolynomial ι K}
    (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) : SatisfiesC2 (f.support : Set (ι →₀ ℕ)) :=
  (satisfiesC1_iff_satisfiesC2 hv_lt fun _ hα ↦ hf_wh (mem_support_iff.mp hα)).mp
    (satisfiesC1_of_isNonDegenerateAtOrigin hf_nd)
end NecessityOfC1

/-! ### 4. Sufficiency of `(C1)` via polynomial-image dimension -/

section SufficiencyOfC1

/-- The polynomial `∑ α : R, monomial α.1 (c α)` formed from a finite exponent set
`R : Finset (ι →₀ ℕ)` and a coefficient vector `c : R → K`. -/
noncomputable def polyOfCoeff {ι K : Type*} [CommSemiring K] (R : Finset (ι →₀ ℕ)) (c : R → K) :
    MvPolynomial ι K := ∑ α : R, monomial α.val (c α)

/-- Definitional expansion of `MvPolynomial.polyOfCoeff`. -/
theorem polyOfCoeff_def {ι K : Type*} [CommSemiring K] (R : Finset (ι →₀ ℕ)) (c : R → K) :
    polyOfCoeff R c = ∑ α : R, monomial α.val (c α) := by rfl

@[simp, grind =] theorem coeff_polyOfCoeff {ι K : Type*} [CommSemiring K] [DecidableEq ι]
    (R : Finset (ι →₀ ℕ)) (c : R → K) (β : ι →₀ ℕ) :
    (polyOfCoeff R c).coeff β = if h : β ∈ R then c ⟨β, h⟩ else 0 := by
  rw [polyOfCoeff_def, coeff_sum]
  by_cases h : β ∈ R
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · rintro ⟨α, hα⟩ _ hne
      rw [coeff_monomial]; dsimp only
      exact ite_eq_right_iff.mpr fun (heq : β = α) ↦ (hne (Subtype.ext heq.symm)).elim
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ⟨α, hα⟩ _ ↦ ?_
    rw [coeff_monomial]; dsimp only
    exact ite_eq_right_iff.mpr fun (heq : β = α) ↦ (h (heq.symm ▸ hα)).elim

/-- Every monomial in the support of `polyOfCoeff R c` belongs to `R`. -/
theorem support_polyOfCoeff_subset {ι K : Type*} [CommSemiring K] (R : Finset (ι →₀ ℕ))
    (c : R → K) : (polyOfCoeff R c).support ⊆ R := by
  classical
  intro β hβ; rw [mem_support_iff, coeff_polyOfCoeff] at hβ; by_contra hnot; simp [hnot] at hβ

/-- When `c α ≠ 0` for every `α : R`, the support of `polyOfCoeff R c` equals `R`. -/
theorem support_polyOfCoeff_eq_of_forall_ne_zero {ι K : Type*} [CommSemiring K]
    {R : Finset (ι →₀ ℕ)} {c : R → K} (hc : ∀ α, c α ≠ 0) :
    (polyOfCoeff R c).support = R := by
  classical
  ext β; rw [mem_support_iff, coeff_polyOfCoeff]; by_cases h : β ∈ R <;> simp [h, hc]

/-- If every `α ∈ R` has weight `d`, then `polyOfCoeff R c` is weighted homogeneous of degree `d`.
-/
theorem isWeightedHomogeneous_polyOfCoeff {ι K : Type*} [CommSemiring K] {v : ι → ℕ} {d : ℕ}
    {R : Finset (ι →₀ ℕ)} (hR : ∀ α ∈ R, Finsupp.weight v α = d) (c : R → K) :
    (polyOfCoeff R c).IsWeightedHomogeneous v d :=
  IsWeightedHomogeneous.sum _ _ _ fun α _ ↦ isWeightedHomogeneous_monomial v α.val (c α)
      (hR α.val α.property)

/-- Any degree-`d` weighted exponent set `R` satisfying `SatisfiesC1` with `∀ i, v i < d` forces
strict positivity `0 < v i` on every variable weight. -/
theorem weight_pos_of_satisfiesC1 {ι : Type*} {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv_lt : ∀ i, v i < d) (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 R) (i : ι) :
    0 < v i := by
  classical
  have hsingle_wt : ∀ α : ι →₀ ℕ, α ∈ supportedIn ({i} : Finset ι) →
      Finsupp.weight v α = α i * v i := fun α hα ↦ by
    have heq : α = Finsupp.single i (α i) := Finsupp.ext fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hα j (Finset.notMem_singleton.mpr hij), Finsupp.single_eq_of_ne hij]
    conv_lhs => rw [heq]
    rw [Finsupp.weight_single, smul_eq_mul]
  rcases hC1 {i} (Finset.singleton_nonempty i) with ⟨α, hαR, hα⟩ | ⟨K_set, _, hK_card, hK⟩
  · have hw := hR α hαR; rw [hsingle_wt α hα] at hw; have hlt := hv_lt i
    by_contra h0; have hv0 : v i = 0 := by omega
    rw [hv0, mul_zero] at hw; omega
  · obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hK_card]; simp)
    obtain ⟨α, hα_shift, hα⟩ := hK k hk; have hw := hR _ hα_shift
    rw [map_add, hsingle_wt α hα, Finsupp.weight_single, one_smul] at hw; have hlt := hv_lt k
    by_contra h0; have hv0 : v i = 0 := by omega
    rw [hv0, mul_zero, zero_add] at hw; omega

section JacobianRankHelper

private lemma sum_weight_supportedIn {ι : Type*} {v : ι → ℕ} {J : Finset ι} {γ : ι →₀ ℕ}
    (hγ : γ ∈ supportedIn J) : ∑ j : J, γ j.val * v j.val = Finsupp.weight v γ := by
  classical
  rw [Finset.sum_coe_sort J (fun j ↦ γ j * v j), Finsupp.weight_apply, Finsupp.sum]
  refine (Finset.sum_subset (fun i hi ↦ ?_) (fun j _ hj ↦ ?_)).symm
  · by_contra hiJ; exact Finsupp.mem_support_iff.mp hi (hγ i hiJ)
  · rw [Finsupp.notMem_support_iff.mp hj]; exact zero_mul (v j)

private lemma exists_eval_ne_zero_of_ne_zero {σ K : Type*} [Field K] [Infinite K]
    {p : MvPolynomial σ K} (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra hall; push Not at hall
  exact hp (MvPolynomial.funext fun x ↦ by simpa using hall x)

private noncomputable def critMatrixOn {ι K : Type*} [Field K] (R : Finset (ι →₀ ℕ))
    (J : Finset ι) : Matrix ι R K := by
  classical
  exact Matrix.of fun k α ↦
    if α.val k ≠ 0 ∧ α.val - Finsupp.single k 1 ∈ supportedIn J then (α.val k : K) else 0

private lemma critMatrixOn_apply {ι K : Type*} [Field K] (R : Finset (ι →₀ ℕ)) (J : Finset ι)
    [DecidablePred fun γ : ι →₀ ℕ ↦ γ ∈ supportedIn J] (k : ι) (α : R) :
    critMatrixOn (K := K) R J k α =
      if α.val k ≠ 0 ∧ α.val - Finsupp.single k 1 ∈ supportedIn J then (α.val k : K) else 0 := by
  unfold critMatrixOn; simp only [Matrix.of_apply]; split_ifs <;> rfl

private lemma critMatrixOn_eq_zero_of_mem_of_notMem {ι K : Type*} [Field K]
    {R : Finset (ι →₀ ℕ)} {J : Finset ι} {k : ι} (hk : k ∈ J) {α : R}
    (hα : α.val ∉ supportedIn J) : critMatrixOn (K := K) R J k α = 0 := by
  classical
  rw [critMatrixOn_apply]; split_ifs with h
  · exfalso; refine hα fun i hi ↦ ?_
    simpa [Finsupp.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hk))] using h.2 i hi
  · rfl

private lemma critMatrixOn_eq_cast_of_mem {ι K : Type*} [Field K] [DecidableEq ι]
    {R : Finset (ι →₀ ℕ)} {J : Finset ι} {k : ι} {α : R} (hα : α.val ∈ supportedIn J) :
    critMatrixOn (K := K) R J k α = if k ∈ J then (α.val k : K) else 0 := by
  classical
  rw [critMatrixOn_apply]
  by_cases hk : k ∈ J
  · simp only [hk, ↓reduceIte]
    by_cases hαk : α.val k = 0
    · simp [hαk]
    · simp [hαk, show α.val - Finsupp.single k 1 ∈ supportedIn J from fun i hi ↦ by simp [hα i hi]]
  · simp [hk, hα k hk]

private lemma eval_pderiv_monomial_on_support {ι K : Type*} [Field K] [DecidableEq ι]
    {R : Finset (ι →₀ ℕ)} {J : Finset ι} {x : ι → K} (hx : ∀ i, x i ≠ 0 ↔ i ∈ J) (k : ι)
    (α : R) :
    eval x (pderiv k (monomial α.val (1 : K))) =
      (if k ∈ J then (x k)⁻¹ else 1) *
        (critMatrixOn (K := K) R J k α * ∏ j ∈ J, x j ^ α.val j) := by
  classical
  rw [pderiv_monomial, one_mul]
  by_cases hαk : α.val k = 0
  · have hM0 : critMatrixOn (K := K) R J k α = 0 := by rw [critMatrixOn_apply]; simp [hαk]
    simp [hαk, hM0]
  · set γ := α.val - Finsupp.single k 1
    have hle : Finsupp.single k 1 ≤ α.val := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp; omega
      · simp [Ne.symm hik]
    have hαγ : α.val = γ + Finsupp.single k 1 := (tsub_add_cancel_of_le hle).symm
    by_cases hγ : γ ∈ supportedIn J
    · have hM : critMatrixOn (K := K) R J k α = (α.val k : K) := by
        rw [critMatrixOn_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hαk, hγ⟩).elim]
      rw [hM, eval_monomial]
      have hprod_γ : (γ.prod fun i e ↦ x i ^ e) = ∏ j ∈ J, x j ^ γ j := by
        rw [Finsupp.prod]
        refine Finset.prod_subset (fun i hi ↦ ?_) (fun j _ hj ↦ ?_)
        · by_contra hiJ; exact Finsupp.mem_support_iff.mp hi (hγ i hiJ)
        · rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
      rw [hprod_γ]
      by_cases hkJ : k ∈ J
      · simp only [hkJ, ↓reduceIte]
        have hxk : x k ≠ 0 := (hx k).mpr hkJ
        have hprod_α : ∏ j ∈ J, x j ^ α.val j = x k * ∏ j ∈ J, x j ^ γ j := by
          rw [← Finset.mul_prod_erase J _ hkJ, ← Finset.mul_prod_erase J (fun j ↦ x j ^ γ j) hkJ]
          have hk_pow : x k ^ α.val k = x k * x k ^ γ k := by
            rw [hαγ]; simp [pow_add, pow_one, mul_comm]
          rw [hk_pow, mul_assoc]; congr 2; refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [hαγ]; simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hprod_α]; field_simp [hxk]
      · simp only [hkJ, ↓reduceIte, one_mul]; congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hαγ]; simp [Finsupp.single_eq_of_ne (fun heq : j = k ↦ hkJ (heq ▸ hj))]
    · have hM0 : critMatrixOn (K := K) R J k α = 0 := by
        rw [critMatrixOn_apply, ite_eq_right_iff.mpr fun h ↦ (hγ h.2).elim]
      rw [hM0, zero_mul, mul_zero, eval_monomial]
      rw [mem_supportedIn_iff] at hγ; push Not at hγ; obtain ⟨i, hi_notJ, hγi⟩ := hγ
      have hxi : x i = 0 := by by_contra hne; exact hi_notJ ((hx i).mp hne)
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hγi), mul_zero]
      rw [hxi, zero_pow hγi]

private lemma sum_weight_critMatrixOn_mul_cast {ι K : Type*} [Field K] {v : ι → ℕ} {d : ℕ}
    {R : Finset (ι →₀ ℕ)} (hR : ∀ α ∈ R, Finsupp.weight v α = d) {J : Finset ι} (α : R)
    (k : J) :
    (∑ j : J, (v j.val : K) * critMatrixOn (K := K) R J j.val α) * (α.val k.val : K) =
      (d : K) * critMatrixOn (K := K) R J k.val α := by
  classical
  by_cases hα : α.val ∈ supportedIn J
  · have hcast : ∀ j : J, critMatrixOn (K := K) R J j.val α = (α.val j.val : K) := fun j ↦ by
      rw [critMatrixOn_eq_cast_of_mem hα, ite_eq_left_iff.mpr fun h ↦ (h j.property).elim]
    simp_rw [hcast]; congr 1
    simpa [mul_comm] using
      congrArg (Nat.cast (R := K)) ((sum_weight_supportedIn hα).trans (hR α.val α.property))
  · have hzero : ∀ j : J, critMatrixOn (K := K) R J j.val α = 0 :=
      fun j ↦ critMatrixOn_eq_zero_of_mem_of_notMem j.property hα
    simp_rw [hzero]; simp

private lemma rank_critMatrixOn_mul_lt_of_mem {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    {v : ι → ℕ} {d : ℕ} {R : Finset (ι →₀ ℕ)} (hv_lt : ∀ i, v i < d)
    (hR : ∀ α ∈ R, Finsupp.weight v α = d) {J : Finset ι} (hJ : J.Nonempty)
    {α₀ : ι →₀ ℕ} (hα₀R : α₀ ∈ R) (hα₀J : α₀ ∈ supportedIn J) {u : R → K}
    (hu : (critMatrixOn (K := K) R J).mulVec u = 0) :
    Module.finrank K
        (LinearMap.range (critMatrixOn (K := K) R J *
          Matrix.of fun (α : R) (j : J) ↦ (α.val j.val : K) * u α).mulVecLin) <
      Module.finrank K (LinearMap.range (critMatrixOn (K := K) R J).mulVecLin) := by
  classical
  have := Fintype.ofFinite ι
  set M := critMatrixOn (K := K) R J
  set W : Matrix R J K := Matrix.of fun α j ↦ (α.val j.val : K) * u α
  obtain ⟨j₀, _⟩ := hJ
  have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (hv_lt j₀)
  let π₁ : (ι → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
  let π₂ : (ι → K) →ₗ[K] ({k : ι // k ∉ J} → K) := LinearMap.funLeft K K Subtype.val
  let Im₁ : Submodule K (J → K) := Submodule.map π₁ (LinearMap.range M.mulVecLin)
  let Im₂ : Submodule K ({k : ι // k ∉ J} → K) := Submodule.map π₂ (LinearMap.range M.mulVecLin)
  let L₁ : Submodule K (J → K) := Submodule.map π₁ (LinearMap.range (M * W).mulVecLin)
  have hMW_le_M : LinearMap.range (M * W).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨y, rfl⟩; exact ⟨W.mulVec y, by simp [Matrix.mulVec_mulVec]⟩
  have hsplit : Module.finrank K (LinearMap.range (M * W).mulVecLin) ≤
      Module.finrank K L₁ + Module.finrank K Im₂ := by
    let ψ : LinearMap.range (M * W).mulVecLin →ₗ[K] L₁ × Im₂ :=
      { toFun := fun x ↦ (⟨π₁ x.val, Submodule.mem_map_of_mem x.property⟩,
          ⟨π₂ x.val, Submodule.mem_map_of_mem (hMW_le_M x.property)⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ Subtype.ext <| _root_.funext fun i ↦ by
      by_cases hi : i ∈ J
      · exact congrFun (congrArg Subtype.val (congrArg Prod.fst hxy)) ⟨i, hi⟩
      · exact congrFun (congrArg Subtype.val (congrArg Prod.snd hxy)) ⟨i, hi⟩
    exact (LinearMap.finrank_le_finrank_of_injective hψ_inj).trans Module.finrank_prod.le
  have hM_eq : Module.finrank K (LinearMap.range M.mulVecLin) =
      Module.finrank K Im₁ + Module.finrank K Im₂ := by
    let ψ : LinearMap.range M.mulVecLin →ₗ[K] Im₁ × Im₂ :=
      { toFun := fun x ↦ (⟨π₁ x.val, Submodule.mem_map_of_mem x.property⟩,
          ⟨π₂ x.val, Submodule.mem_map_of_mem x.property⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨fun x y hxy ↦ Subtype.ext <| _root_.funext fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ J
        · exact congrFun (congrArg Subtype.val (congrArg Prod.fst hxy)) ⟨i, hi⟩
        · exact congrFun (congrArg Subtype.val (congrArg Prod.snd hxy)) ⟨i, hi⟩
      · rintro ⟨⟨_, _, ⟨a, rfl⟩, rfl⟩, ⟨_, _, ⟨b, rfl⟩, rfl⟩⟩
        let c : R → K := fun α ↦ if α.val ∈ supportedIn J then a α else b α
        refine ⟨⟨M.mulVec c, ⟨c, rfl⟩⟩, Prod.ext (Subtype.ext <| _root_.funext fun j ↦ ?_)
          (Subtype.ext <| _root_.funext fun k ↦ ?_)⟩
        · change (M.mulVec c) j.val = (M.mulVec a) j.val; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          by_cases hα : α.val ∈ supportedIn J
          · dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hα).elim]
          · rw [show M j.val α = 0 from critMatrixOn_eq_zero_of_mem_of_notMem j.property hα]; ring
        · change (M.mulVec c) k.val = (M.mulVec b) k.val; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          by_cases hα : α.val ∈ supportedIn J
          · rw [show M k.val α = if k.val ∈ J then (α.val k.val : K) else 0 from
              critMatrixOn_eq_cast_of_mem hα]; simp [k.property]
          · dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ (hα h).elim]
    rw [(LinearEquiv.ofBijective ψ hψ_bij).finrank_eq, Module.finrank_prod]
  let φ : (J → K) →ₗ[K] K :=
    { toFun := fun z ↦ ∑ j : J, (v j.val : K) * z j
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hφ_L₁ : ∀ z ∈ L₁, φ z = 0 := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    change ∑ j : J, (v j.val : K) * ((M * W).mulVec y) j.val = 0
    have hexp : (∑ j : J, (v j.val : K) * ((M * W).mulVec y) j.val) =
        ∑ k : J, y k * ∑ α : R, ((∑ j : J, (v j.val : K) * M j.val α) *
            (α.val k.val : K)) * u α := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, W, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : (∑ α : R, ((∑ j : J, (v j.val : K) * M j.val α) * (α.val k.val : K)) * u α) =
        (d : K) * (M.mulVec u) k.val := by
      simp_rw [show ∀ α : R, (∑ j : J, (v j.val : K) * M j.val α) * (α.val k.val : K) =
        (d : K) * M k.val α from fun α ↦ sum_weight_critMatrixOn_mul_cast hR α k]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have huk : (M.mulVec u) k.val = 0 := congrFun hu k.val
    rw [hinner, huk, mul_zero, mul_zero]
  let α' : R := ⟨α₀, hα₀R⟩
  let z₀ : J → K := π₁ (M.mulVec (Pi.single α' 1))
  have hz₀_mem : z₀ ∈ Im₁ := Submodule.mem_map_of_mem ⟨Pi.single α' 1, rfl⟩
  have hφ_z₀ : φ z₀ = (d : K) := by
    change ∑ j : J, (v j.val : K) * (M.mulVec (Pi.single α' 1)) j.val = (d : K)
    have hcol : ∀ j : J, (M.mulVec (Pi.single α' 1)) j.val = (α₀ j.val : K) := fun j ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single α'
        (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, mul_one, M]
      rw [critMatrixOn_eq_cast_of_mem (α := α') hα₀J]; simp [j.property, α']
    simp_rw [hcol]
    simpa [mul_comm] using
      congrArg (Nat.cast (R := K)) ((sum_weight_supportedIn hα₀J).trans (hR α₀ hα₀R))
  have hz₀_not : z₀ ∉ L₁ := fun hz₀L ↦
    (Nat.cast_ne_zero.mpr hd_pos.ne') (hφ_z₀.symm.trans (hφ_L₁ z₀ hz₀L))
  have hL₁_lt : Module.finrank K L₁ < Module.finrank K Im₁ :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (Submodule.map_mono hMW_le_M) fun heq ↦ hz₀_not (heq ▸ hz₀_mem))
  exact lt_of_le_of_lt hsplit (hM_eq.symm ▸ Nat.add_lt_add_right hL₁_lt _)

private lemma rank_critMatrixOn_mul_lt_rank {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    {v : ι → ℕ} {d : ℕ} {R : Finset (ι →₀ ℕ)} (hv_lt : ∀ i, v i < d)
    (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 (R : Set (ι →₀ ℕ)))
    {J : Finset ι} (hJ : J.Nonempty) {u : R → K}
    (hu : (critMatrixOn (K := K) R J).mulVec u = 0) :
    Module.finrank K
        (LinearMap.range (critMatrixOn (K := K) R J *
          Matrix.of fun (α : R) (j : J) ↦ (α.val j.val : K) * u α).mulVecLin) <
      Module.finrank K (LinearMap.range (critMatrixOn (K := K) R J).mulVecLin) := by
  classical
  by_cases hin : ∃ α₀ ∈ R, α₀ ∈ supportedIn J
  · obtain ⟨α₀, hα₀R, hα₀J⟩ := hin
    exact rank_critMatrixOn_mul_lt_of_mem hv_lt hR hJ hα₀R hα₀J hu
  · have := Fintype.ofFinite ι
    set M := critMatrixOn (K := K) R J
    set W : Matrix R J K := Matrix.of fun α j ↦ (α.val j.val : K) * u α
    have hv_pos : ∀ i, 0 < v i := weight_pos_of_satisfiesC1 hv_lt hR hC1
    have ⟨j₀, hj₀⟩ := hJ
    rcases hC1 J hJ with hin' | ⟨K_set, hdisj, hK_card, hK⟩
    · exact (hin hin').elim
    · let v_J : J → K := fun j ↦ (v j.val : K)
      have hvJ_ne : v_J ≠ 0 := fun h0 ↦
        (Nat.cast_ne_zero.mpr (hv_pos j₀).ne') (congrFun h0 ⟨j₀, hj₀⟩)
      have hvJ_ker : v_J ∈ LinearMap.ker (M * W).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext k
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, W, Matrix.of_apply,
          v_J, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hrw : (∑ α : R, ∑ j : J, M k α * ((α.val j.val : K) * u α) * (v j.val : K)) =
            ∑ α : R, M k α * u α * ∑ j : J, (α.val j.val : K) * (v j.val : K) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrw]
        by_cases hkJ : k ∈ J
        · refine Finset.sum_eq_zero fun α _ ↦ ?_
          have hα_not : α.val ∉ supportedIn J := fun hαJ ↦ hin ⟨α.val, α.property, hαJ⟩
          rw [show M k α = 0 from critMatrixOn_eq_zero_of_mem_of_notMem hkJ hα_not]; ring
        · have hterm : ∀ α : R, M k α * u α * (∑ j : J, (α.val j.val : K) * (v j.val : K)) =
              ((d - v k : ℕ) : K) * (M k α * u α) := fun α ↦ by
            by_cases hMkα : M k α = 0
            · simp [hMkα]
            · have hcond : α.val k ≠ 0 ∧ α.val - Finsupp.single k 1 ∈ supportedIn J := by
                by_contra hc
                exact hMkα (by
                  rw [show M k α = _ from critMatrixOn_apply R J k α,
                    ite_eq_right_iff.mpr fun h ↦ (hc h).elim])
              set γ := α.val - Finsupp.single k 1
              have hle : Finsupp.single k 1 ≤ α.val := fun i ↦ by
                by_cases hik : i = k
                · subst hik; simp; have := hcond.1; omega
                · simp [Ne.symm hik]
              have hαγ : α.val = γ + Finsupp.single k 1 := (tsub_add_cancel_of_le hle).symm
              have hw : Finsupp.weight v α.val = d := hR α.val α.property
              rw [hαγ, map_add, Finsupp.weight_single, one_smul] at hw
              have hnat : ∑ j : J, α.val j.val * v j.val = d - v k := by
                have heq_J : ∑ j : J, α.val j.val * v j.val = ∑ j : J, γ j.val * v j.val :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [hαγ]; simp [Finsupp.single_eq_of_ne (fun heq : j.val =
                        k ↦ hkJ (heq ▸ j.property))]
                rw [heq_J, sum_weight_supportedIn hcond.2]; omega
              have hcast_J : ∑ j : J, (α.val j.val : K) * (v j.val : K) = ((d - v k : ℕ) : K) := by
                simpa using congrArg (Nat.cast (R := K)) hnat
              rw [hcast_J]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          have huk : (M.mulVec u) k = 0 := congrFun hu k
          simpa [Matrix.mulVec, dotProduct] using congrArg (((d - v k : ℕ) : K) * ·) huk
      have hker_pos : 0 < Module.finrank K (LinearMap.ker (M * W).mulVecLin) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v_J, hvJ_ker⟩, fun h0 ↦ hvJ_ne (congrArg Subtype.val h0)⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (M * W).mulVecLin
      rw [Module.finrank_pi, Fintype.card_coe] at hrn
      have hMW_lt : Module.finrank K (LinearMap.range (M * W).mulVecLin) < J.card := by omega
      let ρ : LinearMap.range M.mulVecLin →ₗ[K] (K_set → K) :=
        (LinearMap.funLeft K K Subtype.val).comp (LinearMap.range M.mulVecLin).subtype
      have hρ_surj : Function.Surjective ρ := by
        rw [← LinearMap.range_eq_top, eq_top_iff]; intro z _
        have hz_eq : z = ∑ k : K_set, z k • (Pi.single k (1 : K) : K_set → K) :=
          _root_.funext fun k ↦ by
            rw [Finset.sum_apply, Finset.sum_eq_single k
              (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb.symm])
              (fun h ↦ (h (Finset.mem_univ k)).elim)]
            simp
        rw [hz_eq]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
        obtain ⟨β, hβ_shift, hβJ⟩ := hK k.val k.property
        let α_k : R := ⟨β + Finsupp.single k.val 1, hβ_shift⟩
        refine ⟨⟨M.mulVec (Pi.single α_k 1), ⟨Pi.single α_k 1, rfl⟩⟩, _root_.funext fun k' ↦ ?_⟩
        change (M.mulVec (Pi.single α_k 1)) k'.val = (Pi.single k (1 : K) : K_set → K) k'
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single α_k
          (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [Pi.single_eq_same, mul_one, M]; rw [critMatrixOn_apply]
        have hk'_notJ : k'.val ∉ J := Finset.disjoint_left.mp hdisj k'.property
        by_cases hkk' : k' = k
        · subst hkk'
          have hαk : α_k.val k'.val = 1 := by simp [α_k, hβJ k'.val hk'_notJ]
          have hsub : α_k.val - Finsupp.single k'.val 1 = β := add_tsub_cancel_right _ _
          simp [hαk, hsub, hβJ]
        · have hval_ne : k'.val ≠ k.val := fun heq ↦ hkk' (Subtype.ext heq)
          have hαk' : α_k.val k'.val = 0 := by
            simp [α_k, hβJ k'.val hk'_notJ, Finsupp.single_eq_of_ne hval_ne]
          simp [hαk', Pi.single_eq_of_ne hkk']
      have hle_rk := LinearMap.finrank_range_le ρ
      rw [LinearMap.range_eq_top.mpr hρ_surj, finrank_top, Module.finrank_pi,
        Fintype.card_coe, hK_card] at hle_rk
      exact lt_of_lt_of_le hMW_lt hle_rk

private lemma pderiv_prod_eq_zero {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (g : ι → MvPolynomial σ K) (a : σ) (hg : ∀ i ∈ s, pderiv a (g i) = 0) :
    pderiv a (∏ i ∈ s, g i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hbt ih =>
    rw [Finset.prod_insert hbt, pderiv_mul, hg b (Finset.mem_insert_self b t),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), zero_mul, mul_zero, add_zero]

private lemma mul_pderiv_prod_X_pow {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → σ) (hf : Function.Injective f) (e : ι → ℕ) (j : ι) (hj : j ∈ s) :
    X (f j) * pderiv (f j) (∏ i ∈ s, (X (f i) : MvPolynomial σ K) ^ e i) =
      C (e j : K) * ∏ i ∈ s, (X (f i) : MvPolynomial σ K) ^ e i := by
  classical
  rw [← Finset.mul_prod_erase s _ hj, pderiv_mul]
  have h0 : pderiv (f j) (∏ x ∈ s.erase j, (X (f x) : MvPolynomial σ K) ^ e x) = 0 :=
    pderiv_prod_eq_zero _ _ _ fun x hx ↦ by
      rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne (hf.ne (Finset.ne_of_mem_erase hx))]
      simp
  rw [h0, mul_zero, add_zero, ← mul_assoc]
  have hpow : X (f j) * pderiv (f j) ((X (f j) : MvPolynomial σ K) ^ e j) =
      C (e j : K) * X (f j) ^ e j := by
    cases e j with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow, pderiv_X_self]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one, add_tsub_cancel_right, map_natCast]
      rw [pow_succ']; ring
  rw [hpow, mul_assoc]

private noncomputable def critPolyMap {ι K : Type*} [Field K] (R : Finset (ι →₀ ℕ))
    (J : Finset ι) {m : ℕ} (b : Fin m → (R → K)) : R → MvPolynomial (J ⊕ Fin m) K :=
  fun α ↦ (∑ r : Fin m, C (b r α) * X (Sum.inr r)) * ∏ j : J, X (Sum.inl j) ^ α.val j.val

private lemma rank_jacobiMatrixAt_critPolyMap_lt {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    {v : ι → ℕ} {d : ℕ} (hv_lt : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)}
    (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 (R : Set (ι →₀ ℕ)))
    {J : Finset ι} (hJ : J.Nonempty) {m : ℕ} (b : Fin m → (R → K))
    (hb : ∀ r, b r ∈ LinearMap.ker (critMatrixOn (K := K) R J).mulVecLin)
    (y : J → K) (t : Fin m → K) (hy : ∀ j : J, y j ≠ 0) :
    (TauCeti.jacobiMatrixAt (critPolyMap R J b) (Sum.elim y t)).rank < Fintype.card R := by
  classical
  have := Fintype.ofFinite ι
  set M := critMatrixOn (K := K) R J
  set V : Submodule K (R → K) := LinearMap.ker M.mulVecLin
  set u : R → K := ∑ r : Fin m, t r • b r
  have hu_mem : u ∈ V := Submodule.sum_mem V fun r _ ↦ Submodule.smul_mem V (t r) (hb r)
  let s : R → K := fun α ↦ ∏ j : J, y j ^ α.val j.val
  have hs_ne : ∀ α : R, s α ≠ 0 :=
    fun α ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hy j)
  let Dinv : (R → K) ≃ₗ[K] (R → K) :=
    { toFun := fun z α ↦ (s α)⁻¹ * z α
      invFun := fun z α ↦ s α * z α
      map_add' := fun _ _ ↦ _root_.funext fun _ ↦ mul_add _ _ _
      map_smul' := fun c z ↦ _root_.funext fun α ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm]
      left_inv := fun z ↦ _root_.funext fun α ↦ by
        change s α * ((s α)⁻¹ * z α) = z α; rw [← mul_assoc, mul_inv_cancel₀ (hs_ne α), one_mul]
      right_inv := fun z ↦ _root_.funext fun α ↦ by
        change (s α)⁻¹ * (s α * z α) = z α; rw [← mul_assoc, inv_mul_cancel₀ (hs_ne α), one_mul] }
  set W : Matrix R J K := Matrix.of fun α j ↦ (α.val j.val : K) * u α
  let U : Submodule K (R → K) := V ⊔ LinearMap.range W.mulVecLin
  let Ψ := critPolyMap R J b
  have him_le : Submodule.map Dinv.toLinearMap
      (LinearMap.range (TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVecLin) ≤ U := by
    rintro _ ⟨_, ⟨v_in, rfl⟩, rfl⟩
    have hv_decomp : v_in =
        (∑ j : J, v_in (Sum.inl j) • Pi.single (Sum.inl j) (1 : K)) +
          ∑ r : Fin m, v_in (Sum.inr r) • Pi.single (Sum.inr r) (1 : K) := by
      ext o; cases o <;> simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_decomp, Matrix.mulVecLin_apply, Matrix.mulVec_add, map_add]
    refine Submodule.add_mem U ?_ ?_
    · simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
      refine Submodule.sum_mem U fun j _ ↦ Submodule.smul_mem U _ (Submodule.mem_sup_right ?_)
      refine ⟨Pi.single j (y j)⁻¹, _root_.funext fun α ↦ ?_⟩
      have hW_col : (W.mulVec (Pi.single j (y j)⁻¹)) α = (y j)⁻¹ * ((α.val j.val : K) * u α) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
          (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [W, mul_comm]
      have hJ_col : ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec (Pi.single (Sum.inl j) 1)) α =
          eval (Sum.elim y t) (pderiv (Sum.inl j) (Ψ α)) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Sum.inl j)
          (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      change (W.mulVec (Pi.single j (y j)⁻¹)) α =
        (s α)⁻¹ * ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec (Pi.single (Sum.inl j) 1)) α
      rw [hW_col, hJ_col]
      have hpderiv_inl : pderiv (Sum.inl j) (Ψ α) =
          (∑ r : Fin m, C (b r α) * X (Sum.inr r)) *
            pderiv (Sum.inl j) (∏ j' : J, X (Sum.inl j') ^ α.val j'.val) := by
        dsimp only [Ψ, critPolyMap]; rw [pderiv_mul]
        have h0 : pderiv (Sum.inl j)
            (∑ r : Fin m, C (b r α) * (X (Sum.inr r) : MvPolynomial (J ⊕ Fin m) K)) = 0 := by
          rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [pderiv_X]
        rw [h0, zero_mul, zero_add]
      have hev_u : eval (Sum.elim y t)
          (∑ r : Fin m, C (b r α) * (X (Sum.inr r) : MvPolynomial (J ⊕ Fin m) K)) = u α := by
        simp [u, Finset.sum_apply, mul_comm]
      have hev_s : eval (Sum.elim y t)
          (∏ j' : J, (X (Sum.inl j') : MvPolynomial (J ⊕ Fin m) K) ^ α.val j'.val) = s α := by
              simp [s]
      have hmul_prod := congrArg (eval (Sum.elim y t))
        (mul_pderiv_prod_X_pow (K := K) Finset.univ Sum.inl Sum.inl_injective
          (fun j' : J ↦ α.val j'.val) j (Finset.mem_univ j))
      rw [map_mul, map_mul, eval_X, Sum.elim_inl, eval_C, hev_s] at hmul_prod
      rw [hpderiv_inl, map_mul, hev_u]
      refine mul_left_cancel₀ (hy j) ?_
      calc y j * ((y j)⁻¹ * ((α.val j.val : K) * u α))
          = (α.val j.val : K) * u α := by rw [← mul_assoc, mul_inv_cancel₀ (hy j), one_mul]
        _ = (s α)⁻¹ * (s α * ((α.val j.val : K) * u α)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hs_ne α), one_mul]
        _ = (s α)⁻¹ * (u α * ((α.val j.val : K) * s α)) := by ring
        _ = y j * ((s α)⁻¹ * (u α * eval (Sum.elim y t)
              (pderiv (Sum.inl j) (∏ j' : J, X (Sum.inl j') ^ α.val j'.val)))) := by
            rw [← hmul_prod]; ring
    · simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
      refine Submodule.sum_mem U fun r _ ↦ Submodule.smul_mem U _ (Submodule.mem_sup_left ?_)
      change Dinv ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec (Pi.single (Sum.inr r) 1)) ∈ V
      have heq_br : Dinv ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec
          (Pi.single (Sum.inr r) 1)) = b r := _root_.funext fun α ↦ by
        have hcol : ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec (Pi.single (Sum.inr r) 1)) α =
            eval (Sum.elim y t) (pderiv (Sum.inr r) (Ψ α)) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Sum.inr r)
            (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        change (s α)⁻¹ * ((TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).mulVec
          (Pi.single (Sum.inr r) 1)) α = b r α
        rw [hcol]
        have hpderiv_inr : pderiv (Sum.inr r) (Ψ α) =
            C (b r α) * ∏ j : J, X (Sum.inl j) ^ α.val j.val := by
          dsimp only [Ψ, critPolyMap]; rw [pderiv_mul]
          have h0 : pderiv (Sum.inr r)
              (∏ j : J, (X (Sum.inl j) : MvPolynomial (J ⊕ Fin m) K) ^ α.val j.val) = 0 :=
            pderiv_prod_eq_zero _ _ _ fun _ _ ↦ by simp [Derivation.leibniz_pow, pderiv_X]
          have h1 : pderiv (Sum.inr r) (∑ r' : Fin m, C (b r' α) *
              (X (Sum.inr r') : MvPolynomial (J ⊕ Fin m) K)) = C (b r α) := by
            rw [map_sum, Finset.sum_eq_single r
              (fun r' _ hr' ↦ by simp [pderiv_X, Pi.single_eq_of_ne (Sum.inr_injective.ne hr')])
              (fun h ↦ (h (Finset.mem_univ r)).elim)]
            simp
          rw [h0, mul_zero, add_zero, h1]
        have hev_s : eval (Sum.elim y t)
            (∏ j : J, (X (Sum.inl j) : MvPolynomial (J ⊕ Fin m) K) ^ α.val j.val) = s α := by
                simp [s]
        rw [hpderiv_inr, map_mul, eval_C, hev_s, mul_comm (b r α), ← mul_assoc,
          inv_mul_cancel₀ (hs_ne α), one_mul]
      rw [heq_br]; exact hb r
  have hrk_le_U : (TauCeti.jacobiMatrixAt Ψ (Sum.elim y t)).rank ≤ Module.finrank K U := by
    rw [← Matrix.finrank_range_mulVecLin, ← Dinv.finrank_map_eq]
    exact Submodule.finrank_mono him_le
  let fU : U →ₗ[K] (ι → K) := M.mulVecLin.comp U.subtype
  have hker_fU : Module.finrank K (LinearMap.ker fU) = Module.finrank K V := by
    let eqv : LinearMap.ker fU ≃ₗ[K] V :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun v₀ ↦ ⟨⟨v₀.val, Submodule.mem_sup_left v₀.property⟩, v₀.property⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact eqv.finrank_eq
  have hrng_fU : LinearMap.range fU = LinearMap.range (M * W).mulVecLin := by
    ext z; simp only [LinearMap.mem_range, fU, LinearMap.comp_apply, Submodule.coe_subtype]
    refine ⟨?_, fun ⟨y₁, hy₁⟩ ↦ ⟨⟨W.mulVec y₁, Submodule.mem_sup_right ⟨y₁, rfl⟩⟩, by
      rw [← hy₁]; simp [Matrix.mulVec_mulVec]⟩⟩
    rintro ⟨⟨_, hw₀⟩, rfl⟩
    rcases Submodule.mem_sup.mp hw₀ with ⟨v₁, hv₁, _, ⟨y₁, rfl⟩, rfl⟩
    exact ⟨y₁, by
      rw [map_add, show M.mulVecLin v₁ = 0 from hv₁, zero_add]; simp [Matrix.mulVec_mulVec]⟩
  have hrn_U := LinearMap.finrank_range_add_finrank_ker fU
  rw [hrng_fU, hker_fU] at hrn_U
  have hrn_R := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, show LinearMap.ker M.mulVecLin = V from rfl] at hrn_R
  have hlt_MW : Module.finrank K (LinearMap.range (M * W).mulVecLin) <
      Module.finrank K (LinearMap.range M.mulVecLin) :=
    rank_critMatrixOn_mul_lt_rank hv_lt hR hC1 hJ hu_mem
  exact lt_of_le_of_lt hrk_le_U (by omega)
end JacobianRankHelper

/-- **Generic quasihomogeneous non-degeneracy (`C1 → IS2'`)**: over a characteristic-zero field
`K`, if `v : ι → ℕ` satisfies `∀ i, v i < d` and `R : Finset (ι →₀ ℕ)` is a set of weight-`d`
exponents satisfying `SatisfiesC1`, then there exists a nonzero polynomial `H : MvPolynomial R K`
such that `polyOfCoeff R c` satisfies `IsNonDegenerateAtOrigin` whenever `eval c H ≠ 0`. -/
theorem exists_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1 {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] {v : ι → ℕ} {d : ℕ} (hv_lt : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)}
    (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 (R : Set (ι →₀ ℕ))) :
    ∃ H : MvPolynomial R K, H ≠ 0 ∧
      ∀ c : R → K, eval c H ≠ 0 → (polyOfCoeff R c).IsNonDegenerateAtOrigin := by
  classical
  have := Fintype.ofFinite ι
  have horigin : ∀ (c : R → K) (k : ι), eval 0 (pderiv k (polyOfCoeff R c)) = 0 := fun c k ↦ by
    have hev0 : ∀ p : MvPolynomial ι K, eval 0 p = p.coeff 0 := fun p ↦ by
      rw [p.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval_monomial, coeff_monomial]
      by_cases hm : m = 0
      · subst hm; simp
      · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra h; push Not at h; exact hm (Finsupp.ext h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim, Finsupp.prod,
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi), mul_zero]
        simp [zero_pow hi]
    rw [hev0, coeff_pderiv, zero_add]
    have hnot : Finsupp.single k 1 ∉ R := fun hmem ↦ by
      have hw := hR _ hmem; rw [Finsupp.weight_single, one_smul] at hw; exact (hv_lt k).ne hw
    simp [hnot]
  have hex_HJ : ∀ J : Finset ι, J.Nonempty → ∃ HJ : MvPolynomial R K, HJ ≠ 0 ∧
      ∀ (c : R → K) (x : ι → K), (∀ i, x i ≠ 0 ↔ i ∈ J) →
        (∀ k : ι, eval x (pderiv k (polyOfCoeff R c)) = 0) → eval c HJ = 0 := fun J hJ ↦ by
    let M : Matrix ι R K := critMatrixOn R J
    let V : Submodule K (R → K) := LinearMap.ker M.mulVecLin
    let b : Module.Basis (Fin (Module.finrank K V)) K V := Module.finBasis K V
    let Ψ := critPolyMap R J fun r ↦ (b r : R → K)
    have hmem_image : ∀ (c : R → K) (x : ι → K), (∀ i, x i ≠ 0 ↔ i ∈ J) →
        (∀ k : ι, eval x (pderiv k (polyOfCoeff R c)) = 0) → c ∈ polyImage Ψ :=
      fun c x hx hcrit ↦ by
        let u : R → K := fun α ↦ c α * ∏ j ∈ J, x j ^ α.val j
        have hu_ker : u ∈ V := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext k
          have hk := hcrit k; rw [polyOfCoeff_def, map_sum, map_sum] at hk
          have hrw : (∑ α : R, eval x (pderiv k (monomial α.val (c α)))) =
              (if k ∈ J then (x k)⁻¹ else 1) * (M.mulVec u) k := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, u]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [show monomial α.val (c α) = C (c α) * monomial α.val (1 : K) by
              rw [C_mul_monomial, mul_one], pderiv_C_mul, map_mul, eval_C,
              eval_pderiv_monomial_on_support hx]
            ring
          rw [hrw] at hk
          exact (mul_eq_zero.mp hk).resolve_left
            (if hkJ : k ∈ J then by simp [hkJ, (hx k).mpr hkJ] else by simp [hkJ])
        rw [mem_polyImage_iff]
        refine ⟨Sum.elim (fun j : J ↦ (x j.val)⁻¹) (b.repr ⟨u, hu_ker⟩), _root_.funext fun α ↦ ?_⟩
        simp only [Ψ, critPolyMap, map_mul, map_sum, eval_C, eval_X, Sum.elim_inr, map_prod,
          map_pow, Sum.elim_inl]
        have hu_sum : ∑ r, (b r : R → K) α * b.repr ⟨u, hu_ker⟩ r = u α := by
          have hrepr := congrFun (congrArg Subtype.val (b.sum_repr ⟨u, hu_ker⟩)) α
          rw [Submodule.coe_sum, Finset.sum_apply] at hrepr
          exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hrepr
        have hprod_inv : (∏ j : J, (x j.val)⁻¹ ^ α.val j.val) = (∏ j ∈ J, x j ^ α.val j)⁻¹ := by
          rw [Finset.prod_coe_sort J (fun j ↦ (x j)⁻¹ ^ α.val j), ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ inv_pow _ _
        have hprod_ne : (∏ j ∈ J, x j ^ α.val j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ ((hx j).mpr hj)
        rw [hu_sum, hprod_inv]
        exact mul_inv_cancel_right₀ hprod_ne (c α)
    have hmax_lt : maxJacobianRank Ψ < Fintype.card R := by
      obtain ⟨q, hq_ne, hq_rk⟩ := exists_ne_zero_rank_jacobiMatrixAt_eq_maxJacobianRank Ψ
      obtain ⟨p₀, hp₀⟩ := exists_eval_ne_zero_of_ne_zero
        (mul_ne_zero hq_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero (Sum.inl (j : J))))
      rw [map_mul, map_prod] at hp₀
      have hp₀_eq : Sum.elim (fun j : J ↦ p₀ (Sum.inl j)) (fun r ↦ p₀ (Sum.inr r)) = p₀ := by
        ext o; cases o <;> rfl
      rw [← hq_rk p₀ (left_ne_zero_of_mul hp₀), ← hp₀_eq]
      have hprod_p₀ : ∏ j : J, p₀ (Sum.inl j) ≠ 0 := by simpa using right_ne_zero_of_mul hp₀
      exact rank_jacobiMatrixAt_critPolyMap_lt hv_lt hR hC1 hJ _ (fun r ↦ (b r).property) _ _
        fun j ↦ (Finset.prod_ne_zero_iff.mp hprod_p₀) j (Finset.mem_univ j)
    have hvan_ne_bot : vanishingIdeal K (polyImage Ψ) ≠ ⊥ := fun hbot ↦ by
      have hdim := ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank Ψ
      rw [hbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial R K)),
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card] at hdim
      exact hmax_lt.ne (show Fintype.card R = maxJacobianRank Ψ by exact_mod_cast hdim).symm
    obtain ⟨HJ, hHJ_mem, hHJ_ne⟩ := (Submodule.ne_bot_iff _).mp hvan_ne_bot
    exact ⟨HJ, hHJ_ne, fun c x hx hcrit ↦ by
      simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hHJ_mem c (hmem_image c x hx hcrit)⟩
  let J_nonempty := Finset.univ.filter (Finset.Nonempty (α := ι))
  choose HJ hHJ_ne hHJ_van using fun J : J_nonempty ↦ hex_HJ J.val
      (Finset.mem_filter.mp J.property).2
  refine ⟨∏ J : J_nonempty, HJ J, Finset.prod_ne_zero_iff.mpr fun J _ ↦ hHJ_ne J,
    fun c hc x ↦ ⟨fun hx_crit ↦ ?_, fun hx0 ↦ hx0 ▸ horigin c⟩⟩
  by_contra hx_ne
  let Jx : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hJx_ne : Jx.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx_ne (_root_.funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let J' : J_nonempty := ⟨Jx, Finset.mem_filter.mpr ⟨Finset.mem_univ Jx, hJx_ne⟩⟩
  have hvan : eval c (HJ J') = 0 := hHJ_van J' c x (fun i ↦ by simp [J', Jx]) hx_crit
  rw [map_prod] at hc
  exact hc (Finset.prod_eq_zero (Finset.mem_univ J') hvan)

/-- **Existence of a full-support non-degenerate quasihomogeneous polynomial (`C1 → IS2`)**: over a
characteristic-zero field `K`, if `∀ i, v i < d` and `R : Finset (ι →₀ ℕ)` is a set of weight-`d`
exponents satisfying `SatisfiesC1`, then there exists `c : R → K` with `∀ α, c α ≠ 0` such that
`polyOfCoeff R c` satisfies `IsNonDegenerateAtOrigin`. -/
theorem exists_forall_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1 {ι K : Type*} [Finite ι]
    [Field K] [CharZero K] {v : ι → ℕ} {d : ℕ} (hv_lt : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)}
    (hR : ∀ α ∈ R, Finsupp.weight v α = d) (hC1 : SatisfiesC1 (R : Set (ι →₀ ℕ))) :
    ∃ c : R → K, (∀ α, c α ≠ 0) ∧ (polyOfCoeff R c).IsNonDegenerateAtOrigin := by
  obtain ⟨H, hH_ne, hH_nd⟩ :=
    exists_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1 (K := K) hv_lt hR hC1
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_ne_zero
    (mul_ne_zero hH_ne (Finset.prod_ne_zero_iff.mpr fun α _ ↦ X_ne_zero (R := K) (α : R)))
  rw [map_mul, map_prod] at hc
  refine ⟨c, fun α ↦ ?_, hH_nd c (left_ne_zero_of_mul hc)⟩
  have hprod : ∏ α : R, c α ≠ 0 := by simpa using right_ne_zero_of_mul hc
  exact Finset.prod_ne_zero_iff.mp hprod α (Finset.mem_univ α)

/-- **Hertling--Kurbel six-way quasihomogeneous non-degeneracy equivalence**: over an algebraically
closed field `K` of characteristic zero, for `v : ι → ℕ` with `∀ i, v i < d` and a finite set `R`
of weight-`d` exponents, existence of a non-degenerate polynomial supported in `R` (`IS2`),
principal-Zariski-open generic non-degeneracy (`IS2'`), and `SatisfiesC1`, `SatisfiesC1Prime`,
`SatisfiesC2`, `SatisfiesC2Prime` are pairwise equivalent. -/
theorem tfae_isNonDegenerateAtOrigin_polyOfCoeff {ι K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] [CharZero K] {v : ι → ℕ} {d : ℕ} (hv_lt : ∀ i, v i < d)
    {R : Finset (ι →₀ ℕ)} (hR : ∀ α ∈ R, Finsupp.weight v α = d) :
    List.TFAE
      [∃ c : R → K, (polyOfCoeff R c).IsNonDegenerateAtOrigin,
       ∃ H : MvPolynomial R K, H ≠ 0 ∧
         ∀ c : R → K, eval c H ≠ 0 → (polyOfCoeff R c).IsNonDegenerateAtOrigin,
       SatisfiesC1 (R : Set (ι →₀ ℕ)),
       SatisfiesC1Prime (R : Set (ι →₀ ℕ)),
       SatisfiesC2 (R : Set (ι →₀ ℕ)),
       SatisfiesC2Prime (R : Set (ι →₀ ℕ))] := by
  tfae_have 3 → 2 := exists_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1 hv_lt hR
  tfae_have 2 → 1 := fun ⟨_, hH_ne, hH_nd⟩ ↦
    let ⟨c, hc⟩ := exists_eval_ne_zero_of_ne_zero hH_ne; ⟨c, hH_nd c hc⟩
  tfae_have 1 → 3 := fun ⟨c, hc_nd⟩ J hJ ↦ by
    have hsub := support_polyOfCoeff_subset R c
    rcases satisfiesC1_of_isNonDegenerateAtOrigin hc_nd J hJ with
      ⟨α, hα, hαJ⟩ | ⟨K_set, hdisj, hcard, hK⟩
    · exact Or.inl ⟨α, hsub hα, hαJ⟩
    · exact Or.inr ⟨K_set, hdisj, hcard, fun k hk ↦
        let ⟨α, hα_shift, hαJ⟩ := hK k hk; ⟨α, hsub hα_shift, hαJ⟩⟩
  tfae_have 3 ↔ 4 := (tfae_combinatorialConditions hv_lt hR).out 1 2
  tfae_have 3 ↔ 5 := (tfae_combinatorialConditions hv_lt hR).out 1 3
  tfae_have 3 ↔ 6 := (tfae_combinatorialConditions hv_lt hR).out 1 4
  tfae_finish
end SufficiencyOfC1

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

/-- The quasihomogeneous planar cusp polynomial `X 0 ^ 3 + X 1 ^ 2` in `MvPolynomial (Fin 2) K`. -/
noncomputable def cuspWitnessPoly (K : Type*) [CommSemiring K] : MvPolynomial (Fin 2) K :=
  X 0 ^ 3 + X 1 ^ 2

/-- Definitional expansion of `MvPolynomial.cuspWitnessPoly`. -/
theorem cuspWitnessPoly_def (K : Type*) [CommSemiring K] :
    cuspWitnessPoly K = X 0 ^ 3 + X 1 ^ 2 := by rfl

/-- `cuspWitnessPoly K` is weighted homogeneous of degree `6` with respect to `![2, 3]`. -/
theorem isWeightedHomogeneous_cuspWitnessPoly (K : Type*) [CommSemiring K] :
    (cuspWitnessPoly K).IsWeightedHomogeneous ![2, 3] 6 := by
  rw [cuspWitnessPoly_def]
  have h0 : ((X 0 : MvPolynomial (Fin 2) K) ^ 3).IsWeightedHomogeneous ![2, 3] 6 := by
    convert (isWeightedHomogeneous_X K ![2, 3] (0 : Fin 2)).pow 3 using 1; decide
  have h1 : ((X 1 : MvPolynomial (Fin 2) K) ^ 2).IsWeightedHomogeneous ![2, 3] 6 := by
    convert (isWeightedHomogeneous_X K ![2, 3] (1 : Fin 2)).pow 2 using 1; decide
  exact h0.add h1

/-- Over any characteristic-zero field `K`, `cuspWitnessPoly K` satisfies
`IsNonDegenerateAtOrigin`. -/
theorem isNonDegenerateAtOrigin_cuspWitnessPoly (K : Type*) [Field K] [CharZero K] :
    (cuspWitnessPoly K).IsNonDegenerateAtOrigin := by
  have hp0 : pderiv (0 : Fin 2) (cuspWitnessPoly K) = 3 * X 0 ^ 2 := by
    rw [cuspWitnessPoly_def, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [nsmul_eq_mul]
  have hp1 : pderiv (1 : Fin 2) (cuspWitnessPoly K) = 2 * X 1 := by
    rw [cuspWitnessPoly_def, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp [nsmul_eq_mul]
  intro x; refine ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩
  · have h0 := hx 0; rw [hp0, map_mul, map_ofNat, map_pow, eval_X] at h0
    have h1 := hx 1; rw [hp1, map_mul, map_ofNat, eval_X] at h1
    have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
    ext i; fin_cases i <;> simp [hx0, hx1]
  · subst hx0; fin_cases i
    · change eval 0 (pderiv 0 (cuspWitnessPoly K)) = 0; rw [hp0]; simp
    · change eval 0 (pderiv 1 (cuspWitnessPoly K)) = 0; rw [hp1]; simp

/-- Over any field `K`, the support of `cuspWitnessPoly K` satisfies `SatisfiesC1`. -/
theorem satisfiesC1_support_cuspWitnessPoly (K : Type*) [Field K] :
    SatisfiesC1 ((cuspWitnessPoly K).support : Set (Fin 2 →₀ ℕ)) := by
  intro J ⟨j, hj⟩
  have hmem0 : Finsupp.single (0 : Fin 2) 3 ∈ (cuspWitnessPoly K).support := by
    rw [mem_support_iff, cuspWitnessPoly_def]
    have hne : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 1 2 := fun heq ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simp at this
    simp [coeff_X_pow, hne]
  have hmem1 : Finsupp.single (1 : Fin 2) 2 ∈ (cuspWitnessPoly K).support := by
    rw [mem_support_iff, cuspWitnessPoly_def]
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := fun heq ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simp at this
    simp [coeff_X_pow, hne]
  fin_cases j
  · refine Or.inl ⟨Finsupp.single 0 3, hmem0, fun i hi ↦ ?_⟩
    fin_cases i
    · exact (hi hj).elim
    · simp
  · refine Or.inl ⟨Finsupp.single 1 2, hmem1, fun i hi ↦ ?_⟩
    fin_cases i
    · simp
    · exact (hi hj).elim

/-- The Hertling--Kurbel degenerate four-variable quasihomogeneous polynomial
`X 0 ^ 6 * X 3 + X 1 ^ 9 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 7` of weight `63` for `![9, 5, 18, 9]`. -/
noncomputable def hkDegenerateWitnessPoly (K : Type*) [CommSemiring K] : MvPolynomial (Fin 4) K :=
  X 0 ^ 6 * X 3 + X 1 ^ 9 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 7

/-- Definitional expansion of `MvPolynomial.hkDegenerateWitnessPoly`. -/
theorem hkDegenerateWitnessPoly_def (K : Type*) [CommSemiring K] :
    hkDegenerateWitnessPoly K = X 0 ^ 6 * X 3 + X 1 ^ 9 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 7 := by rfl

/-- `hkDegenerateWitnessPoly K` is weighted homogeneous of degree `63` with respect to
`![9, 5, 18, 9]`. -/
theorem isWeightedHomogeneous_hkDegenerateWitnessPoly (K : Type*) [CommSemiring K] :
    (hkDegenerateWitnessPoly K).IsWeightedHomogeneous ![9, 5, 18, 9] 63 := by
  let w : Fin 4 → ℕ := ![9, 5, 18, 9]
  have hm1 : ((X 0 : MvPolynomial (Fin 4) K) ^ 6 * X 3).IsWeightedHomogeneous w 63 := by
    convert ((isWeightedHomogeneous_X K w 0).pow 6).mul (isWeightedHomogeneous_X K w 3) using 1
    decide
  have hm2 : ((X 1 : MvPolynomial (Fin 4) K) ^ 9 * X 2).IsWeightedHomogeneous w 63 := by
    convert ((isWeightedHomogeneous_X K w 1).pow 9).mul (isWeightedHomogeneous_X K w 2) using 1
    decide
  have hm3 : ((X 2 : MvPolynomial (Fin 4) K) ^ 3 * X 3).IsWeightedHomogeneous w 63 := by
    convert ((isWeightedHomogeneous_X K w 2).pow 3).mul (isWeightedHomogeneous_X K w 3) using 1
    decide
  have hm4 : ((X 3 : MvPolynomial (Fin 4) K) ^ 7).IsWeightedHomogeneous w 63 := by
    convert (isWeightedHomogeneous_X K w 3).pow 7 using 1; decide
  rw [hkDegenerateWitnessPoly_def]
  exact ((hm1.add hm2).add hm3).add hm4

private lemma support_hkDegenerateWitnessPoly_subset (K : Type*) [CommSemiring K] :
    ((hkDegenerateWitnessPoly K).support : Set (Fin 4 →₀ ℕ)) ⊆
      {Finsupp.single 0 6 + Finsupp.single 3 1, Finsupp.single 1 9 + Finsupp.single 2 1,
       Finsupp.single 2 3 + Finsupp.single 3 1, Finsupp.single 3 7} := by
  classical
  intro α hα
  have hmon : ∀ (a b : Fin 4) (n : ℕ),
      (X a : MvPolynomial (Fin 4) K) ^ n * X b =
        monomial (Finsupp.single a n + Finsupp.single b 1) 1 := fun a b n ↦ by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  rw [Finset.mem_coe, hkDegenerateWitnessPoly_def, hmon, hmon, hmon, X_pow_eq_monomial] at hα
  rcases Finset.mem_union.mp (support_add hα) with hα123 | hα4
  · rcases Finset.mem_union.mp (support_add hα123) with hα12 | hα3
    · rcases Finset.mem_union.mp (support_add hα12) with hα1 | hα2
      · left; exact Finset.mem_singleton.mp (support_monomial_subset hα1)
      · right; left; exact Finset.mem_singleton.mp (support_monomial_subset hα2)
    · right; right; left; exact Finset.mem_singleton.mp (support_monomial_subset hα3)
  · right; right; right; exact Finset.mem_singleton.mp (support_monomial_subset hα4)

/-- The subset `{0, 2} : Finset (Fin 4)` is an explicit failing set for `SatisfiesC1At` on the
support of `hkDegenerateWitnessPoly K`. -/
theorem not_satisfiesC1At_hkDegenerateWitnessPoly (K : Type*) [CommSemiring K] :
    ¬ SatisfiesC1At ((hkDegenerateWitnessPoly K).support : Set (Fin 4 →₀ ℕ))
        ({0, 2} : Finset (Fin 4)) := by
  have hsub := support_hkDegenerateWitnessPoly_subset K
  rintro (⟨α, hα, hαJ⟩ | ⟨K_set, hdisj, hcard, hK⟩)
  · rcases hsub hα with rfl | rfl | rfl | rfl
    · have h := hαJ 3 (by decide); simp at h
    · have h := hαJ 1 (by decide); simp at h
    · have h := hαJ 3 (by decide); simp at h
    · have h := hαJ 3 (by decide); simp at h
  · have hK_sub : K_set ⊆ ({1, 3} : Finset (Fin 4)) := fun k hk ↦ by
      have hk_not : k ∉ ({0, 2} : Finset (Fin 4)) := Finset.disjoint_left.mp hdisj hk
      fin_cases k
      · exact (hk_not (by decide)).elim
      · decide
      · exact (hk_not (by decide)).elim
      · decide
    have hK_eq : K_set = ({1, 3} : Finset (Fin 4)) :=
      Finset.eq_of_subset_of_card_le hK_sub (by rw [hcard]; decide)
    obtain ⟨α, hα_shift, hαJ⟩ := hK 1 (by rw [hK_eq]; decide)
    have hα1 : α 1 = 0 := hαJ 1 (by decide)
    rcases hsub hα_shift with heq | heq | heq | heq <;>
      (have h := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq; simp [hα1] at h)

/-- The support of `hkDegenerateWitnessPoly K` fails `SatisfiesC1`. -/
theorem not_satisfiesC1_hkDegenerateWitnessPoly (K : Type*) [CommSemiring K] :
    ¬ SatisfiesC1 ((hkDegenerateWitnessPoly K).support : Set (Fin 4 →₀ ℕ)) :=
  fun h ↦ not_satisfiesC1At_hkDegenerateWitnessPoly K (h {0, 2} ⟨0, by decide⟩)

/-- Over any nontrivial commutative ring `K`, `hkDegenerateWitnessPoly K` fails
`IsNonDegenerateAtOrigin`, witnessed by the nonzero critical point `![1, 0, -1, 0]`. -/
theorem not_isNonDegenerateAtOrigin_hkDegenerateWitnessPoly (K : Type*) [CommRing K]
    [Nontrivial K] : ¬ (hkDegenerateWitnessPoly K).IsNonDegenerateAtOrigin := by
  intro hnd
  let x : Fin 4 → K := ![1, 0, -1, 0]
  have hx_crit : ∀ i : Fin 4, eval x (pderiv i (hkDegenerateWitnessPoly K)) = 0 := fun i ↦ by
    rw [hkDegenerateWitnessPoly_def]
    fin_cases i
    · simp [x, Derivation.leibniz_pow, pderiv_X, Matrix.cons_val_zero]
    · simp [x, Derivation.leibniz_pow, pderiv_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp [x, Derivation.leibniz_pow, pderiv_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp [x, Derivation.leibniz_pow, pderiv_X, Matrix.cons_val_zero]; ring
  exact one_ne_zero (congrFun (hnd.eq_zero_of_pderiv hx_crit) 0)

end Witnesses

end MvPolynomial

module

public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Canonical Darboux Poisson Algebra, Fourier Symmetry, Center, and Simplicity

Building on `PaperLib.RingTheory.Poisson.Polynomial.Biderivation` and
`PaperLib.RingTheory.Poisson.Basic.Subalgebra`, this module constructs the canonical Darboux
Poisson bracket `MvPolynomial.darbouxBracket R ι` on `MvPolynomial (ι ⊕ ι) R` over an arbitrary
commutative ring `R` and arbitrary index type `ι` (without `Fintype` or `DecidableEq` hypotheses),
establishes its Hamiltonian partial-derivative identities and finite-index symplectic expansion,
constructs the symplectic Fourier Poisson automorphism `MvPolynomial.darbouxFourierEquiv`, computes
the torsion-free Poisson center (`MvPolynomial.darbouxBracket_poissonCenter_eq_bot_of_nsmul`,
`MvPolynomial.darbouxPoissonCenterEquiv`), proves Poisson simplicity over fields of characteristic
zero (`MvPolynomial.isPoissonSimple_darbouxBracket`), and exhibits positive-characteristic
`p`-center proper Poisson ideals (`MvPolynomial.not_isPoissonSimple_darbouxBracket_of_charP`).

## Main declarations

- `MvPolynomial.darbouxBracket`, `MvPolynomial.darbouxBracket_def`,
  `MvPolynomial.isPoissonBracket_darbouxBracket`.
- `MvPolynomial.darbouxBracket_X_inl_X_inl`, `MvPolynomial.darbouxBracket_X_inr_X_inr`,
  `MvPolynomial.darbouxBracket_X_inl_X_inr_self`, `MvPolynomial.darbouxBracket_X_inl_X_inr_of_ne`,
  `MvPolynomial.darbouxBracket_X_inr_X_inl_self`, `MvPolynomial.darbouxBracket_X_inr_X_inl_of_ne`,
  `MvPolynomial.darbouxBracket_X_inl_X_inr`, `MvPolynomial.darbouxBracket_X_inl_left`,
  `MvPolynomial.darbouxBracket_X_inr_left`, `MvPolynomial.darbouxBracket_X_inr_right`,
  `MvPolynomial.darbouxBracket_X_inl_right`, `MvPolynomial.darbouxBracket_eq_sum`.
- `MvPolynomial.darbouxFourierEquiv`, `MvPolynomial.darbouxFourierEquiv_def`,
  `MvPolynomial.isPoissonAlgHom_darbouxFourierEquiv`,
  `MvPolynomial.isPoissonAlgHom_darbouxFourierEquiv_symm`.
- `MvPolynomial.darbouxBracket_poissonCenter_eq_bot_of_nsmul`,
  `MvPolynomial.darbouxBracket_poissonCenter_eq_bot`,
  `MvPolynomial.darbouxPoissonCenterEquivOfNsmul`, `MvPolynomial.darbouxPoissonCenterEquiv`,
  `MvPolynomial.isPoissonSimple_darbouxBracket`.
- `MvPolynomial.X_inl_pow_mem_poissonCenter_darbouxBracket`,
  `MvPolynomial.X_inr_pow_mem_poissonCenter_darbouxBracket`,
  `MvPolynomial.isPoissonIdeal_span_X_inl_pow_darbouxBracket`,
  `MvPolynomial.isPoissonIdeal_span_X_inr_pow_darbouxBracket`,
  `MvPolynomial.not_isPoissonSimple_darbouxBracket_of_charP`.
-/

public section

namespace MvPolynomial

/-! ### Canonical Darboux Poisson algebra, Fourier symmetry, center, and simplicity -/

section Darboux

/-- The canonical Darboux `R`-bilinear bracket on `MvPolynomial (ι ⊕ ι) R` with coordinates
`q i = X (Sum.inl i)` and `p i = X (Sum.inr i)`, uniquely determined as a biderivation by
`{q i, p j} = δ_{i j}`, `{p i, q j} = -δ_{i j}`, and `{q i, q j} = {p i, p j} = 0`. -/
noncomputable def darbouxBracket (R ι : Type*) [CommRing R] :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  constBiderivation fun s t ↦ by
    classical
    exact match s, t with
      | Sum.inl i, Sum.inr j => if i = j then 1 else 0
      | Sum.inr i, Sum.inl j => if i = j then -1 else 0
      | _, _ => 0

/-- Definitional unfolding of `MvPolynomial.darbouxBracket`. -/
theorem darbouxBracket_def (R ι : Type*) [CommRing R] :
    darbouxBracket R ι =
      constBiderivation fun s t ↦ by
        classical
        exact match s, t with
          | Sum.inl i, Sum.inr j => if i = j then 1 else 0
          | Sum.inr i, Sum.inl j => if i = j then -1 else 0
          | _, _ => 0 := by rfl

/-- The canonical Darboux bracket `darbouxBracket R ι` is an algebraic Poisson bracket over any
commutative ring `R` and arbitrary index set `ι`. -/
theorem isPoissonBracket_darbouxBracket (R ι : Type*) [CommRing R] :
    (darbouxBracket R ι).IsPoissonBracket := by
  rw [darbouxBracket_def]
  refine isPoissonBracket_constBiderivation (fun s ↦ ?_) fun s t ↦ ?_
  · cases s <;> rfl
  · classical
    cases s with
    | inl i =>
      cases t with
      | inl j => simp
      | inr j => simp [eq_comm]; split_ifs <;> ring
    | inr i =>
      cases t with
      | inl j => simp [eq_comm]; split_ifs <;> ring
      | inr j => simp

section DarbouxEval

variable {R ι : Type*} [CommRing R]

/-- Coordinate variables pairwise Poisson-commute: `{q i, q j} = 0`. -/
@[simp, grind =]
theorem darbouxBracket_X_inl_X_inl (i j : ι) :
    darbouxBracket R ι (X (Sum.inl i)) (X (Sum.inl j)) = 0 := by
  simp [darbouxBracket_def]

/-- Momentum variables pairwise Poisson-commute: `{p i, p j} = 0`. -/
@[simp, grind =]
theorem darbouxBracket_X_inr_X_inr (i j : ι) :
    darbouxBracket R ι (X (Sum.inr i)) (X (Sum.inr j)) = 0 := by
  simp [darbouxBracket_def]

/-- Canonical conjugate coordinate-momentum relation `{q i, p i} = 1`. -/
@[simp, grind =]
theorem darbouxBracket_X_inl_X_inr_self (i : ι) :
    darbouxBracket R ι (X (Sum.inl i)) (X (Sum.inr i)) = 1 := by
  simp [darbouxBracket_def]

/-- Orthogonal coordinate vanishing `{q i, p j} = 0` for `i ≠ j`. -/
theorem darbouxBracket_X_inl_X_inr_of_ne {i j : ι} (h : i ≠ j) :
    darbouxBracket R ι (X (Sum.inl i)) (X (Sum.inr j)) = 0 := by
  simp [darbouxBracket_def, h]

/-- Canonical conjugate momentum-coordinate relation `{p i, q i} = -1`. -/
@[simp, grind =]
theorem darbouxBracket_X_inr_X_inl_self (i : ι) :
    darbouxBracket R ι (X (Sum.inr i)) (X (Sum.inl i)) = -1 := by
  simp [darbouxBracket_def]

/-- Orthogonal momentum-coordinate vanishing `{p i, q j} = 0` for `i ≠ j`. -/
theorem darbouxBracket_X_inr_X_inl_of_ne {i j : ι} (h : i ≠ j) :
    darbouxBracket R ι (X (Sum.inr i)) (X (Sum.inl j)) = 0 := by
  simp [darbouxBracket_def, h]

/-- Kronecker-delta formula `{q i, p j} = if i = j then 1 else 0` when `[DecidableEq ι]`. -/
theorem darbouxBracket_X_inl_X_inr [DecidableEq ι] (i j : ι) :
    darbouxBracket R ι (X (Sum.inl i)) (X (Sum.inr j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, darbouxBracket_X_inl_X_inr_of_ne h]

/-- Hamiltonian derivation identity `{q i, g}_Darb = ∂g / ∂p_i`. -/
theorem darbouxBracket_X_inl_left (i : ι) (g : MvPolynomial (ι ⊕ ι) R) :
    darbouxBracket R ι (X (Sum.inl i)) g = pderiv (Sum.inr i) g := by
  let hB := isPoissonBracket_darbouxBracket R ι
  rw [← hB.hamiltonianDerivation_apply]
  refine Derivation.congr_fun
    (derivation_ext (D₁ := hB.hamiltonianDerivation (X (Sum.inl i)))
      (D₂ := pderiv (Sum.inr i)) fun s ↦ ?_) g
  cases s with
  | inl j =>
    rw [hB.hamiltonianDerivation_apply, darbouxBracket_X_inl_X_inl, pderiv_X_of_ne (by simp)]
  | inr j =>
    rw [hB.hamiltonianDerivation_apply]
    by_cases h : j = i
    · subst h; rw [darbouxBracket_X_inl_X_inr_self, pderiv_X_self]
    · rw [darbouxBracket_X_inl_X_inr_of_ne (Ne.symm h), pderiv_X_of_ne (by simpa using h)]

/-- Momentum derivation identity `{p i, g}_Darb = -∂g / ∂q_i`. -/
theorem darbouxBracket_X_inr_left (i : ι) (g : MvPolynomial (ι ⊕ ι) R) :
    darbouxBracket R ι (X (Sum.inr i)) g = -pderiv (Sum.inl i) g := by
  let hB := isPoissonBracket_darbouxBracket R ι
  rw [← hB.hamiltonianDerivation_apply]
  refine Derivation.congr_fun
    (derivation_ext (D₁ := hB.hamiltonianDerivation (X (Sum.inr i)))
      (D₂ := -pderiv (Sum.inl i)) fun s ↦ ?_) g
  cases s with
  | inl j =>
    rw [hB.hamiltonianDerivation_apply, _root_.neg_apply]
    by_cases h : j = i
    · subst h; rw [darbouxBracket_X_inr_X_inl_self, pderiv_X_self]
    · rw [darbouxBracket_X_inr_X_inl_of_ne (Ne.symm h), pderiv_X_of_ne (by simpa using h),
        neg_zero]
  | inr j =>
    rw [hB.hamiltonianDerivation_apply, _root_.neg_apply, darbouxBracket_X_inr_X_inr,
      pderiv_X_of_ne (by simp), neg_zero]

/-- Right momentum bracket identity `{f, p i}_Darb = ∂f / ∂q_i`. -/
theorem darbouxBracket_X_inr_right (f : MvPolynomial (ι ⊕ ι) R) (i : ι) :
    darbouxBracket R ι f (X (Sum.inr i)) = pderiv (Sum.inl i) f := by
  rw [(isPoissonBracket_darbouxBracket R ι).skew, darbouxBracket_X_inr_left, neg_neg]

/-- Right coordinate bracket identity `{f, q i}_Darb = -∂f / ∂p_i`. -/
theorem darbouxBracket_X_inl_right (f : MvPolynomial (ι ⊕ ι) R) (i : ι) :
    darbouxBracket R ι f (X (Sum.inl i)) = -pderiv (Sum.inr i) f := by
  rw [(isPoissonBracket_darbouxBracket R ι).skew, darbouxBracket_X_inl_left]

/-- Over a finite index set `[Fintype ι]`, `darbouxBracket R ι f g` expands as the canonical
symplectic sum `∑ i, (∂_{q_i} f * ∂_{p_i} g - ∂_{p_i} f * ∂_{q_i} g)`. -/
theorem darbouxBracket_eq_sum [Fintype ι] (f g : MvPolynomial (ι ⊕ ι) R) :
    darbouxBracket R ι f g =
      ∑ i : ι,
        (pderiv (Sum.inl i) f * pderiv (Sum.inr i) g -
          pderiv (Sum.inr i) f * pderiv (Sum.inl i) g) := by
  rw [darbouxBracket_def, constBiderivation_def, polyBiderivation_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h1 : ∀ i : ι,
      (∑ j : ι, (C (by classical exact (0 : R)) : MvPolynomial (ι ⊕ ι) R) *
          pderiv (Sum.inl i) f * pderiv (Sum.inl j) g) = 0 := fun _ ↦ by simp
  have h2 : ∀ i : ι,
      (∑ j : ι, (C (by classical exact if i = j then (1 : R) else 0) : MvPolynomial (ι ⊕ ι) R) *
          pderiv (Sum.inl i) f * pderiv (Sum.inr j) g) =
        pderiv (Sum.inl i) f * pderiv (Sum.inr i) g := fun i ↦ by
    classical
    simp [apply_ite (C : R →+* MvPolynomial (ι ⊕ ι) R), ite_mul, Finset.sum_ite_eq]
  have h3 : ∀ i : ι,
      (∑ j : ι, (C (by classical exact if i = j then (-1 : R) else 0) : MvPolynomial (ι ⊕ ι) R) *
          pderiv (Sum.inr i) f * pderiv (Sum.inl j) g) =
        -(pderiv (Sum.inr i) f * pderiv (Sum.inl i) g) := fun i ↦ by
    classical
    simp [apply_ite (C : R →+* MvPolynomial (ι ⊕ ι) R), ite_mul, Finset.sum_ite_eq]
  have h4 : ∀ i : ι,
      (∑ j : ι, (C (by classical exact (0 : R)) : MvPolynomial (ι ⊕ ι) R) *
          pderiv (Sum.inr i) f * pderiv (Sum.inr j) g) = 0 := fun _ ↦ by simp
  simp only [h1, h2, h3, h4, Finset.sum_const_zero, zero_add, add_zero, sub_eq_add_neg,
    Finset.sum_add_distrib]
  abel

end DarbouxEval

section DarbouxSymmetryAndCenter

/-- The symplectic Fourier `R`-algebra automorphism of `MvPolynomial (ι ⊕ ι) R` sending
`q i = X (Sum.inl i)` to `p i = X (Sum.inr i)` and `p i = X (Sum.inr i)` to `-X (Sum.inl i)`. -/
noncomputable def darbouxFourierEquiv (R ι : Type*) [CommRing R] :
    MvPolynomial (ι ⊕ ι) R ≃ₐ[R] MvPolynomial (ι ⊕ ι) R :=
  AlgEquiv.ofAlgHom
    (aeval (Sum.elim (fun i ↦ X (Sum.inr i)) fun i ↦ -X (Sum.inl i)))
    (aeval (Sum.elim (fun i ↦ -X (Sum.inr i)) fun i ↦ X (Sum.inl i)))
    (algHom_ext fun s ↦ by cases s <;> simp)
    (algHom_ext fun s ↦ by cases s <;> simp)

/-- Evaluation formula for `MvPolynomial.darbouxFourierEquiv`. -/
theorem darbouxFourierEquiv_def (R ι : Type*) [CommRing R] (f : MvPolynomial (ι ⊕ ι) R) :
    darbouxFourierEquiv R ι f =
      aeval (Sum.elim (fun i ↦ X (Sum.inr i)) fun i ↦ -X (Sum.inl i)) f := by rfl

/-- The symplectic Fourier automorphism maps `q i` to `p i`. -/
@[simp, grind =]
theorem darbouxFourierEquiv_X_inl {R ι : Type*} [CommRing R] (i : ι) :
    darbouxFourierEquiv R ι (X (Sum.inl i)) = X (Sum.inr i) := by
  simp [darbouxFourierEquiv_def]

/-- The symplectic Fourier automorphism maps `p i` to `-q i`. -/
@[simp, grind =]
theorem darbouxFourierEquiv_X_inr {R ι : Type*} [CommRing R] (i : ι) :
    darbouxFourierEquiv R ι (X (Sum.inr i)) = -X (Sum.inl i) := by
  simp [darbouxFourierEquiv_def]

/-- Inverse of the symplectic Fourier automorphism maps `q i` to `-p i`. -/
@[simp, grind =]
theorem darbouxFourierEquiv_symm_X_inl {R ι : Type*} [CommRing R] (i : ι) :
    (darbouxFourierEquiv R ι).symm (X (Sum.inl i)) = -X (Sum.inr i) := by
  apply (darbouxFourierEquiv R ι).injective
  simp

/-- Inverse of the symplectic Fourier automorphism maps `p i` to `q i`. -/
@[simp, grind =]
theorem darbouxFourierEquiv_symm_X_inr {R ι : Type*} [CommRing R] (i : ι) :
    (darbouxFourierEquiv R ι).symm (X (Sum.inr i)) = X (Sum.inl i) := by
  apply (darbouxFourierEquiv R ι).injective
  simp

/-- The symplectic Fourier automorphism `darbouxFourierEquiv R ι` is a Poisson `R`-algebra
morphism for `darbouxBracket R ι`. -/
theorem isPoissonAlgHom_darbouxFourierEquiv (R ι : Type*) [CommRing R] :
    LinearMap.IsPoissonAlgHom (darbouxBracket R ι) (darbouxBracket R ι)
      (darbouxFourierEquiv R ι).toAlgHom := by
  have hB := isPoissonBracket_darbouxBracket R ι
  refine hB.isPoissonAlgHom_of_eq_on_generators hB adjoin_range_X ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  change darbouxFourierEquiv R ι (darbouxBracket R ι (X s) (X t)) =
    darbouxBracket R ι (darbouxFourierEquiv R ι (X s)) (darbouxFourierEquiv R ι (X t))
  cases s with
  | inl i =>
    cases t with
    | inl j => simp
    | inr j =>
      by_cases h : i = j
      · subst h; simp
      · simp [darbouxBracket_X_inl_X_inr_of_ne h, darbouxBracket_X_inr_X_inl_of_ne h]
  | inr i =>
    cases t with
    | inl j =>
      by_cases h : i = j
      · subst h; simp
      · simp [darbouxBracket_X_inr_X_inl_of_ne h, darbouxBracket_X_inl_X_inr_of_ne h]
    | inr j => simp

/-- The inverse `(darbouxFourierEquiv R ι).symm` of the symplectic Fourier automorphism is a
Poisson `R`-algebra morphism. -/
theorem isPoissonAlgHom_darbouxFourierEquiv_symm (R ι : Type*) [CommRing R] :
    LinearMap.IsPoissonAlgHom (darbouxBracket R ι) (darbouxBracket R ι)
      (darbouxFourierEquiv R ι).symm.toAlgHom :=
  (isPoissonAlgHom_darbouxFourierEquiv R ι).symm_of_algEquiv

/-- Over any commutative ring `R` with no additive torsion (`n ≥ 1` and `n • r = 0` imply
`r = 0`), the Poisson center of `(MvPolynomial (ι ⊕ ι) R, darbouxBracket R ι)` equals the scalar
subalgebra `⊥`. -/
theorem darbouxBracket_poissonCenter_eq_bot_of_nsmul {R ι : Type*} [CommRing R]
    (htors : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃r : R⦄, n • r = 0 → r = 0) :
    (isPoissonBracket_darbouxBracket R ι).poissonCenter = ⊥ := by
  have : HasUniqueDiv R := ⟨fun n hn a b hab ↦
    sub_eq_zero.mp (htors (Nat.one_le_iff_ne_zero.mpr hn) (by rwa [smul_sub, sub_eq_zero]))⟩
  refine le_antisymm (fun f hf ↦ ?_) bot_le
  have hmem := (isPoissonBracket_darbouxBracket R ι).mem_poissonCenter_iff.mp hf
  have hp : ∀ s : ι ⊕ ι, pderiv s f = 0 := fun s ↦ by
    cases s with
    | inl i => rw [← darbouxBracket_X_inr_right]; exact hmem (X (Sum.inr i))
    | inr i =>
      have h0 := hmem (X (Sum.inl i))
      rw [darbouxBracket_X_inl_right, neg_eq_zero] at h0
      exact h0
  rw [eq_C_constantCoeff_of_forall_pderiv_eq_zero hp, Algebra.mem_bot]
  exact ⟨constantCoeff f, DFunLike.congr_fun (algebraMap_eq R (ι ⊕ ι)) (constantCoeff f)⟩

/-- Under `[NoZeroSMulDivisors ℕ R]` (in particular when `[IsDomain R] [CharZero R]` or
`[Field R] [CharZero R]`), the Poisson center of `darbouxBracket R ι` equals `⊥`. -/
theorem darbouxBracket_poissonCenter_eq_bot (R ι : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] :
    (isPoissonBracket_darbouxBracket R ι).poissonCenter = ⊥ :=
  darbouxBracket_poissonCenter_eq_bot_of_nsmul fun _ hn _ hnr ↦
    (smul_eq_zero.mp hnr).resolve_left (Nat.one_le_iff_ne_zero.mp hn)

/-- Explicit `R`-algebra isomorphism `Z_Pois(R[q_i, p_i]) ≃ₐ[R] R` under the torsion-freeness
hypothesis `∀ n ≥ 1, ∀ r : R, n • r = 0 → r = 0`, given forward by `constantCoeff` and backward
by `Algebra.ofId`. -/
noncomputable def darbouxPoissonCenterEquivOfNsmul {R ι : Type*} [CommRing R]
    (htors : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃r : R⦄, n • r = 0 → r = 0) :
    (isPoissonBracket_darbouxBracket R ι).poissonCenter ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    ((aeval 0).comp (isPoissonBracket_darbouxBracket R ι).poissonCenter.val)
    (Algebra.ofId R (isPoissonBracket_darbouxBracket R ι).poissonCenter)
    (AlgHom.ext fun r ↦ by simp)
    (AlgHom.ext fun f ↦ Subtype.ext <| by
      have hf : f.val ∈ (⊥ : Subalgebra R (MvPolynomial (ι ⊕ ι) R)) :=
        darbouxBracket_poissonCenter_eq_bot_of_nsmul htors ▸ f.property
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hf
      change algebraMap R (MvPolynomial (ι ⊕ ι) R) (aeval 0 f.val) = f.val
      rw [← hr]; simp)

/-- Forward evaluation of `darbouxPoissonCenterEquivOfNsmul` returns `constantCoeff f`. -/
@[simp, grind =]
theorem darbouxPoissonCenterEquivOfNsmul_apply {R ι : Type*} [CommRing R]
    (htors : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃r : R⦄, n • r = 0 → r = 0)
    (f : (isPoissonBracket_darbouxBracket R ι).poissonCenter) :
    darbouxPoissonCenterEquivOfNsmul htors f = constantCoeff f.val := by
  change aeval 0 f.val = constantCoeff f.val
  simp [aeval_def]

/-- Coercion of `(darbouxPoissonCenterEquivOfNsmul htors).symm r` to `MvPolynomial` is `C r`. -/
@[simp, grind =]
theorem coe_darbouxPoissonCenterEquivOfNsmul_symm_apply {R ι : Type*} [CommRing R]
    (htors : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃r : R⦄, n • r = 0 → r = 0) (r : R) :
    (((darbouxPoissonCenterEquivOfNsmul htors).symm r :
      (isPoissonBracket_darbouxBracket R ι).poissonCenter) : MvPolynomial (ι ⊕ ι) R) = C r :=
  DFunLike.congr_fun (algebraMap_eq R (ι ⊕ ι)) r

/-- Canonical `R`-algebra isomorphism `Z_Pois(R[q_i, p_i]) ≃ₐ[R] R` under
`[NoZeroSMulDivisors ℕ R]`. -/
noncomputable def darbouxPoissonCenterEquiv (R ι : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] :
    (isPoissonBracket_darbouxBracket R ι).poissonCenter ≃ₐ[R] R :=
  darbouxPoissonCenterEquivOfNsmul fun _ hn _ hnr ↦
    (smul_eq_zero.mp hnr).resolve_left (Nat.one_le_iff_ne_zero.mp hn)

/-- Forward evaluation of `darbouxPoissonCenterEquiv` returns `constantCoeff f`. -/
@[simp, grind =]
theorem darbouxPoissonCenterEquiv_apply {R ι : Type*} [CommRing R] [NoZeroSMulDivisors ℕ R]
    (f : (isPoissonBracket_darbouxBracket R ι).poissonCenter) :
    darbouxPoissonCenterEquiv R ι f = constantCoeff f.val :=
  darbouxPoissonCenterEquivOfNsmul_apply _ f

/-- Coercion of `(darbouxPoissonCenterEquiv R ι).symm r` to `MvPolynomial` is `C r`. -/
@[simp, grind =]
theorem coe_darbouxPoissonCenterEquiv_symm_apply {R ι : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] (r : R) :
    (((darbouxPoissonCenterEquiv R ι).symm r :
      (isPoissonBracket_darbouxBracket R ι).poissonCenter) : MvPolynomial (ι ⊕ ι) R) = C r :=
  DFunLike.congr_fun (algebraMap_eq R (ι ⊕ ι)) r

/-- Over any field `K` of characteristic zero and any index type `ι`, the polynomial algebra
`MvPolynomial (ι ⊕ ι) K` equipped with `darbouxBracket K ι` is Poisson-simple. -/
theorem isPoissonSimple_darbouxBracket (K ι : Type*) [Field K] [CharZero K] :
    (darbouxBracket K ι).IsPoissonSimple := by
  rw [LinearMap.isPoissonSimple_iff]
  refine ⟨inferInstance, fun I hI ↦ or_iff_not_imp_left.mpr fun hIne ↦ ?_⟩
  have hI' := (LinearMap.isPoissonIdeal_iff _ I).mp hI
  obtain ⟨f₀, hf₀I, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  have hrec : ∀ (d : ℕ) (f : MvPolynomial (ι ⊕ ι) K),
      f.totalDegree = d → f ∈ I → f ≠ 0 → I = ⊤ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro f hdeg hfI hf0
      by_cases hall : ∀ s : ι ⊕ ι, pderiv s f = 0
      · have hC := eq_C_constantCoeff_of_forall_pderiv_eq_zero hall
        have hc0 : constantCoeff f ≠ 0 := fun hc ↦ hf0 (by rw [hC, hc, map_zero])
        rw [hC] at hfI
        exact Ideal.eq_top_of_isUnit_mem I hfI ((IsUnit.mk0 (constantCoeff f) hc0).map C)
      · push Not at hall
        obtain ⟨s, hs0⟩ := hall
        have hd_pos : 1 ≤ d := by
          by_contra! hd0
          have hd0' : d = 0 := by omega
          have hC := totalDegree_eq_zero_iff_eq_C.mp (hdeg.trans hd0')
          exact hs0 (by rw [hC, pderiv_C])
        have hdeg_lt : (pderiv s f).totalDegree < d := by
          have hle := totalDegree_pderiv_le s f
          omega
        have hmem : pderiv s f ∈ I := by
          cases s with
          | inl i =>
            rw [← darbouxBracket_X_inr_right, (isPoissonBracket_darbouxBracket K ι).skew]
            exact I.neg_mem (hI' (X (Sum.inr i)) f hfI)
          | inr i =>
            rw [← darbouxBracket_X_inl_left]
            exact hI' (X (Sum.inl i)) f hfI
        exact ih (pderiv s f).totalDegree hdeg_lt (pderiv s f) rfl hmem hs0
  exact hrec f₀.totalDegree f₀ rfl hf₀I hf₀0

private lemma X_pow_mem_poissonCenter_darbouxBracket {R ι : Type*} [CommRing R] (p : ℕ)
    [CharP R p] (s : ι ⊕ ι) :
    (X s : MvPolynomial (ι ⊕ ι) R) ^ p ∈ (isPoissonBracket_darbouxBracket R ι).poissonCenter := by
  let hB := isPoissonBracket_darbouxBracket R ι
  rw [hB.mem_poissonCenter_iff]
  intro g
  rw [hB.skew, ← hB.hamiltonianDerivation_apply, (hB.hamiltonianDerivation g).leibniz_pow,
    nsmul_eq_mul, ← map_natCast (algebraMap R (MvPolynomial (ι ⊕ ι) R)),
    CharP.cast_eq_zero R p, map_zero, zero_mul, neg_zero]

/-- In characteristic `p`, `q_i ^ p = X (Sum.inl i) ^ p` belongs to the Poisson center of
`darbouxBracket R ι`. -/
theorem X_inl_pow_mem_poissonCenter_darbouxBracket {R ι : Type*} [CommRing R] (p : ℕ)
    [CharP R p] (i : ι) :
    (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) ^ p ∈
      (isPoissonBracket_darbouxBracket R ι).poissonCenter :=
  X_pow_mem_poissonCenter_darbouxBracket p (Sum.inl i)

/-- In characteristic `p`, `p_i ^ p = X (Sum.inr i) ^ p` belongs to the Poisson center of
`darbouxBracket R ι`. -/
theorem X_inr_pow_mem_poissonCenter_darbouxBracket {R ι : Type*} [CommRing R] (p : ℕ)
    [CharP R p] (i : ι) :
    (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ p ∈
      (isPoissonBracket_darbouxBracket R ι).poissonCenter :=
  X_pow_mem_poissonCenter_darbouxBracket p (Sum.inr i)

private lemma isPoissonIdeal_span_X_pow_and_ne_bot_ne_top {R ι : Type*} [CommRing R]
    [Nontrivial R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (s : ι ⊕ ι) :
    (darbouxBracket R ι).IsPoissonIdeal (Ideal.span {(X s : MvPolynomial (ι ⊕ ι) R) ^ p}) ∧
      (Ideal.span {(X s : MvPolynomial (ι ⊕ ι) R) ^ p} : Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊥ ∧
      (Ideal.span {(X s : MvPolynomial (ι ⊕ ι) R) ^ p} : Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊤ := by
  refine ⟨(isPoissonBracket_darbouxBracket R ι).isPoissonIdeal_span_singleton_of_mem_poissonCenter
      (X_pow_mem_poissonCenter_darbouxBracket p s), fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · classical
    have h0 : (X s : MvPolynomial (ι ⊕ ι) R) ^ p = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    have hc := congrArg (fun q ↦ q.coeff (Finsupp.single s p)) h0
    simp only [X_pow_eq_monomial, coeff_monomial, ↓reduceIte] at hc
    exact one_ne_zero (α := R) hc
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (htop ▸ Submodule.mem_top : (1 : MvPolynomial (ι ⊕ ι) R) ∈ _)
    have hc := congrArg constantCoeff hq
    rw [map_one, map_mul, map_pow, constantCoeff_X, zero_pow hp.out.ne_zero, zero_mul] at hc
    exact one_ne_zero hc

/-- Over any nontrivial commutative ring `R` of prime characteristic `p`, `Ideal.span {q_i ^ p}`
is a nonzero proper Poisson ideal of `(MvPolynomial (ι ⊕ ι) R, darbouxBracket R ι)`. -/
theorem isPoissonIdeal_span_X_inl_pow_darbouxBracket {R ι : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (i : ι) :
    (darbouxBracket R ι).IsPoissonIdeal
        (Ideal.span {(X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) ^ p}) ∧
      (Ideal.span {(X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) ^ p} :
        Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊥ ∧
      (Ideal.span {(X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) ^ p} :
        Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊤ :=
  isPoissonIdeal_span_X_pow_and_ne_bot_ne_top p (Sum.inl i)

/-- Over any nontrivial commutative ring `R` of prime characteristic `p`, `Ideal.span {p_i ^ p}`
is a nonzero proper Poisson ideal of `(MvPolynomial (ι ⊕ ι) R, darbouxBracket R ι)`. -/
theorem isPoissonIdeal_span_X_inr_pow_darbouxBracket {R ι : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (i : ι) :
    (darbouxBracket R ι).IsPoissonIdeal
        (Ideal.span {(X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ p}) ∧
      (Ideal.span {(X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ p} :
        Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊥ ∧
      (Ideal.span {(X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ p} :
        Ideal (MvPolynomial (ι ⊕ ι) R)) ≠ ⊤ :=
  isPoissonIdeal_span_X_pow_and_ne_bot_ne_top p (Sum.inr i)

/-- Over any nontrivial commutative ring `R` of prime characteristic `p` and nonempty index set
`[Nonempty ι]`, `(MvPolynomial (ι ⊕ ι) R, darbouxBracket R ι)` is not Poisson-simple. -/
theorem not_isPoissonSimple_darbouxBracket_of_charP (R ι : Type*) [CommRing R] [Nontrivial R]
    [Nonempty ι] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ¬ (darbouxBracket R ι).IsPoissonSimple := fun hsimp ↦ by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨hI, hbot, htop⟩ := isPoissonIdeal_span_X_inl_pow_darbouxBracket (R := R) p i
  exact (hsimp.eq_bot_or_eq_top hI).elim hbot htop

end DarbouxSymmetryAndCenter

end Darboux

end MvPolynomial

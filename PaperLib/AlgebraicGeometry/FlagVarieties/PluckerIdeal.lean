module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Alternating Plücker Coordinates, Quadratic Relations, and Affine Chart Reconstruction

Constructs signed Plücker variables and the quadratic Plücker ideal over any commutative ring `R`,
proving universal Plücker vanishing and the dehomogenized chart isomorphism on `D₊(p_{J₀})`.

## Main declarations

- `Module.Grassmannian.pluckerSortingPerm`, `Module.Grassmannian.signedPluckerVar`:
  sorting permutation and alternating signed Plücker variables `p_σ`.
- `Module.Grassmannian.pluckerQuadric`, `Module.Grassmannian.pluckerIdeal`:
  homogeneous degree-`2` quadratic Plücker polynomials and the universal Plücker ideal.
- `Module.Grassmannian.signedPluckerVar_comp_perm`,
  `Module.Grassmannian.aeval_plucker_signedPluckerVar`,
  `Module.Grassmannian.aeval_plucker_pluckerQuadric`:
  alternating symmetry, minor evaluation, and universal quadratic Plücker vanishing.
- `Module.Grassmannian.PluckerChartIdx`, `Module.Grassmannian.pluckerChartMatrix`,
  `Module.Grassmannian.dehomogPluckerIdeal`:
  affine chart coordinates, universal normalized chart matrix, and dehomogenized Plücker ideal.
- `Module.Grassmannian.dehomogPluckerQuotientAlgEquiv`,
  `Module.Grassmannian.isClosedImmersion_spec_pluckerChartOpenToAffineAlgHom`:
  dehomogenized chart coordinate isomorphism and closed subscheme immersion into `D₊(p_{J₀})`.
-/

public section

namespace Module.Grassmannian

/-! ### Alternating signed Plücker variables and the universal Plücker ideal -/

section SignedPlucker

variable {ι : Type*} [LinearOrder ι] {k m : ℕ}

/-- Given an injective tuple `σ : Fin k → ι`, `pluckerSortingPerm h` is the unique permutation
`π : Equiv.Perm (Fin k)` satisfying
`σ = Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩) ∘ π`. -/
noncomputable def pluckerSortingPerm {σ : Fin k → ι} (h : Function.Injective σ) :
    Equiv.Perm (Fin k) :=
  let I : Set.powersetCard ι k := Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩
  let τ := Set.powersetCard.ofFinEmbEquiv.symm I
  (Equiv.ofInjective σ h).trans
    ((Set.equivOfEq (Set.ext fun x ↦ by
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
        Set.powersetCard.mem_ofFinEmb_iff_mem_range]; rfl)).trans
      (Equiv.ofInjective τ τ.injective).symm)

/-- Applying the strictly increasing enumeration of the image of `σ` to `pluckerSortingPerm h j`
recovers `σ j`. -/
@[simp]
theorem ofFinEmbEquiv_symm_apply_pluckerSortingPerm {σ : Fin k → ι} (h : Function.Injective σ)
    (j : Fin k) :
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)
      (pluckerSortingPerm h j) = σ j := by
  simp [pluckerSortingPerm, Equiv.apply_ofInjective_symm]

/-- Composing the strictly increasing enumeration of the image of `σ` with `pluckerSortingPerm h`
recovers `σ`. -/
@[simp]
theorem ofFinEmbEquiv_symm_comp_pluckerSortingPerm {σ : Fin k → ι} (h : Function.Injective σ) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)) ∘
      ⇑(pluckerSortingPerm h) = σ :=
  funext (ofFinEmbEquiv_symm_apply_pluckerSortingPerm h)

/-- Characterization of `pluckerSortingPerm h` by the sorting identity `τ_I ∘ π = σ`. -/
theorem pluckerSortingPerm_eq_iff {σ : Fin k → ι} (h : Function.Injective σ)
    (π : Equiv.Perm (Fin k)) :
    pluckerSortingPerm h = π ↔
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)) ∘ ⇑π = σ := by
  refine ⟨fun hπ ↦ hπ ▸ ofFinEmbEquiv_symm_comp_pluckerSortingPerm h, fun hπ ↦ ?_⟩
  refine Equiv.ext fun j ↦ ?_
  apply (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)).injective
  rw [ofFinEmbEquiv_symm_apply_pluckerSortingPerm]
  exact (congr_fun hπ j).symm

/-- For `σ : Fin k → ι`, `signedPluckerVar R σ` is the alternating signed Plücker variable
`p_σ ∈ R[p_I : I ∈ Set.powersetCard ι k]`: it vanishes when `σ` is not injective, and equals
`sgn(π) • X I` when `σ` is injective with image `I` and sorting permutation `π`. -/
noncomputable def signedPluckerVar (R : Type*) [CommRing R] (σ : Fin k → ι) :
    MvPolynomial (Set.powersetCard ι k) R := by
  classical
  exact if h : Function.Injective σ then
    (Equiv.Perm.sign (pluckerSortingPerm h) : ℤ) •
      MvPolynomial.X (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)
  else 0

/-- Definitional formula for `signedPluckerVar R σ` for any `Decidable (Function.Injective σ)`
instance. -/
theorem signedPluckerVar_def (R : Type*) [CommRing R] {σ : Fin k → ι}
    [Decidable (Function.Injective σ)] :
    signedPluckerVar R σ =
      if h : Function.Injective σ then
        (Equiv.Perm.sign (pluckerSortingPerm h) : ℤ) •
          MvPolynomial.X (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)
      else 0 := by
  rw [signedPluckerVar]
  congr

/-- A signed Plücker variable vanishes when the index tuple `σ` is not injective. -/
@[simp]
theorem signedPluckerVar_of_not_injective (R : Type*) [CommRing R] {σ : Fin k → ι}
    (h : ¬Function.Injective σ) :
    signedPluckerVar R σ = 0 := by
  classical
  rw [signedPluckerVar_def]
  simp only [h, ↓reduceDIte]

/-- Base-change compatibility of `signedPluckerVar` along a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_signedPluckerVar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (σ : Fin k → ι) :
    MvPolynomial.map f (signedPluckerVar R σ) = signedPluckerVar S σ := by
  classical
  rw [signedPluckerVar_def, signedPluckerVar_def]
  split_ifs with h
  · rw [map_zsmul, MvPolynomial.map_X]
  · exact map_zero _

/-- If `σ = τ_I ∘ π` for `I : Set.powersetCard ι k` and `π : Equiv.Perm (Fin k)`, then
`signedPluckerVar R σ = (Equiv.Perm.sign π : ℤ) • MvPolynomial.X I`. -/
theorem signedPluckerVar_eq_sign_smul_X (R : Type*) [CommRing R] {σ : Fin k → ι}
    {I : Set.powersetCard ι k} {π : Equiv.Perm (Fin k)}
    (hσ : σ = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) ∘ ⇑π) :
    signedPluckerVar R σ = (Equiv.Perm.sign π : ℤ) • MvPolynomial.X I := by
  classical
  have hinj : Function.Injective σ := by
    rw [hσ]
    exact (Set.powersetCard.ofFinEmbEquiv.symm I).injective.comp π.injective
  have hI : Set.powersetCard.ofFinEmb k ι ⟨σ, hinj⟩ = I :=
    SetLike.ext fun x ↦ by
      rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      change x ∈ Set.range σ ↔ _
      rw [hσ, Set.range_comp, π.surjective.range_eq, Set.image_univ]
  have hπ : pluckerSortingPerm hinj = π := by
    rw [pluckerSortingPerm_eq_iff, hI]
    exact hσ.symm
  rw [signedPluckerVar_def]
  simp only [hinj, ↓reduceDIte, hI, hπ]

/-- The signed Plücker variable of the strictly increasing enumeration of `I` equals
`MvPolynomial.X I`. -/
@[simp]
theorem signedPluckerVar_ofFinEmbEquiv_symm (R : Type*) [CommRing R]
    (I : Set.powersetCard ι k) :
    signedPluckerVar R ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) = MvPolynomial.X I := by
  simpa using signedPluckerVar_eq_sign_smul_X R (σ := ⇑(Set.powersetCard.ofFinEmbEquiv.symm I))
    (I := I) (π := 1) rfl

/-- When `σ : Fin k → ι` is strictly monotone, its signed Plücker variable is the unsigned generator
`MvPolynomial.X (Set.powersetCard.ofFinEmb k ι ⟨σ, hσ.injective⟩)`. -/
theorem signedPluckerVar_of_strictMono (R : Type*) [CommRing R] {σ : Fin k → ι}
    (hσ : StrictMono σ) :
    signedPluckerVar R σ =
      MvPolynomial.X (Set.powersetCard.ofFinEmb k ι ⟨σ, hσ.injective⟩) := by
  let e : Fin k ↪o ι := OrderEmbedding.ofStrictMono σ hσ
  have he : Set.powersetCard.ofFinEmb k ι ⟨σ, hσ.injective⟩ =
      Set.powersetCard.ofFinEmbEquiv e := rfl
  have hsymm : ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv e)) = σ := by
    rw [Equiv.symm_apply_apply]
    rfl
  rw [he, ← hsymm, signedPluckerVar_ofFinEmbEquiv_symm]

/-- Every signed Plücker variable is homogeneous of degree `1` (including `0` when `σ` is not
injective). -/
theorem isHomogeneous_signedPluckerVar (R : Type*) [CommRing R] (σ : Fin k → ι) :
    (signedPluckerVar R σ).IsHomogeneous 1 := by
  classical
  rw [signedPluckerVar_def]
  split_ifs with h
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (pluckerSortingPerm h)) with hsign | hsign
    · simp only [hsign, Units.val_one, one_smul]
      exact MvPolynomial.isHomogeneous_X R _
    · simp only [hsign, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact (MvPolynomial.isHomogeneous_X R _).neg
  · exact MvPolynomial.isHomogeneous_zero (Set.powersetCard ι k) R 1

/-- Alternating permutation symmetry of signed Plücker variables: permuting `σ` by `ρ` multiplies
`signedPluckerVar R σ` by `Equiv.Perm.sign ρ`. -/
theorem signedPluckerVar_comp_perm (R : Type*) [CommRing R] (σ : Fin k → ι)
    (ρ : Equiv.Perm (Fin k)) :
    signedPluckerVar R (σ ∘ ⇑ρ) = (Equiv.Perm.sign ρ : ℤ) • signedPluckerVar R σ := by
  by_cases h : Function.Injective σ
  · let I := Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩
    let π := pluckerSortingPerm h
    have hσ : σ = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) ∘ ⇑π :=
      (ofFinEmbEquiv_symm_comp_pluckerSortingPerm h).symm
    have hσρ : σ ∘ ⇑ρ = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) ∘ ⇑(π * ρ) := by
      ext j
      simp [hσ]
    rw [signedPluckerVar_eq_sign_smul_X R hσρ, signedPluckerVar_eq_sign_smul_X R hσ,
      map_mul, Units.val_mul, mul_comm, mul_smul]
  · have hρ : ¬Function.Injective (σ ∘ ⇑ρ) := fun hinj ↦ h <| by
      intro a b hab
      exact ρ.symm.injective (hinj (by simp [hab]))
    rw [signedPluckerVar_of_not_injective R h, signedPluckerVar_of_not_injective R hρ, smul_zero]

/-- A signed Plücker variable vanishes whenever `σ` takes equal values at distinct indices. -/
theorem signedPluckerVar_eq_zero_of_eq (R : Type*) [CommRing R] {σ : Fin k → ι} {a b : Fin k}
    (hab : a ≠ b) (hσ : σ a = σ b) :
    signedPluckerVar R σ = 0 :=
  signedPluckerVar_of_not_injective R fun hinj ↦ hab (hinj hσ)

/-- Evaluating `signedPluckerVar R σ` at the Plücker coordinates `TauCeti.plucker x` of any
`(k × ι)`-matrix `x` over an `R`-algebra `S` recovers the minor `det (x i (σ j))`. -/
@[simp]
theorem aeval_plucker_signedPluckerVar {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin k → ι → S) (σ : Fin k → ι) :
    MvPolynomial.aeval (TauCeti.plucker x) (signedPluckerVar R σ) =
      (Matrix.of fun i j ↦ x i (σ j)).det := by
  by_cases h : Function.Injective σ
  · let I := Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩
    let τ := Set.powersetCard.ofFinEmbEquiv.symm I
    let π := pluckerSortingPerm h
    have hσ : σ = ⇑τ ∘ ⇑π := (ofFinEmbEquiv_symm_comp_pluckerSortingPerm h).symm
    have hmat : (Matrix.of fun i j ↦ x i (σ j)) =
        (Matrix.of fun i j ↦ x i (τ j)).submatrix id π := by
      ext i j
      simp [hσ]
    rw [signedPluckerVar_eq_sign_smul_X R hσ, map_zsmul, MvPolynomial.aeval_X,
      TauCeti.plucker_apply, hmat, Matrix.det_permute', zsmul_eq_mul]
  · rw [signedPluckerVar_of_not_injective R h, map_zero]
    obtain ⟨a, b, hσab, hab⟩ := Function.not_injective_iff.mp h
    exact (Matrix.det_zero_of_column_eq hab fun i ↦ by simp [hσab]).symm

/-- The homogeneous degree-`2` quadratic Plücker polynomial `Q_{A, B}` associated with tuples
`A : Fin m → ι` and `B : Fin (m + 2) → ι`. -/
noncomputable def pluckerQuadric (R : Type*) [CommRing R] (A : Fin m → ι)
    (B : Fin (m + 2) → ι) : MvPolynomial (Set.powersetCard ι (m + 1)) R :=
  ∑ r : Fin (m + 2),
    (-1) ^ (r : ℕ) * signedPluckerVar R (Fin.snoc A (B r)) * signedPluckerVar R (B ∘ r.succAbove)

/-- Definitional expansion of the quadratic Plücker polynomial `pluckerQuadric R A B`. -/
theorem pluckerQuadric_def (R : Type*) [CommRing R] (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    pluckerQuadric R A B =
      ∑ r : Fin (m + 2),
        (-1) ^ (r : ℕ) * signedPluckerVar R (Fin.snoc A (B r)) *
          signedPluckerVar R (B ∘ r.succAbove) := by
  rfl

/-- Every quadratic Plücker polynomial `pluckerQuadric R A B` is homogeneous of degree `2`. -/
theorem isHomogeneous_pluckerQuadric (R : Type*) [CommRing R] (A : Fin m → ι)
    (B : Fin (m + 2) → ι) :
    (pluckerQuadric R A B).IsHomogeneous 2 := by
  rw [pluckerQuadric_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
  have hsign : ((-1 : MvPolynomial (Set.powersetCard ι (m + 1)) R) ^ (r : ℕ)).IsHomogeneous 0 := by
    rw [← map_one (MvPolynomial.C (R := R) (σ := Set.powersetCard ι (m + 1))), ← map_neg,
      ← map_pow]
    exact MvPolynomial.isHomogeneous_C _ _
  simpa using (hsign.mul (isHomogeneous_signedPluckerVar R _)).mul
    (isHomogeneous_signedPluckerVar R _)

end SignedPlucker

/-- The universal Plücker ideal `I_Pl(R, ι, m + 1)` generated by all quadratic Plücker polynomials
`pluckerQuadric R A B`. -/
noncomputable def pluckerIdeal (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] (m : ℕ) :
    Ideal (MvPolynomial (Set.powersetCard ι (m + 1)) R) :=
  Ideal.span {q | ∃ (A : Fin m → ι) (B : Fin (m + 2) → ι), pluckerQuadric R A B = q}

/-- Definitional formula for `pluckerIdeal R ι m` as the ideal generated by all
`pluckerQuadric R A B`. -/
theorem pluckerIdeal_def (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] (m : ℕ) :
    pluckerIdeal R ι m =
      Ideal.span {q | ∃ (A : Fin m → ι) (B : Fin (m + 2) → ι), pluckerQuadric R A B = q} := by
  rfl

section PluckerQuadricVanishing

variable {ι : Type*} [LinearOrder ι] {m : ℕ}

/-- Every quadratic Plücker polynomial `pluckerQuadric R A B` belongs to `pluckerIdeal R ι m`. -/
theorem pluckerQuadric_mem_pluckerIdeal {R : Type*} [CommRing R] (A : Fin m → ι)
    (B : Fin (m + 2) → ι) :
    pluckerQuadric R A B ∈ pluckerIdeal R ι m :=
  Ideal.subset_span ⟨A, B, rfl⟩

/-- Ideal inclusion criterion for `pluckerIdeal R ι m` in terms of its quadratic generators. -/
@[simp]
theorem pluckerIdeal_le_iff {R : Type*} [CommRing R]
    {J : Ideal (MvPolynomial (Set.powersetCard ι (m + 1)) R)} :
    pluckerIdeal R ι m ≤ J ↔ ∀ (A : Fin m → ι) (B : Fin (m + 2) → ι), pluckerQuadric R A B ∈ J := by
  rw [pluckerIdeal_def, Ideal.span_le]
  constructor
  · exact fun h A B ↦ h ⟨A, B, rfl⟩
  · rintro h _ ⟨A, B, rfl⟩
    exact h A B

/-- Universal quadratic Plücker vanishing: evaluating any quadratic Plücker polynomial
`pluckerQuadric R A B` at `TauCeti.plucker x` yields `0` for every matrix `x` over any
`R`-algebra `S`. -/
@[simp]
theorem aeval_plucker_pluckerQuadric {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin (m + 1) → ι → S) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (TauCeti.plucker x) (pluckerQuadric R A B) = 0 := by
  let D : (Fin (m + 1) → S) [⋀^Fin (m + 1)]→ₗ[S] S := Matrix.detRowAlternating
  let w : Fin m → Fin (m + 1) → S := fun t i ↦ x i (A t)
  let w₀ : Fin (m + 1) → Fin (m + 1) → S :=
    Fin.snoc (α := fun _ ↦ Fin (m + 1) → S) w 0
  let φ : (Fin (m + 1) → S) →ₗ[S] S := D.toMultilinearMap.toLinearMap w₀ (Fin.last m)
  let f : (Fin (m + 1) → S) →ₗ[S] ((Fin (m + 1) → S) [⋀^Fin (m + 1)]→ₗ[S] S) :=
    LinearMap.smulRight φ D
  have hzero : AlternatingMap.alternatizeUncurryFin f = 0 :=
    Module.Basis.ext_alternating (Pi.basisFun S (Fin (m + 1))) fun idx hidx ↦
      absurd (Fintype.card_le_of_injective idx hidx) (by simp)
  let u : Fin (m + 2) → Fin (m + 1) → S := fun r i ↦ x i (B r)
  have hu := AlternatingMap.congr_fun hzero u
  rw [AlternatingMap.alternatizeUncurryFin_apply, zero_apply] at hu
  rw [pluckerQuadric_def, map_sum, ← hu]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsnoc : Function.update w₀ (Fin.last m) (u r) =
      Fin.snoc (α := fun _ ↦ Fin (m + 1) → S) w (u r) := by
    ext j i
    refine Fin.lastCases ?_ ?_ j <;> simp [w₀]
  have hdet₁ : φ (u r) =
      (Matrix.of fun i j ↦ x i (Fin.snoc (α := fun _ ↦ ι) A (B r) j)).det := by
    change D (Function.update w₀ (Fin.last m) (u r)) = _
    rw [hsnoc]
    change (Matrix.of (Fin.snoc (α := fun _ ↦ Fin (m + 1) → S) w (u r))).det = _
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    refine Fin.lastCases ?_ ?_ j <;> simp [w, u]
  have hdet₂ : D (r.removeNth u) = (Matrix.of fun i j ↦ x i (B (r.succAbove j))).det := by
    change (Matrix.of (r.removeNth u)).det = _
    rw [← Matrix.det_transpose]
    rfl
  simp only [map_mul, map_pow, map_neg, map_one, aeval_plucker_signedPluckerVar, f,
    LinearMap.smulRight_apply, smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, hdet₁, hdet₂, mul_assoc, Function.comp_apply]

/-- For any `R`-algebra `S`, the universal Plücker ideal `pluckerIdeal R ι m` lies in the kernel of
evaluation at `TauCeti.plucker x` for every `((m + 1) × ι)`-matrix `x` over `S`. -/
theorem pluckerIdeal_le_ker_aeval_plucker {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin (m + 1) → ι → S) :
    pluckerIdeal R ι m ≤ RingHom.ker (MvPolynomial.aeval (TauCeti.plucker x)).toRingHom :=
  pluckerIdeal_le_iff.mpr fun A B ↦ aeval_plucker_pluckerQuadric x A B

end PluckerQuadricVanishing

/-- Over a nontrivial commutative ring `R`, the Plücker ideal is proper
(`1 ∉ pluckerIdeal R ι m`). -/
theorem one_notMem_pluckerIdeal (R : Type*) [CommRing R] [Nontrivial R] (ι : Type*)
    [LinearOrder ι] (m : ℕ) :
    (1 : MvPolynomial (Set.powersetCard ι (m + 1)) R) ∉ pluckerIdeal R ι m := by
  intro h1
  have hker := pluckerIdeal_le_ker_aeval_plucker (R := R) (0 : Fin (m + 1) → ι → R) h1
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at hker
  exact one_ne_zero hker

/-- The classical Klein quadric `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12}` in
`pluckerIdeal ℤ (Fin 4) 1` is nonzero, while `1 ∉ pluckerIdeal ℤ (Fin 4) 1`. -/
theorem pluckerQuadric_klein_ne_zero_and_one_notMem :
    pluckerQuadric ℤ (![0] : Fin 1 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4) ∈
        pluckerIdeal ℤ (Fin 4) 1 ∧
      pluckerQuadric ℤ (![0] : Fin 1 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4) ≠ 0 ∧
      (1 : MvPolynomial (Set.powersetCard (Fin 4) 2) ℤ) ∉ pluckerIdeal ℤ (Fin 4) 1 := by
  classical
  refine ⟨pluckerQuadric_mem_pluckerIdeal _ _, ?_, one_notMem_pluckerIdeal ℤ (Fin 4) 1⟩
  let v : Set.powersetCard (Fin 4) 2 → ℤ := fun I ↦
    if ((0 : Fin 4) ∈ I ∧ (1 : Fin 4) ∈ I) ∨ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) then 1 else 0
  intro hzero
  have hev : MvPolynomial.aeval v
      (pluckerQuadric ℤ (![0] : Fin 1 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)) = 0 := by
    rw [hzero, map_zero]
  rw [pluckerQuadric_def, Fin.sum_univ_three] at hev
  have hs0a : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 0) = ![0, 1] := by decide
  have hs0b : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (0 : Fin 3).succAbove = ![2, 3] := by decide
  have hs1a : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 1) = ![0, 2] := by decide
  have hs1b : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (1 : Fin 3).succAbove = ![1, 3] := by decide
  have hs2a : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 2) = ![0, 3] := by decide
  have hs2b : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (2 : Fin 3).succAbove = ![1, 2] := by decide
  rw [hs0a, hs0b, hs1a, hs1b, hs2a, hs2b,
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![0, 1] : Fin 2 → Fin 4)),
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![2, 3] : Fin 2 → Fin 4)),
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![0, 2] : Fin 2 → Fin 4)),
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![1, 3] : Fin 2 → Fin 4)),
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![0, 3] : Fin 2 → Fin 4)),
    signedPluckerVar_of_strictMono ℤ (by decide : StrictMono (![1, 2] : Fin 2 → Fin 4))] at hev
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, map_add, map_mul,
    map_neg, map_one, MvPolynomial.aeval_X] at hev
  dsimp only [v] at hev
  simp only [Set.powersetCard.mem_ofFinEmb_iff_mem_range, Function.Embedding.coeFn_mk] at hev
  have hor01 : ((0 : Fin 4) ∈ Set.range (![0, 1] : Fin 2 → Fin 4) ∧
      (1 : Fin 4) ∈ Set.range (![0, 1] : Fin 2 → Fin 4)) ∨
      ((2 : Fin 4) ∈ Set.range (![0, 1] : Fin 2 → Fin 4) ∧
      (3 : Fin 4) ∈ Set.range (![0, 1] : Fin 2 → Fin 4)) := Or.inl ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hor23 : ((0 : Fin 4) ∈ Set.range (![2, 3] : Fin 2 → Fin 4) ∧
      (1 : Fin 4) ∈ Set.range (![2, 3] : Fin 2 → Fin 4)) ∨
      ((2 : Fin 4) ∈ Set.range (![2, 3] : Fin 2 → Fin 4) ∧
      (3 : Fin 4) ∈ Set.range (![2, 3] : Fin 2 → Fin 4)) := Or.inr ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hnot02 : ¬(((0 : Fin 4) ∈ Set.range (![0, 2] : Fin 2 → Fin 4) ∧
      (1 : Fin 4) ∈ Set.range (![0, 2] : Fin 2 → Fin 4)) ∨
      ((2 : Fin 4) ∈ Set.range (![0, 2] : Fin 2 → Fin 4) ∧
      (3 : Fin 4) ∈ Set.range (![0, 2] : Fin 2 → Fin 4))) := by decide
  have hnot03 : ¬(((0 : Fin 4) ∈ Set.range (![0, 3] : Fin 2 → Fin 4) ∧
      (1 : Fin 4) ∈ Set.range (![0, 3] : Fin 2 → Fin 4)) ∨
      ((2 : Fin 4) ∈ Set.range (![0, 3] : Fin 2 → Fin 4) ∧
      (3 : Fin 4) ∈ Set.range (![0, 3] : Fin 2 → Fin 4))) := by decide
  simp only [hor01, hor23, hnot02, hnot03, ↓reduceIte] at hev
  norm_num at hev

/-! ### Affine chart coordinate isomorphism and closed subscheme immersion -/

section AffineChart

/-- The index type `Fin k × {q : ι // q ∉ (J₀ : Finset ι)}` of affine Grassmannian coordinates on
the standard open chart `D₊(p_{J₀})`. -/
abbrev PluckerChartIdx {ι : Type*} {k : ℕ} (J₀ : Set.powersetCard ι k) : Type _ :=
  Fin k × {q : ι // q ∉ (J₀ : Finset ι)}

/-- For finite `ι`, the affine chart coordinate index set `PluckerChartIdx J₀` has cardinality
`k * (Fintype.card ι - k)`. -/
theorem natCard_pluckerChartIdx {ι : Type*} [Fintype ι] {k : ℕ} (J₀ : Set.powersetCard ι k) :
    Nat.card (PluckerChartIdx J₀) = k * (Fintype.card ι - k) := by
  classical
  rw [Nat.card_prod, Nat.card_fin]
  congr 1
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card {q : ι // q ∉ (J₀ : Finset ι)} = (J₀ : Finset ι)ᶜ.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)
  rw [h, Finset.card_compl, Set.powersetCard.card_eq]

section LinearOrder

variable {ι : Type*} [LinearOrder ι] {k m : ℕ}

/-- The universal normalized `(k × ι)` chart matrix `M^{(J₀)}` over
`MvPolynomial (PluckerChartIdx J₀) R`: its columns on `J₀` form the `k × k` identity matrix, and its
`(s, q)`-entry for `q ∉ J₀` is the coordinate indeterminate `X (s, q)`. -/
noncomputable def pluckerChartMatrix (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι k)
    (s : Fin k) (q : ι) : MvPolynomial (PluckerChartIdx J₀) R := by
  classical
  exact if hq : q ∉ (J₀ : Finset ι) then MvPolynomial.X (s, ⟨q, hq⟩)
    else if Set.powersetCard.ofFinEmbEquiv.symm J₀ s = q then 1 else 0

/-- Definitional formula for `pluckerChartMatrix R J₀ s q` for any decidability instance on
`q ∉ (J₀ : Finset ι)`. -/
theorem pluckerChartMatrix_def (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι k)
    (s : Fin k) (q : ι) [Decidable (q ∉ (J₀ : Finset ι))] :
    pluckerChartMatrix R J₀ s q =
      if hq : q ∉ (J₀ : Finset ι) then MvPolynomial.X (s, ⟨q, hq⟩)
      else if Set.powersetCard.ofFinEmbEquiv.symm J₀ s = q then 1 else 0 := by
  rw [pluckerChartMatrix]
  congr

/-- For `q ∉ J₀`, the `(s, q)`-entry of `pluckerChartMatrix R J₀` is the chart indeterminate
`MvPolynomial.X (s, q)`. -/
@[simp]
theorem pluckerChartMatrix_of_notMem (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι k)
    (s : Fin k) (q : {q : ι // q ∉ (J₀ : Finset ι)}) :
    pluckerChartMatrix R J₀ s q.val = MvPolynomial.X (s, q) := by
  classical
  rw [pluckerChartMatrix_def]
  simp only [q.property, not_false_eq_true, ↓reduceDIte]

/-- Entry formula for `pluckerChartMatrix R J₀ s q` given an explicit proof
`hq : q ∉ (J₀ : Finset ι)`. -/
theorem pluckerChartMatrix_apply_of_notMem (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι k)
    (s : Fin k) {q : ι} (hq : q ∉ (J₀ : Finset ι)) :
    pluckerChartMatrix R J₀ s q = MvPolynomial.X (s, ⟨q, hq⟩) :=
  pluckerChartMatrix_of_notMem R J₀ s ⟨q, hq⟩

/-- On columns indexed by `J₀`, `pluckerChartMatrix R J₀` equals the `k × k` identity matrix. -/
@[simp]
theorem pluckerChartMatrix_ofFinEmbEquiv_symm (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι k) (s t : Fin k) :
    pluckerChartMatrix R J₀ s (Set.powersetCard.ofFinEmbEquiv.symm J₀ t) =
      if s = t then 1 else 0 := by
  classical
  have hmem : Set.powersetCard.ofFinEmbEquiv.symm J₀ t ∈ (J₀ : Finset ι) := by
    rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨t, rfl⟩
  rw [pluckerChartMatrix_def]
  simp only [hmem, not_true_eq_false, ↓reduceDIte,
    (Set.powersetCard.ofFinEmbEquiv.symm J₀).injective.eq_iff]

/-- The `J₀`-Plücker coordinate of the normalized chart matrix `pluckerChartMatrix R J₀` is `1`. -/
@[simp]
theorem plucker_pluckerChartMatrix_self (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι k) :
    TauCeti.plucker (pluckerChartMatrix R J₀) J₀ = 1 := by
  rw [TauCeti.plucker_apply]
  have h1 : (Matrix.of fun i j ↦
      pluckerChartMatrix R J₀ i (Set.powersetCard.ofFinEmbEquiv.symm J₀ j)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [h1, Matrix.det_one]

/-- Evaluating the single-replacement signed Plücker variable
`signedPluckerVar R (Function.update τ_{J₀} s q)` on `TauCeti.plucker (pluckerChartMatrix R J₀)`
recovers the affine chart variable `MvPolynomial.X (s, q)`. -/
theorem aeval_pluckerChartMatrix_signedPluckerVar_update (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι k) (s : Fin k) (q : {q : ι // q ∉ (J₀ : Finset ι)}) :
    MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀))
      (signedPluckerVar R (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) s q.val)) =
      MvPolynomial.X (s, q) := by
  classical
  rw [aeval_plucker_signedPluckerVar, Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
    rw [Finset.prod_eq_single s]
    · simp
    · intro j _ hjs
      simp [Function.update_of_ne hjs]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  · intro σ _ hσ1
    have hex : ∃ j : Fin k, j ≠ s ∧ σ j ≠ j := by
      by_contra! hall
      apply hσ1
      refine Equiv.ext fun j ↦ ?_
      rw [Equiv.Perm.coe_one, id_eq]
      by_cases hjs : j = s
      · subst hjs
        by_contra hσs
        have hfix := hall (σ j) hσs
        exact hσs (σ.injective hfix)
      · exact hall j hjs
    obtain ⟨j, hjs, hσj⟩ := hex
    have hzero : pluckerChartMatrix R J₀ (σ j)
        (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) s q.val j) = 0 := by
      rw [Function.update_of_ne hjs, pluckerChartMatrix_ofFinEmbEquiv_symm]
      simp only [hσj, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hzero), smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-- The dehomogenized Plücker ideal `I_Pl(R, ι, m + 1) ⊔ ⟨X J₀ - 1⟩` cutting out the `J₀`-affine
chart of the Grassmannian inside `D₊(p_{J₀})`. -/
noncomputable def dehomogPluckerIdeal (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    Ideal (MvPolynomial (Set.powersetCard ι (m + 1)) R) :=
  pluckerIdeal R ι m ⊔
    Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)}

/-- Definitional formula for `dehomogPluckerIdeal R J₀`. -/
theorem dehomogPluckerIdeal_def (R : Type*) [CommRing R] (J₀ : Set.powersetCard ι (m + 1)) :
    dehomogPluckerIdeal R J₀ =
      pluckerIdeal R ι m ⊔
        Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)} := by
  rfl

/-- Every quadratic Plücker polynomial `pluckerQuadric R A B` lies in `dehomogPluckerIdeal R J₀`. -/
theorem pluckerQuadric_mem_dehomogPluckerIdeal {R : Type*} [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    pluckerQuadric R A B ∈ dehomogPluckerIdeal R J₀ :=
  Ideal.mem_sup_left (pluckerQuadric_mem_pluckerIdeal A B)

/-- The dehomogenizing relation `MvPolynomial.X J₀ - 1` lies in `dehomogPluckerIdeal R J₀`. -/
theorem X_sub_one_mem_dehomogPluckerIdeal (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    MvPolynomial.X J₀ - 1 ∈ dehomogPluckerIdeal R J₀ :=
  Ideal.mem_sup_right (Ideal.subset_span rfl)

/-- The `J₀`-Plücker coordinate equals `1` in the quotient by `dehomogPluckerIdeal R J₀`. -/
@[simp]
theorem quotient_mk_dehomogPluckerIdeal_X_self (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) (MvPolynomial.X J₀) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact X_sub_one_mem_dehomogPluckerIdeal R J₀

/-- Every quadratic Plücker polynomial vanishes in the quotient by `dehomogPluckerIdeal R J₀`. -/
@[simp]
theorem quotient_mk_dehomogPluckerIdeal_pluckerQuadric (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) (pluckerQuadric R A B) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (pluckerQuadric_mem_dehomogPluckerIdeal J₀ A B)

/-- Plücker evaluation at the normalized chart matrix `pluckerChartMatrix R J₀` annihilates
`dehomogPluckerIdeal R J₀`. -/
theorem dehomogPluckerIdeal_le_ker_aeval_pluckerChartMatrix (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    dehomogPluckerIdeal R J₀ ≤
      RingHom.ker (MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀))).toRingHom := by
  rw [dehomogPluckerIdeal_def]
  refine sup_le (pluckerIdeal_le_ker_aeval_plucker _) ?_
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_sub, map_one, MvPolynomial.aeval_X, plucker_pluckerChartMatrix_self,
    sub_self]

/-- Every polynomial in `dehomogPluckerIdeal R J₀` vanishes when evaluated at
`TauCeti.plucker (pluckerChartMatrix R J₀)`. -/
theorem aeval_pluckerChartMatrix_eq_zero_of_mem_dehomogPluckerIdeal {R : Type*} [CommRing R]
    {J₀ : Set.powersetCard ι (m + 1)} {f : MvPolynomial (Set.powersetCard ι (m + 1)) R}
    (hf : f ∈ dehomogPluckerIdeal R J₀) :
    MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)) f = 0 :=
  RingHom.mem_ker.mp (dehomogPluckerIdeal_le_ker_aeval_pluckerChartMatrix R J₀ hf)

private theorem aeval_pluckerChartMatrix_eq_zero_of_mem_span {R : Type*} [CommRing R]
    {J₀ : Set.powersetCard ι (m + 1)} {f : MvPolynomial (Set.powersetCard ι (m + 1)) R}
    (hf : f ∈ Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)}) :
    MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)) f = 0 :=
  aeval_pluckerChartMatrix_eq_zero_of_mem_dehomogPluckerIdeal <| by
    rw [dehomogPluckerIdeal_def]
    exact Ideal.mem_sup_right hf

/-- The descended `R`-algebra homomorphism from the dehomogenized Plücker quotient ring to the
affine chart polynomial ring `MvPolynomial (PluckerChartIdx J₀) R`. -/
noncomputable def dehomogPluckerToChartAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    (MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸ dehomogPluckerIdeal R J₀) →ₐ[R]
      MvPolynomial (PluckerChartIdx J₀) R :=
  Ideal.Quotient.liftₐ (dehomogPluckerIdeal R J₀)
    (MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)))
    fun _ ha ↦ aeval_pluckerChartMatrix_eq_zero_of_mem_dehomogPluckerIdeal ha

/-- Action of `dehomogPluckerToChartAlgHom R J₀` on a quotient coset. -/
@[simp]
theorem dehomogPluckerToChartAlgHom_mk (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (f : MvPolynomial (Set.powersetCard ι (m + 1)) R) :
    dehomogPluckerToChartAlgHom R J₀ (Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) f) =
      MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)) f := by
  rfl

/-- The inverse `R`-algebra homomorphism sending each affine chart coordinate `X (s, q)` to the
coset of `signedPluckerVar R (Function.update τ_{J₀} s q)`. -/
noncomputable def chartToDehomogPluckerAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    MvPolynomial (PluckerChartIdx J₀) R →ₐ[R]
      (MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸ dehomogPluckerIdeal R J₀) :=
  MvPolynomial.aeval fun p : PluckerChartIdx J₀ ↦
    Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
      (signedPluckerVar R (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.val))

/-- Action of `chartToDehomogPluckerAlgHom R J₀` on an affine chart indeterminate
`MvPolynomial.X p`. -/
@[simp]
theorem chartToDehomogPluckerAlgHom_X (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (p : PluckerChartIdx J₀) :
    chartToDehomogPluckerAlgHom R J₀ (MvPolynomial.X p) =
      Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
        (signedPluckerVar R
          (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.val)) :=
  MvPolynomial.aeval_X _ p

private theorem dehomogPluckerToChartAlgHom_comp_chartToDehomogPluckerAlgHom (R : Type*)
    [CommRing R] (J₀ : Set.powersetCard ι (m + 1)) :
    (dehomogPluckerToChartAlgHom R J₀).comp (chartToDehomogPluckerAlgHom R J₀) =
      AlgHom.id R (MvPolynomial (PluckerChartIdx J₀) R) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  rcases p with ⟨s, q⟩
  rw [AlgHom.comp_apply, chartToDehomogPluckerAlgHom_X, dehomogPluckerToChartAlgHom_mk,
    aeval_pluckerChartMatrix_signedPluckerVar_update, AlgHom.id_apply]

private lemma units_int_smul_mem_range_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) (ε : ℤˣ) (x : A) :
    (ε : ℤ) • x ∈ S ↔ x ∈ S := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [neg_mem_iff]

omit [LinearOrder ι] in
private theorem snoc_injective_of_notMem_range {n : ℕ} {f : Fin n → ι} {x : ι}
    (hf : Function.Injective f) (hx : x ∉ Set.range f) :
    Function.Injective (Fin.snoc (α := fun _ ↦ ι) f x) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd ⟨j', hij.symm⟩ hx
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd ⟨i', hij⟩ hx
    | cast j' =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hf hij)

private theorem quotient_mk_signedPluckerVar_snoc_succAbove_mem_range (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (s : Fin (m + 1)) {q : ι} (hqJ₀ : q ∉ J₀.val) :
    Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
      (signedPluckerVar R
        (Fin.snoc (α := fun _ ↦ ι) ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) q ∘
          s.castSucc.succAbove)) ∈
      (chartToDehomogPluckerAlgHom R J₀).range := by
  classical
  let τ₀ : Fin (m + 1) → ι := ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀)
  have hτ₀_inj : Function.Injective τ₀ := (Set.powersetCard.ofFinEmbEquiv.symm J₀).injective
  have hτ₀_mem : ∀ t, τ₀ t ∈ J₀.val := fun t ↦ by
    rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨t, rfl⟩
  let B : Fin (m + 2) → ι := Fin.snoc (α := fun _ ↦ ι) τ₀ q
  have hB_inj : Function.Injective B :=
    snoc_injective_of_notMem_range hτ₀_inj fun ⟨t, ht⟩ ↦ hqJ₀ (ht ▸ hτ₀_mem t)
  let σ_sq : Fin (m + 1) → ι := Function.update τ₀ s q
  have hσ_sq_inj : Function.Injective σ_sq := by
    intro i j hij
    by_cases his : i = s <;> by_cases hjs : j = s
    · rw [his, hjs]
    · subst his
      simp only [σ_sq, Function.update_self, Function.update_of_ne hjs] at hij
      exact absurd (hij ▸ hτ₀_mem j) hqJ₀
    · subst hjs
      simp only [σ_sq, Function.update_self, Function.update_of_ne his] at hij
      exact absurd (hij.symm ▸ hτ₀_mem i) hqJ₀
    · simp only [σ_sq, Function.update_of_ne his, Function.update_of_ne hjs] at hij
      exact hτ₀_inj hij
  have hBs_inj : Function.Injective (B ∘ s.castSucc.succAbove) :=
    hB_inj.comp Fin.succAbove_right_injective
  have hrange_eq : Set.range (B ∘ s.castSucc.succAbove) = Set.range σ_sq := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      have hne : s.castSucc.succAbove j ≠ s.castSucc := Fin.succAbove_ne s.castSucc j
      change B (s.castSucc.succAbove j) ∈ Set.range σ_sq
      generalize s.castSucc.succAbove j = r at hne ⊢
      induction r using Fin.lastCases with
      | last => exact ⟨s, by simp [σ_sq, B]⟩
      | cast t =>
        have hts : t ≠ s := fun h ↦ hne (congrArg Fin.castSucc h)
        exact ⟨t, by simp [σ_sq, B, Function.update_of_ne hts]⟩
    · rintro ⟨t, rfl⟩
      by_cases hts : t = s
      · have hne : Fin.last (m + 1) ≠ s.castSucc := (Fin.castSucc_ne_last s).symm
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, by simp [Function.comp_apply, hj, hts, B, σ_sq]⟩
      · have hne : t.castSucc ≠ s.castSucc := fun h ↦ hts (Fin.castSucc_inj.mp h)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, by simp [Function.comp_apply, hj, B, σ_sq, Function.update_of_ne hts]⟩
  let ρ : Equiv.Perm (Fin (m + 1)) :=
    (Equiv.ofInjective (B ∘ s.castSucc.succAbove) hBs_inj).trans
      ((Set.equivOfEq hrange_eq).trans (Equiv.ofInjective σ_sq hσ_sq_inj).symm)
  have hcomp : B ∘ s.castSucc.succAbove = σ_sq ∘ ⇑ρ := by
    ext j
    simp [ρ, Equiv.apply_ofInjective_symm]
  change Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
    (signedPluckerVar R (B ∘ s.castSucc.succAbove)) ∈ _
  rw [hcomp, signedPluckerVar_comp_perm, map_zsmul, units_int_smul_mem_range_iff]
  exact ⟨MvPolynomial.X (s, ⟨q, hqJ₀⟩), chartToDehomogPluckerAlgHom_X R J₀ (s, ⟨q, hqJ₀⟩)⟩

private theorem quotient_mk_X_mem_range_chartToDehomogPluckerAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    ∀ (d : ℕ) (I : Set.powersetCard ι (m + 1)),
      (I.val \ J₀.val).card = d →
      Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) (MvPolynomial.X I) ∈
        (chartToDehomogPluckerAlgHom R J₀).range := by
  classical
  intro d
  induction d with
  | zero =>
    intro I hcard
    have hsub : I.val ⊆ J₀.val :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hIJ : I = J₀ := Set.powersetCard.eq_iff_subset.mpr hsub
    rw [hIJ, quotient_mk_dehomogPluckerIdeal_X_self]
    exact Subalgebra.one_mem _
  | succ d ih =>
    intro I hcard
    have hne : (I.val \ J₀.val).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hqI, hqJ₀⟩ := Finset.mem_sdiff.mp hq
    let E : Finset ι := I.val.erase q
    have hEcard : E.card = m := by
      rw [Finset.card_erase_of_mem hqI, Set.powersetCard.card_eq]
      omega
    let I_erase : Set.powersetCard ι m := Set.powersetCard.ofCard hEcard
    let A : Fin m → ι := ⇑(Set.powersetCard.ofFinEmbEquiv.symm I_erase)
    have hA_inj : Function.Injective A := (Set.powersetCard.ofFinEmbEquiv.symm I_erase).injective
    have hA_mem : ∀ x, x ∈ Set.range A ↔ x ∈ E := fun x ↦
      Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I_erase x
    let τ₀ : Fin (m + 1) → ι := ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀)
    have hτ₀_mem : ∀ s, τ₀ s ∈ J₀.val := fun s ↦ by
      rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      exact ⟨s, rfl⟩
    let B : Fin (m + 2) → ι := Fin.snoc (α := fun _ ↦ ι) τ₀ q
    let mk := Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
    let S := (chartToDehomogPluckerAlgHom R J₀).range
    have hQ : mk (pluckerQuadric R A B) = 0 :=
      quotient_mk_dehomogPluckerIdeal_pluckerQuadric R J₀ A B
    rw [pluckerQuadric_def, map_sum, Fin.sum_univ_castSucc] at hQ
    have hlast_B : B (Fin.last (m + 1)) = q := by simp [B]
    have hlast_succ : B ∘ (Fin.last (m + 1)).succAbove = τ₀ := by
      ext j
      simp [B, Fin.succAbove_last]
    have hAq_inj : Function.Injective (Fin.snoc (α := fun _ ↦ ι) A q) :=
      snoc_injective_of_notMem_range hA_inj fun hmem ↦
        Finset.notMem_erase q I.val ((hA_mem q).mp hmem)
    have hAq_set : Set.powersetCard.ofFinEmb (m + 1) ι ⟨Fin.snoc A q, hAq_inj⟩ = I :=
      SetLike.ext fun x ↦ by
        rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
        change (∃ j : Fin (m + 1), Fin.snoc (α := fun _ ↦ ι) A q j = x) ↔ x ∈ I
        rw [Fin.exists_fin_succ']
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        change (x ∈ Set.range A ∨ q = x) ↔ x ∈ I
        rw [hA_mem, eq_comm (a := q)]
        simp only [E, Finset.mem_erase, ← Set.powersetCard.mem_coe_iff]
        constructor
        · rintro (⟨_, hxI⟩ | rfl) <;> assumption
        · intro hxI
          by_cases hxq : x = q
          · exact Or.inr hxq
          · exact Or.inl ⟨hxq, hxI⟩
    have hAq_var : signedPluckerVar R (Fin.snoc A q) =
        (Equiv.Perm.sign (pluckerSortingPerm hAq_inj) : ℤ) • MvPolynomial.X I := by
      rw [signedPluckerVar_def]
      simp only [hAq_inj, ↓reduceDIte, hAq_set]
    have hsum_mem : (∑ s : Fin (m + 1),
        mk ((-1) ^ (s.castSucc : ℕ) * signedPluckerVar R (Fin.snoc A (B s.castSucc)) *
          signedPluckerVar R (B ∘ s.castSucc.succAbove))) ∈ S := by
      refine Subalgebra.sum_mem S fun s _ ↦ ?_
      have hBs : B s.castSucc = τ₀ s := by simp [B]
      rw [hBs]
      by_cases hsI : τ₀ s ∈ I.val
      · have hs_ne_q : τ₀ s ≠ q := fun heq ↦ hqJ₀ (heq ▸ hτ₀_mem s)
        have hsE : τ₀ s ∈ E := Finset.mem_erase.mpr ⟨hs_ne_q, hsI⟩
        obtain ⟨t, ht⟩ := (hA_mem (τ₀ s)).mpr hsE
        have hzero : signedPluckerVar R (Fin.snoc A (τ₀ s)) = 0 := by
          refine signedPluckerVar_eq_zero_of_eq R (a := t.castSucc) (b := Fin.last m)
            (Fin.castSucc_ne_last t) ?_
          simp [ht]
        rw [hzero, mul_zero, zero_mul, map_zero]
        exact Subalgebra.zero_mem S
      · simp only [map_mul, map_pow, map_neg, map_one]
        have hsign_mem : (-1 : MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸
            dehomogPluckerIdeal R J₀) ^ (s.castSucc : ℕ) ∈ S :=
          Subalgebra.pow_mem S (Subalgebra.neg_mem S (Subalgebra.one_mem S)) _
        refine Subalgebra.mul_mem S (Subalgebra.mul_mem S hsign_mem ?_) ?_
        · have hAs_inj : Function.Injective (Fin.snoc (α := fun _ ↦ ι) A (τ₀ s)) :=
            snoc_injective_of_notMem_range hA_inj fun hmem ↦
              hsI (Finset.mem_of_mem_erase ((hA_mem (τ₀ s)).mp hmem))
          let I' : Set.powersetCard ι (m + 1) :=
            Set.powersetCard.ofFinEmb (m + 1) ι ⟨Fin.snoc A (τ₀ s), hAs_inj⟩
          have hI'_val : I'.val = insert (τ₀ s) E := by
            ext x
            rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_ofFinEmb_iff_mem_range]
            change (∃ j : Fin (m + 1), Fin.snoc (α := fun _ ↦ ι) A (τ₀ s) j = x) ↔
              x ∈ insert (τ₀ s) E
            rw [Fin.exists_fin_succ']
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert]
            change (x ∈ Set.range A ∨ τ₀ s = x) ↔ x = τ₀ s ∨ x ∈ E
            rw [hA_mem, eq_comm (a := τ₀ s), or_comm]
          have hI'_sdiff : I'.val \ J₀.val = (I.val \ J₀.val).erase q := by
            rw [hI'_val]
            ext x
            simp only [E, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxq, hxI⟩, hxJ₀⟩
              · exact absurd (hτ₀_mem s) hxJ₀
              · exact ⟨hxq, hxI, hxJ₀⟩
            · rintro ⟨hxq, hxI, hxJ₀⟩
              exact ⟨Or.inr ⟨hxq, hxI⟩, hxJ₀⟩
          have hI'_card : (I'.val \ J₀.val).card = d := by
            rw [hI'_sdiff, Finset.card_erase_of_mem hq, hcard]
            omega
          have hAs_var : signedPluckerVar R (Fin.snoc A (τ₀ s)) =
              (Equiv.Perm.sign (pluckerSortingPerm hAs_inj) : ℤ) • MvPolynomial.X I' := by
            rw [signedPluckerVar_def]
            simp only [hAs_inj, ↓reduceDIte, I']
          rw [hAs_var, map_zsmul, units_int_smul_mem_range_iff]
          exact ih I' hI'_card
        · exact quotient_mk_signedPluckerVar_snoc_succAbove_mem_range R J₀ s hqJ₀
    rw [hlast_B, hlast_succ, hAq_var, signedPluckerVar_ofFinEmbEquiv_symm,
      Fin.val_last, map_mul, map_mul, map_pow, map_neg, map_one,
      quotient_mk_dehomogPluckerIdeal_X_self, mul_one, map_zsmul] at hQ
    have hlast_mem : (-1) ^ (m + 1) *
        (Equiv.Perm.sign (pluckerSortingPerm hAq_inj) : ℤ) • mk (MvPolynomial.X I) ∈ S := by
      have hneg : (-1) ^ (m + 1) *
          (Equiv.Perm.sign (pluckerSortingPerm hAq_inj) : ℤ) • mk (MvPolynomial.X I) =
          -(∑ s : Fin (m + 1),
            mk ((-1) ^ (s.castSucc : ℕ) * signedPluckerVar R (Fin.snoc A (B s.castSucc)) *
              signedPluckerVar R (B ∘ s.castSucc.succAbove))) :=
        eq_neg_of_add_eq_zero_right hQ
      rw [hneg]
      exact Subalgebra.neg_mem S hsum_mem
    have hprod_mem : (-1) ^ (m + 1) * (-1) ^ (m + 1) *
        ((Equiv.Perm.sign (pluckerSortingPerm hAq_inj) : ℤ) • mk (MvPolynomial.X I)) ∈ S := by
      rw [mul_assoc]
      exact Subalgebra.mul_mem S
        (Subalgebra.pow_mem S (Subalgebra.neg_mem S (Subalgebra.one_mem S)) _) hlast_mem
    have hneg_sq : (-1 : MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸
        dehomogPluckerIdeal R J₀) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
      have hz : ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      simpa using congrArg (Int.cast (R := MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸
        dehomogPluckerIdeal R J₀)) hz
    rw [hneg_sq, one_mul, units_int_smul_mem_range_iff] at hprod_mem
    exact hprod_mem

/-- The inverse homomorphism `chartToDehomogPluckerAlgHom R J₀` is surjective. -/
theorem chartToDehomogPluckerAlgHom_surjective (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    Function.Surjective (chartToDehomogPluckerAlgHom R J₀) := by
  classical
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (Ideal.Quotient.mkₐ R (dehomogPluckerIdeal R J₀)) f ∈
    (chartToDehomogPluckerAlgHom R J₀).range
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p I hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp
      (quotient_mk_X_mem_range_chartToDehomogPluckerAlgHom R J₀ (I.val \ J₀.val).card I rfl)

/-- Canonical `R`-algebra isomorphism between the dehomogenized Plücker coordinate ring
`MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸ dehomogPluckerIdeal R J₀` and the polynomial ring
`MvPolynomial (PluckerChartIdx J₀) R` in affine Grassmannian coordinates. -/
noncomputable def dehomogPluckerQuotientAlgEquiv (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    (MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸ dehomogPluckerIdeal R J₀) ≃ₐ[R]
      MvPolynomial (PluckerChartIdx J₀) R :=
  AlgEquiv.ofAlgHom (dehomogPluckerToChartAlgHom R J₀) (chartToDehomogPluckerAlgHom R J₀)
    (dehomogPluckerToChartAlgHom_comp_chartToDehomogPluckerAlgHom R J₀)
    (AlgHom.ext fun z ↦ by
      obtain ⟨w, rfl⟩ := chartToDehomogPluckerAlgHom_surjective R J₀ z
      have h := AlgHom.congr_fun
        (dehomogPluckerToChartAlgHom_comp_chartToDehomogPluckerAlgHom R J₀) w
      simpa using congrArg (chartToDehomogPluckerAlgHom R J₀) h)

/-- Action of `dehomogPluckerQuotientAlgEquiv R J₀` on a quotient coset. -/
@[simp]
theorem dehomogPluckerQuotientAlgEquiv_mk (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (f : MvPolynomial (Set.powersetCard ι (m + 1)) R) :
    dehomogPluckerQuotientAlgEquiv R J₀ (Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) f) =
      MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)) f := by
  rfl

/-- Action of `(dehomogPluckerQuotientAlgEquiv R J₀).symm` on an affine chart indeterminate
`MvPolynomial.X p`. -/
@[simp]
theorem dehomogPluckerQuotientAlgEquiv_symm_X (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (p : PluckerChartIdx J₀) :
    (dehomogPluckerQuotientAlgEquiv R J₀).symm (MvPolynomial.X p) =
      Ideal.Quotient.mk (dehomogPluckerIdeal R J₀)
        (signedPluckerVar R
          (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.val)) :=
  MvPolynomial.aeval_X _ p

/-- The kernel of Plücker evaluation at `pluckerChartMatrix R J₀` equals
`dehomogPluckerIdeal R J₀`. -/
theorem ker_aeval_pluckerChartMatrix (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    RingHom.ker (MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀))).toRingHom =
      dehomogPluckerIdeal R J₀ := by
  refine le_antisymm ?_ (dehomogPluckerIdeal_le_ker_aeval_pluckerChartMatrix R J₀)
  intro f hf
  rw [RingHom.mem_ker] at hf
  have hmk : dehomogPluckerQuotientAlgEquiv R J₀
      (Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) f) = 0 := hf
  have hzero : Ideal.Quotient.mk (dehomogPluckerIdeal R J₀) f = 0 :=
    (dehomogPluckerQuotientAlgEquiv R J₀).injective (by simpa using hmk)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

/-- The canonical `R`-algebra homomorphism from the coordinate ring
`MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸ Ideal.span {X J₀ - 1}` of the distinguished open
chart `D₊(p_{J₀})` onto the affine chart polynomial ring `MvPolynomial (PluckerChartIdx J₀) R`. -/
noncomputable def pluckerChartOpenToAffineAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    (MvPolynomial (Set.powersetCard ι (m + 1)) R ⧸
      Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)}) →ₐ[R]
      MvPolynomial (PluckerChartIdx J₀) R :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)})
    (MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)))
    fun _ ha ↦ aeval_pluckerChartMatrix_eq_zero_of_mem_span ha

/-- Action of `pluckerChartOpenToAffineAlgHom R J₀` on a quotient coset. -/
@[simp]
theorem pluckerChartOpenToAffineAlgHom_mk (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) (f : MvPolynomial (Set.powersetCard ι (m + 1)) R) :
    pluckerChartOpenToAffineAlgHom R J₀
      (Ideal.Quotient.mk
        (Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)}) f) =
      MvPolynomial.aeval (TauCeti.plucker (pluckerChartMatrix R J₀)) f := by
  rfl

/-- `pluckerChartOpenToAffineAlgHom R J₀` is surjective. -/
theorem pluckerChartOpenToAffineAlgHom_surjective (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    Function.Surjective (pluckerChartOpenToAffineAlgHom R J₀) := by
  intro g
  obtain ⟨z, hz⟩ := (dehomogPluckerQuotientAlgEquiv R J₀).surjective g
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ f, hz⟩

/-- The kernel of `pluckerChartOpenToAffineAlgHom R J₀` is generated by the image of the quadratic
Plücker ideal `pluckerIdeal R ι m` in `R[p_I] / ⟨p_{J₀} - 1⟩`. -/
theorem ker_pluckerChartOpenToAffineAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    RingHom.ker (pluckerChartOpenToAffineAlgHom R J₀).toRingHom =
      (pluckerIdeal R ι m).map (Ideal.Quotient.mk (Ideal.span
        {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)})) := by
  let K₀ : Ideal (MvPolynomial (Set.powersetCard ι (m + 1)) R) :=
    Ideal.span {(MvPolynomial.X J₀ - 1 : MvPolynomial (Set.powersetCard ι (m + 1)) R)}
  have hker : RingHom.ker (pluckerChartOpenToAffineAlgHom R J₀).toRingHom =
      (dehomogPluckerIdeal R J₀).map (Ideal.Quotient.mk K₀) := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro hx
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        pluckerChartOpenToAffineAlgHom_mk] at hx
      have hf : f ∈ dehomogPluckerIdeal R J₀ := by
        rw [← ker_aeval_pluckerChartMatrix]
        exact hx
      exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, hgf⟩
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hgf,
        pluckerChartOpenToAffineAlgHom_mk]
      exact aeval_pluckerChartMatrix_eq_zero_of_mem_dehomogPluckerIdeal hg
  rw [hker, dehomogPluckerIdeal_def, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq]

/-- Applying `Spec` to `pluckerChartOpenToAffineAlgHom R J₀` exhibits the affine chart
`Spec R[x_{s, q}]` as a closed subscheme of `D₊(p_{J₀}) = Spec (R[p_I] / ⟨p_{J₀} - 1⟩)` cut out by
the quadratic Plücker relations. -/
theorem isClosedImmersion_spec_pluckerChartOpenToAffineAlgHom (R : Type*) [CommRing R]
    (J₀ : Set.powersetCard ι (m + 1)) :
    AlgebraicGeometry.IsClosedImmersion
      (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (pluckerChartOpenToAffineAlgHom R J₀).toRingHom)) :=
  AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _
    (pluckerChartOpenToAffineAlgHom_surjective R J₀)

end LinearOrder

end AffineChart

end Module.Grassmannian

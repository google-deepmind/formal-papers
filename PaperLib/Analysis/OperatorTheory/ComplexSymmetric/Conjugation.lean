module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Antiunitary Conjugations and $C$-Fixed Orthonormal Hilbert Bases

This module develops antiunitary involutions (*conjugations*) `C : H ≃ₗᵢ⋆[ℂ] H` on complex inner
product and Hilbert spaces, building on `TauCeti.Analysis.InnerProductSpace.Conjugation`:

1. **Conjugations and functorial constructions**: `PaperLib.InnerProductSpace.IsConjugation`,
   lifting from involutive conjugate-linear isometries, polarization inner-product symmetry,
   unitary transport `PaperLib.InnerProductSpace.conjConjugation`, binary orthogonal sums
   `PaperLib.InnerProductSpace.prodConjEquiv`, `ℓ²`-Hilbert sums
   `PaperLib.InnerProductSpace.lpConjEquiv`, and coordinatewise conjugation
   `PaperLib.InnerProductSpace.l2CoordConj` on `ℓ²(ι, ℂ)`.
2. **Operator conjugation and $C$-fixed orthonormal bases**: operator conjugation
   `PaperLib.InnerProductSpace.conjOp` ($A \mapsto C A C$), multiplicativity when $C^2 = I$, and
   existence of a pointwise $C$-fixed orthonormal `HilbertBasis` on every complete complex Hilbert
   space (`PaperLib.InnerProductSpace.exists_hilbertBasis_fixed_of_isConjugation`).

## Main definitions

- `PaperLib.InnerProductSpace.IsConjugation`
- `PaperLib.InnerProductSpace.conjugationOfInvolutiveIsometry`
- `PaperLib.InnerProductSpace.conjConjugation`
- `PaperLib.InnerProductSpace.complexConjEquiv`
- `PaperLib.InnerProductSpace.prodConjEquiv`
- `PaperLib.InnerProductSpace.conjToRealCLM`
- `PaperLib.InnerProductSpace.lpConjEquiv`
- `PaperLib.InnerProductSpace.l2CoordConj`
- `PaperLib.InnerProductSpace.conjOp`

## Main results

- `PaperLib.InnerProductSpace.inner_conjLinearIsometryEquiv`,
  `PaperLib.InnerProductSpace.IsConjugation.inner_left`,
  `PaperLib.InnerProductSpace.IsConjugation.symm_eq`.
- `PaperLib.InnerProductSpace.IsConjugation.conjOp_mul`,
  `PaperLib.InnerProductSpace.IsConjugation.conjOp_one`,
  `PaperLib.InnerProductSpace.IsConjugation.conjOp_pow`.
- `PaperLib.InnerProductSpace.exists_hilbertBasis_fixed_of_isConjugation`.

## References

- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. 358 (2006), no. 3, 1285–1315, DOI: `10.1090/s0002-9947-05-03742-6`.
- F. Herbut and M. Vujičić, *Basic Algebra of Antilinear Operators and Some Applications. I*,
  J. Math. Phys. 8 (1967), no. 6, 1345–1354, DOI: `10.1063/1.1705348`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016), DOI: `10.1017/cbo9781316258231`.
-/

public section

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace
open scoped ENNReal InnerProductSpace lp

section Conjugations

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A *conjugation* on a complex inner product space `H` is a conjugate-linear isometric
equivalence `C : H ≃ₗᵢ⋆[ℂ] H` that is involutive ($C(C x) = x$ for all $x$). -/
@[expose] def IsConjugation (C : H ≃ₗᵢ⋆[ℂ] H) : Prop :=
  Function.Involutive C

/-- Pointwise characterization of `PaperLib.InnerProductSpace.IsConjugation`. -/
@[grind =]
theorem isConjugation_iff {C : H ≃ₗᵢ⋆[ℂ] H} :
    IsConjugation C ↔ ∀ x : H, C (C x) = x := by rfl

/-- Applying a conjugation twice returns the original vector. -/
theorem IsConjugation.apply_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (x : H) :
    C (C x) = x :=
  hC x

/-- A conjugation equals its own inverse in `H ≃ₗᵢ⋆[ℂ] H`. -/
theorem IsConjugation.symm_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    C.symm = C :=
  LinearIsometryEquiv.ext fun x ↦ C.symm_apply_eq.mpr (hC x).symm

/-- Every conjugate-linear isometric map `J : H →ₗ⋆[ℂ] H` satisfying `J (J x) = x` and
`‖J x‖ = ‖x‖` lifts canonically to `H ≃ₗᵢ⋆[ℂ] H`. -/
@[expose] def conjugationOfInvolutiveIsometry (J : H →ₗ⋆[ℂ] H) (hJ : Function.Involutive J)
    (hnorm : ∀ x : H, ‖J x‖ = ‖x‖) : H ≃ₗᵢ⋆[ℂ] H :=
  { LinearEquiv.ofInvolutive J hJ with norm_map' := hnorm }

/-- Evaluation of `PaperLib.InnerProductSpace.conjugationOfInvolutiveIsometry`. -/
@[simp, grind =]
theorem conjugationOfInvolutiveIsometry_apply (J : H →ₗ⋆[ℂ] H) (hJ : Function.Involutive J)
    (hnorm : ∀ x : H, ‖J x‖ = ‖x‖) (x : H) :
    conjugationOfInvolutiveIsometry J hJ hnorm x = J x := by rfl

/-- `conjugationOfInvolutiveIsometry` produces a conjugation. -/
theorem isConjugation_conjugationOfInvolutiveIsometry (J : H →ₗ⋆[ℂ] H)
    (hJ : Function.Involutive J) (hnorm : ∀ x : H, ‖J x‖ = ‖x‖) :
    IsConjugation (conjugationOfInvolutiveIsometry J hJ hnorm) :=
  hJ

/-- Every conjugate-linear isometric equivalence reverses complex inner products:
$\langle C x, C y \rangle = \overline{\langle x, y \rangle} = \langle y, x \rangle$ by
polarization. -/
theorem inner_conjLinearIsometryEquiv (C : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪C x, C y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [← inner_conj_symm y x]
  have hI1 : C x - Complex.I • C y = C (x + Complex.I • y) := by
    rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hI2 : C x + Complex.I • C y = C (x - Complex.I • y) := by
    rw [map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add]
  apply Complex.ext
  · change RCLike.re ⟪C x, C y⟫_ℂ = (starRingEnd ℂ ⟪x, y⟫_ℂ).re
    rw [Complex.conj_re, ← RCLike.re_to_complex,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← map_add, ← map_sub, C.norm_map, C.norm_map]
  · change RCLike.im ⟪C x, C y⟫_ℂ = (starRingEnd ℂ ⟪x, y⟫_ℂ).im
    rw [Complex.conj_im, ← RCLike.im_to_complex,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    simp only [RCLike.I_to_complex, hI1, hI2, C.norm_map]
    ring

/-- Adjoint-like inner product identity for a conjugation: $\langle C x, y \rangle =
\langle C y, x \rangle$. -/
theorem IsConjugation.inner_left {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (x y : H) :
    ⟪C x, y⟫_ℂ = ⟪C y, x⟫_ℂ := by
  conv_lhs => rw [← hC y, inner_conjLinearIsometryEquiv]

/-- Transporting a conjugate-linear isometric equivalence across `U : H ≃ₗᵢ[ℂ] K` yields
`U ∘ C ∘ U⁻¹ : K ≃ₗᵢ⋆[ℂ] K`. -/
@[expose] def conjConjugation (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H) : K ≃ₗᵢ⋆[ℂ] K :=
  (U.symm.trans C).trans U

/-- Evaluation of `PaperLib.InnerProductSpace.conjConjugation`. -/
@[simp, grind =]
theorem conjConjugation_apply (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H) (y : K) :
    conjConjugation U C y = U (C (U.symm y)) := by rfl

/-- Inverse of `PaperLib.InnerProductSpace.conjConjugation`. -/
@[simp]
theorem conjConjugation_symm (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H) :
    (conjConjugation U C).symm = conjConjugation U C.symm := by ext y; rfl

/-- `conjConjugation U C` is a conjugation whenever `C` is. -/
theorem IsConjugation.conjConjugation {U : H ≃ₗᵢ[ℂ] K} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) :
    IsConjugation (PaperLib.InnerProductSpace.conjConjugation U C) := by
  intro y
  simp [hC.apply_apply]

/-- Coordinatewise conjugation attached to a finite orthonormal basis is a conjugation. -/
theorem isConjugation_orthonormalBasis {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    IsConjugation e.conjugation :=
  e.conjugation_conjugation

/-- Standard complex conjugation on `ℂ` bundled as `ℂ ≃ₗᵢ⋆[ℂ] ℂ`. -/
@[expose] def complexConjEquiv : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  map_add' := map_add (starRingEnd ℂ)
  map_smul' z w := by simp
  left_inv z := Complex.conj_conj z
  right_inv z := Complex.conj_conj z
  norm_map' z := Complex.norm_conj z

/-- Evaluation of `PaperLib.InnerProductSpace.complexConjEquiv`. -/
@[simp, grind =]
theorem complexConjEquiv_apply (z : ℂ) : complexConjEquiv z = starRingEnd ℂ z := by rfl

/-- Inverse of `PaperLib.InnerProductSpace.complexConjEquiv`. -/
@[simp]
theorem complexConjEquiv_symm : complexConjEquiv.symm = complexConjEquiv := by ext z; rfl

/-- `complexConjEquiv` is a conjugation on `ℂ`. -/
theorem isConjugation_complexConjEquiv : IsConjugation complexConjEquiv :=
  Complex.conj_conj

/-- Binary direct sum of conjugate-linear isometric equivalences on `WithLp 2 (H × K)`. -/
@[expose] def prodConjEquiv (C₁ : H ≃ₗᵢ⋆[ℂ] H) (C₂ : K ≃ₗᵢ⋆[ℂ] K) :
    WithLp 2 (H × K) ≃ₗᵢ⋆[ℂ] WithLp 2 (H × K) where
  toFun x := WithLp.toLp 2 (C₁ x.fst, C₂ x.snd)
  invFun x := WithLp.toLp 2 (C₁.symm x.fst, C₂.symm x.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext (by simp [map_smulₛₗ]) (by simp [map_smulₛₗ])
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- Evaluation of `PaperLib.InnerProductSpace.prodConjEquiv`. -/
@[simp, grind =]
theorem prodConjEquiv_apply (C₁ : H ≃ₗᵢ⋆[ℂ] H) (C₂ : K ≃ₗᵢ⋆[ℂ] K) (x : WithLp 2 (H × K)) :
    prodConjEquiv C₁ C₂ x = WithLp.toLp 2 (C₁ x.fst, C₂ x.snd) := by rfl

/-- Inverse of `PaperLib.InnerProductSpace.prodConjEquiv`. -/
@[simp]
theorem prodConjEquiv_symm (C₁ : H ≃ₗᵢ⋆[ℂ] H) (C₂ : K ≃ₗᵢ⋆[ℂ] K) :
    (prodConjEquiv C₁ C₂).symm = prodConjEquiv C₁.symm C₂.symm := by ext x; rfl

/-- `prodConjEquiv C₁ C₂` is a conjugation when `C₁` and `C₂` are conjugations. -/
theorem IsConjugation.prod {C₁ : H ≃ₗᵢ⋆[ℂ] H} {C₂ : K ≃ₗᵢ⋆[ℂ] K}
    (hC₁ : IsConjugation C₁) (hC₂ : IsConjugation C₂) :
    IsConjugation (prodConjEquiv C₁ C₂) := by
  intro x
  exact WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [hC₁.apply_apply]) (by simp [hC₂.apply_apply])

/-- A conjugate-linear isometric equivalence viewed as a bounded $\mathbb{R}$-linear operator. -/
@[expose] noncomputable def conjToRealCLM (C : H ≃ₗᵢ⋆[ℂ] H) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := C
      map_add' := map_add C
      map_smul' r x := by
        change C ((r : ℂ) • x) = (r : ℂ) • C x
        rw [map_smulₛₗ, Complex.conj_ofReal] }
    1 (fun x ↦ by simp)

/-- Evaluation of `PaperLib.InnerProductSpace.conjToRealCLM`. -/
@[simp, grind =]
theorem conjToRealCLM_apply (C : H ≃ₗᵢ⋆[ℂ] H) (x : H) :
    conjToRealCLM C x = C x := by rfl

/-- Operator norm bound `‖conjToRealCLM C‖ ≤ 1`. -/
theorem norm_conjToRealCLM_le (C : H ≃ₗᵢ⋆[ℂ] H) : ‖conjToRealCLM C‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Coordinatewise direct sum of conjugate-linear isometric equivalences on `lp E 2`. -/
@[expose] noncomputable def lpConjEquiv {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (C : ∀ i, E i ≃ₗᵢ⋆[ℂ] E i) : lp E 2 ≃ₗᵢ⋆[ℂ] lp E 2 where
  toFun := lp.mapCLM 2 (fun i ↦ conjToRealCLM (C i)) zero_le_one
    (fun i ↦ norm_conjToRealCLM_le (C i))
  invFun := lp.mapCLM 2 (fun i ↦ conjToRealCLM (C i).symm) zero_le_one
    (fun i ↦ norm_conjToRealCLM_le (C i).symm)
  map_add' x y := map_add _ x y
  map_smul' c x := by ext i; simp [map_smulₛₗ]
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    simp

/-- Coordinate evaluation of `PaperLib.InnerProductSpace.lpConjEquiv`. -/
@[simp, grind =]
theorem lpConjEquiv_apply {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (C : ∀ i, E i ≃ₗᵢ⋆[ℂ] E i) (x : lp E 2) (i : ι) :
    lpConjEquiv C x i = C i (x i) := by
  simp [lpConjEquiv]

/-- Action of `lpConjEquiv` on `lp.single 2 i v`. -/
@[simp]
theorem lpConjEquiv_single {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (C : ∀ i, E i ≃ₗᵢ⋆[ℂ] E i) (i : ι) (v : E i) :
    lpConjEquiv C (lp.single 2 i v) = lp.single 2 i (C i v) := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [Pi.single_eq_of_ne hne]

/-- Inverse of `PaperLib.InnerProductSpace.lpConjEquiv`. -/
@[simp]
theorem lpConjEquiv_symm {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (C : ∀ i, E i ≃ₗᵢ⋆[ℂ] E i) :
    (lpConjEquiv C).symm = lpConjEquiv fun i ↦ (C i).symm := by
  ext x : 1
  apply (lpConjEquiv C).injective
  ext i
  simp

/-- `lpConjEquiv C` is a conjugation when each `C i` is a conjugation. -/
theorem IsConjugation.lp {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    {C : ∀ i, E i ≃ₗᵢ⋆[ℂ] E i} (hC : ∀ i, IsConjugation (C i)) :
    IsConjugation (lpConjEquiv C) := by
  intro x
  ext i
  simp [hC i (x i)]

/-- Coordinatewise conjugation $(J f)_i = \overline{f_i}$ on $\ell^2(\iota, \mathbb{C})$. -/
@[expose] noncomputable def l2CoordConj (ι : Type*) : ℓ²(ι, ℂ) ≃ₗᵢ⋆[ℂ] ℓ²(ι, ℂ) :=
  lpConjEquiv fun _ ↦ complexConjEquiv

/-- Coordinate evaluation of `PaperLib.InnerProductSpace.l2CoordConj`. -/
@[simp, grind =]
theorem l2CoordConj_apply {ι : Type*} (x : ℓ²(ι, ℂ)) (i : ι) :
    l2CoordConj ι x i = starRingEnd ℂ (x i) := by simp [l2CoordConj]

/-- Action of `l2CoordConj` on `lp.single 2 i c`. -/
@[simp]
theorem l2CoordConj_single {ι : Type*} [DecidableEq ι] (i : ι) (c : ℂ) :
    l2CoordConj ι (lp.single 2 i c) = lp.single 2 i (starRingEnd ℂ c) :=
  lpConjEquiv_single (E := fun _ : ι ↦ ℂ) (fun _ ↦ complexConjEquiv) i c

/-- `l2CoordConj ι` is a conjugation on $\ell^2(\iota, \mathbb{C})$. -/
theorem isConjugation_l2CoordConj (ι : Type*) : IsConjugation (l2CoordConj ι) :=
  IsConjugation.lp fun _ ↦ isConjugation_complexConjEquiv

/-- Conjugating a bounded linear operator `A : H →L[ℂ] H` on both sides by `C : H ≃ₗᵢ⋆[ℂ] H`
produces a bounded $\mathbb{C}$-linear operator `x ↦ C (A (C x))`. -/
@[expose] def conjOp (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := C (A (C x))
  map_add' x y := by simp
  map_smul' c x := by
    simp only [map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
  cont := C.continuous.comp (A.continuous.comp C.continuous)

/-- Evaluation of `PaperLib.InnerProductSpace.conjOp`. -/
@[simp, grind =]
theorem conjOp_apply (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (x : H) :
    conjOp C A x = C (A (C x)) := by rfl

/-- When `C` is a conjugation, `conjOp C` preserves operator multiplication. -/
theorem IsConjugation.conjOp_mul {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A B : H →L[ℂ] H) :
    conjOp C (A * B) = conjOp C A * conjOp C B := by
  ext x
  simp [hC.apply_apply]

/-- When `C` is a conjugation, `conjOp C 1 = 1`. -/
theorem IsConjugation.conjOp_one {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    conjOp C (1 : H →L[ℂ] H) = 1 := by
  ext x
  simpa using hC x

/-- When `C` is a conjugation, `conjOp C` commutes with powers. -/
theorem IsConjugation.conjOp_pow {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A : H →L[ℂ] H) :
    ∀ n : ℕ, conjOp C (A ^ n) = (conjOp C A) ^ n
  | 0 => hC.conjOp_one
  | n + 1 => by rw [pow_succ, hC.conjOp_mul, hC.conjOp_pow A n, pow_succ]

/-- Every conjugation `C` on a complex Hilbert space `H` admits an orthonormal `HilbertBasis` whose
basis vectors are fixed pointwise by `C` (`∀ i, C (b i) = b i`). -/
theorem exists_hilbertBasis_fixed_of_isConjugation [CompleteSpace H] {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H), (∀ i : w, C (b i) = b i) ∧ ⇑b = ((↑) : w → H) := by
  let S : Set (Set H) := {w | (∀ x ∈ w, C x = x) ∧ Orthonormal ℂ ((↑) : w → H)}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun x hx ↦ ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      exact (hc hs).1 x hxs
    · refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne ↦ ?_⟩
      · obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
        exact (hc hs).2.1 ⟨x, hxs⟩
      · have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
        obtain ⟨sx, hsx, hxs⟩ := Set.mem_sUnion.mp hx
        obtain ⟨sy, hsy, hys⟩ := Set.mem_sUnion.mp hy
        rcases hch.total hsx hsy with hsub | hsub
        · exact (hc hsy).2.2 (fun h ↦ hxy (congrArg Subtype.val h))
            (i := ⟨x, hsub hxs⟩) (j := ⟨y, hys⟩)
        · exact (hc hsx).2.2 (fun h ↦ hxy (congrArg Subtype.val h))
            (i := ⟨x, hxs⟩) (j := ⟨y, hsub hys⟩)
  obtain ⟨w, hwmax⟩ := zorn_subset S hchain
  have hwS : w ∈ S := hwmax.prop
  have hbot : (Submodule.span ℂ (Set.range ((↑) : w → H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hz0
    have hex : ∃ y : H, y ≠ 0 ∧ C y = y ∧ ∀ x ∈ w, ⟪x, y⟫_ℂ = 0 := by
      have horth_z : ∀ x ∈ w, ⟪x, z⟫_ℂ = 0 := fun x hx ↦
        (Submodule.mem_orthogonal _ _).mp hz x (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      have horth_Cz : ∀ x ∈ w, ⟪x, C z⟫_ℂ = 0 := by
        intro x hx
        rw [← hwS.1 x hx, inner_conjLinearIsometryEquiv, ← inner_conj_symm, horth_z x hx, map_zero]
      by_cases hu : z + C z = 0
      · refine ⟨Complex.I • (z - C z), ?_, ?_, fun x hx ↦ ?_⟩
        · intro h0
          have hsub : z - C z = 0 := (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
          have h2z : (2 : ℂ) • z = 0 := by
            rw [two_smul]
            calc z + z = (z + C z) + (z - C z) := by abel
              _ = 0 := by rw [hu, hsub, add_zero]
          exact hz0 ((smul_eq_zero.mp h2z).resolve_left (by norm_num))
        · rw [map_smulₛₗ, Complex.conj_I, map_sub, hC z, neg_smul, ← smul_neg, neg_sub]
        · rw [inner_smul_right, inner_sub_right, horth_z x hx, horth_Cz x hx, sub_zero, mul_zero]
      · refine ⟨z + C z, hu, ?_, fun x hx ↦ ?_⟩
        · rw [map_add, hC z, add_comm]
        · rw [inner_add_right, horth_z x hx, horth_Cz x hx, add_zero]
    obtain ⟨y, hy0, hCy, hy_orth⟩ := hex
    let e₀ : H := ((‖y‖ : ℂ))⁻¹ • y
    have hnorm_pos : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy0
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    have he₀_fix : C e₀ = e₀ := by
      simp [e₀, map_smulₛₗ, hCy]
    have he₀_not_mem : e₀ ∉ w := by
      intro hmem
      have h1 : ⟪e₀, e₀⟫_ℂ = 0 := by
        change ⟪e₀, ((‖y‖ : ℂ))⁻¹ • y⟫_ℂ = 0
        rw [inner_smul_right, hy_orth e₀ hmem, mul_zero]
      rw [inner_self_eq_zero] at h1
      rw [h1, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have hins : insert e₀ w ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact he₀_fix
        · exact hwS.1 x hx
      · rintro ⟨x, rfl | hx⟩
        · exact he₀_norm
        · exact hwS.2.1 ⟨x, hx⟩
      · rintro ⟨x, rfl | hx⟩ ⟨x', rfl | hx'⟩ hne
        · exact absurd rfl hne
        · have h0 : ⟪x', e₀⟫_ℂ = 0 := by simp [e₀, inner_smul_right, hy_orth x' hx']
          rw [← inner_conj_symm, h0, map_zero]
        · simp [e₀, inner_smul_right, hy_orth x hx]
        · have hxy : x ≠ x' := fun h ↦ hne (Subtype.ext h)
          exact hwS.2.2 ((fun h ↦ hxy (congrArg Subtype.val h))) (i := ⟨x, hx⟩) (j := ⟨x', hx'⟩)
    have heq := hwmax.eq_of_subset hins (Set.subset_insert e₀ w)
    exact he₀_not_mem (heq ▸ Set.mem_insert e₀ w)
  refine ⟨w, HilbertBasis.mkOfOrthogonalEqBot hwS.2 hbot, ?_,
    HilbertBasis.coe_mkOfOrthogonalEqBot hwS.2 hbot⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hwS.1 i.val i.property

/-- Nontrivial positive and negative witnesses for `PaperLib.InnerProductSpace.IsConjugation` on
`EuclideanSpace ℂ (Fin 2)`. -/
private theorem exists_nontrivial_isConjugation_witnesses :
    (∃ C : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2), IsConjugation C) ∧
    (∃ C : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2), ¬ IsConjugation C) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  refine ⟨⟨b.conjugation, isConjugation_orthonormalBasis b⟩, ?_⟩
  let rot : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun x := WithLp.toLp 2 ![x 1, -x 0]
      invFun x := WithLp.toLp 2 ![-x 1, x 0]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [add_comm]
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
      left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
      right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
      norm_map' x := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm] }
  refine ⟨b.conjugation.trans rot, fun hinv ↦ ?_⟩
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hinv (b 0))
  have hb0 : b.conjugation (b 0) = b 0 := b.conjugation_basis 0
  have hrot0 : rot (b 0) = -b 1 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [rot, b, EuclideanSpace.basisFun_apply]
  have hb1 : b.conjugation (-b 1) = -b 1 := by
    rw [map_neg, b.conjugation_basis 1]
  have hrot1 : rot (-b 1) = -b 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [rot, b, EuclideanSpace.basisFun_apply]
  have hval : ((b.conjugation.trans rot) ((b.conjugation.trans rot) (b 0))) 0 = -1 := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hb0, hrot0, hb1, hrot1]
    simp [b, EuclideanSpace.basisFun_apply]
  have hval' : (b 0) 0 = (1 : ℂ) := by simp [b, EuclideanSpace.basisFun_apply]
  rw [hval, hval'] at h
  norm_num at h

end Conjugations

end PaperLib.InnerProductSpace

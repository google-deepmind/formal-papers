module

public import TauCeti.Analysis.CStarAlgebra.Hom

public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Paulsen's CB Norm Theorem, Christensen–Sinclair Bimodule Estimate, and Transpose Norm

Operator-space theory of completely positive maps, C⋆-conditional expectations, C⋆-bimodule maps,
and matrix transposition:
1. Compatibility mixin `CStarAlgebra.IsCStarOperatorSpace` unifying `CStarAlgebra.instOperatorSpace`
   with the priority-`1000` canonical operator space structures on `ℂ`, `H →L[ℂ] H`, `A × B`, and
   `∀ i, A i`, together with complete contractivity of C⋆-homomorphisms and complete linear
   isometry of faithful $\star$-representations $\pi : A \hookrightarrow B(H)$.
2. **Paulsen's Completely Bounded Norm Theorem**: every completely positive map $\varphi : A \to B$
   between unital C⋆-algebras is automatically continuous and completely bounded with
   $\|\varphi\|_{\mathrm{cb}} = \|\varphi\| = \|\varphi(1)\|_B$, and every C⋆-conditional
   expectation $E : A \to B$ is a complete contraction with $\|E\|_{\mathrm{cb}} = \|E\| = 1$ when
   $B$ is nontrivial.
3. **Christensen–Sinclair Bimodule Estimate and Tomiyama–Smith Transpose Norm**: for any
   $\star$-homomorphism $\pi : A \to B$ between (possibly non-unital) C⋆-algebras and finite
   families $v, w : \iota \to B$, the map $a \mapsto \sum_i v_i \pi(a) w_i$ is completely bounded
   with $\|\Psi\|_{\mathrm{cb}} \le \|\sum_i v_i v_i^*\|^{1/2} \|\sum_i w_i^* w_i\|^{1/2}$; on
   $M_n(\mathbb{C})$, matrix transposition $\tau_n(X) = X^{\mathsf{T}}$ satisfies
   $\|\tau_n\|_{\mathrm{cb}} = \|\tau_n^{(n)}\| = |n|$.

## Main declarations

- `CStarAlgebra.IsCStarOperatorSpace`, `CStarAlgebra.cstar_matrixNorm_eq`,
  `CStarAlgebra.exists_not_isCStarOperatorSpace`: compatibility mixin, canonical instances for `ℂ`,
  `H →L[ℂ] H`, `A × B`, `∀ i, A i`, and `CStarAlgebra.instOperatorSpace`, and negative witness on
  $M_2(\mathbb{C})$.
- `NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap`,
  `NonUnitalStarAlgHom.isCompleteLinearIsometry_toContinuousLinearMap`,
  `NonUnitalStarAlgHom.isCompleteLinearIsometry_representation`: complete contractivity of
  non-unital $\star$-homomorphisms and complete isometry of faithful $\star$-representations.
- `PaperLib.Analysis.OperatorSpace.toContinuousLinearMap`,
  `CompletelyPositiveMap.toCompletelyBoundedMap`,
  `PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap`,
  `CompletelyPositiveMap.norm_toCompletelyBoundedMap`,
  `CompletelyPositiveMap.norm_toCompletelyBoundedMap_eq_opNorm`: Paulsen's theorem
  $\|\varphi\|_{\mathrm{cb}} = \|\varphi\| = \|\varphi(1)\|$ and unital corollaries.
- `TauCeti.CStarConditionalExpectation.toCompletelyBoundedMap`,
  `TauCeti.CStarConditionalExpectation.isCompleteContraction_toContinuousLinearMap`,
  `TauCeti.CStarConditionalExpectation.norm_toCompletelyBoundedMap`: complete contractivity and
  exact CB norm of C⋆-conditional expectations.
- `CStarAlgebra.bimoduleCLM`, `CStarAlgebra.bimoduleCBMap`,
  `CStarAlgebra.norm_bimoduleCBMap_le`: generalized Kraus / Christensen–Sinclair bimodule estimate.
- `CStarMatrix.transposeCLM`, `CStarMatrix.transposeCBMap`, `CStarMatrix.norm_transposeCBMap`,
  `CStarMatrix.norm_opAmplify_transposeCLM_card`, `CStarMatrix.norm_transposeCBMap_fin`,
  `CStarMatrix.norm_transposeCLM_lt_norm_transposeCBMap_fin_two`: exact Tomiyama–Smith transpose CB
  norm $\|\tau_n\|_{\mathrm{cb}} = \|\tau_n^{(n)}\| = |n|$ and $M_2(\mathbb{C})$ separation
  $\|\tau_2\| = 1 < 2 = \|\tau_2\|_{\mathrm{cb}}$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

/-! ### `IsCStarOperatorSpace` compatibility mixin and faithful $\star$-representations -/

namespace CStarAlgebra

/-- Prop-valued compatibility mixin recording that the active `[OperatorSpace ℂ A]` instance on a
(possibly non-unital) C⋆-algebra `A` equals `CStarAlgebra.instOperatorSpace`. This unifies abstract
C⋆-algebras (`priority := 900`) with `ℂ`, `H →L[ℂ] H`, `A × B`, and `∀ i, A i` (`priority := 1000`)
without typeclass synthesis diamonds. -/
class IsCStarOperatorSpace (A : Type*) [NonUnitalCStarAlgebra A]
    [oA : OperatorSpace ℂ A] : Prop where
  /-- Equality of the active `OperatorSpace ℂ A` instance with `CStarAlgebra.instOperatorSpace`. -/
  eq_cstar : oA = CStarAlgebra.instOperatorSpace

/-- Characterization of `CStarAlgebra.IsCStarOperatorSpace` as equality of `OperatorSpace`
structures. -/
theorem isCStarOperatorSpace_iff {A : Type*} [NonUnitalCStarAlgebra A] [oA : OperatorSpace ℂ A] :
    IsCStarOperatorSpace A ↔ oA = CStarAlgebra.instOperatorSpace :=
  ⟨fun h ↦ h.eq_cstar, fun h ↦ ⟨h⟩⟩

/-- Every C⋆-algebra equipped directly with `CStarAlgebra.instOperatorSpace` satisfies
`IsCStarOperatorSpace`. -/
instance (priority := 900) instIsCStarOperatorSpace {A : Type*} [NonUnitalCStarAlgebra A] :
    IsCStarOperatorSpace A := ⟨rfl⟩

/-- `ℂ` with `OperatorSpace.instOperatorSpaceSelf ℂ` satisfies `IsCStarOperatorSpace`. -/
instance instIsCStarOperatorSpaceComplex : IsCStarOperatorSpace ℂ :=
  ⟨CStarAlgebra.instOperatorSpace_eq_self.symm⟩

/-- `H →L[ℂ] H` on any complex Hilbert space `H` satisfies `IsCStarOperatorSpace`. -/
instance instIsCStarOperatorSpaceContinuousLinearMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsCStarOperatorSpace (H →L[ℂ] H) :=
  ⟨CStarAlgebra.instOperatorSpace_eq_continuousLinearMap.symm⟩

/-- Binary $\ell^\infty$ products preserve `IsCStarOperatorSpace`. -/
instance instIsCStarOperatorSpaceProd {A B : Type*}
    [NonUnitalCStarAlgebra A] [oA : OperatorSpace ℂ A] [IsCStarOperatorSpace A]
    [NonUnitalCStarAlgebra B] [oB : OperatorSpace ℂ B] [IsCStarOperatorSpace B] :
    IsCStarOperatorSpace (A × B) where
  eq_cstar := by
    have hA : oA = CStarAlgebra.instOperatorSpace := IsCStarOperatorSpace.eq_cstar
    have hB : oB = CStarAlgebra.instOperatorSpace := IsCStarOperatorSpace.eq_cstar
    subst hA hB
    exact CStarAlgebra.instOperatorSpace_prod_eq.symm

/-- Finite $\ell^\infty$ products preserve `IsCStarOperatorSpace`. -/
instance instIsCStarOperatorSpacePi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NonUnitalCStarAlgebra (A i)] [oA : ∀ i, OperatorSpace ℂ (A i)]
    [∀ i, IsCStarOperatorSpace (A i)] :
    IsCStarOperatorSpace (∀ i, A i) where
  eq_cstar := by
    have hA : oA = fun i ↦ CStarAlgebra.instOperatorSpace :=
      funext fun i ↦ IsCStarOperatorSpace.eq_cstar (A := A i)
    subst hA
    exact CStarAlgebra.instOperatorSpace_pi_eq.symm

/-- Matrix norm formula on any `[IsCStarOperatorSpace A]` in terms of `CStarMatrix`. -/
@[simp, grind =] theorem cstar_matrixNorm_eq {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [oA : OperatorSpace ℂ A] [IsCStarOperatorSpace A]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) A) :
    OperatorSpace.matrixNorm ℂ m n x =
      ‖(CStarMatrix.ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ := by
  have h : oA = CStarAlgebra.instOperatorSpace := IsCStarOperatorSpace.eq_cstar
  subst h
  exact CStarAlgebra.matrixNorm_apply m n x

end CStarAlgebra

namespace NonUnitalStarAlgHom

section CStarHom
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Explicit linear-map characterization of `NonUnitalStarAlgHom.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_def (π : A →⋆ₙₐ[ℂ] B) :
    (π.toContinuousLinearMap : A →ₗ[ℂ] B) = (π : A →ₗ[ℂ] B) :=
  LinearMap.ext fun a ↦ congrFun (coe_toContinuousLinearMap π) a

/-- Coercion from `A →⋆ₙₐ[ℂ] B` to `A →L[ℂ] B`. -/
scoped instance instCoeToContinuousLinearMap : CoeOut (A →⋆ₙₐ[ℂ] B) (A →L[ℂ] B) :=
  ⟨toContinuousLinearMap⟩

/-- Pointwise evaluation of `π.toContinuousLinearMap` agrees with `π`. -/
@[grind =] theorem toContinuousLinearMap_apply (π : A →⋆ₙₐ[ℂ] B) (a : A) :
    π.toContinuousLinearMap a = π a :=
  congrFun (coe_toContinuousLinearMap π) a

private lemma conjTranspose_mul_map_eq_mapₙₐ (π : A →⋆ₙₐ[ℂ] B) {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) A) :
    (CStarMatrix.ofMatrix (x.map π.toContinuousLinearMap)).conjTranspose *
      CStarMatrix.ofMatrix (x.map π.toContinuousLinearMap) =
    CStarMatrix.mapₙₐ π
      ((CStarMatrix.ofMatrix x).conjTranspose * CStarMatrix.ofMatrix x) := by
  ext i j
  simp [CStarMatrix.mul_apply, map_sum, map_mul, map_star]

section OperatorSpace
variable [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
  [OperatorSpace ℂ B] [CStarAlgebra.IsCStarOperatorSpace B]

/-- Every non-unital $\star$-homomorphism between C⋆-algebras is a complete contraction. -/
theorem isCompleteContraction_toContinuousLinearMap (π : A →⋆ₙₐ[ℂ] B) :
    π.toContinuousLinearMap.IsCompleteContraction ℂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n x
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  set X : CStarMatrix (Fin m) (Fin n) A := CStarMatrix.ofMatrix x
  set Y : CStarMatrix (Fin m) (Fin n) B :=
    CStarMatrix.ofMatrix (x.map π.toContinuousLinearMap)
  refine (sq_le_sq₀ (norm_nonneg Y) (norm_nonneg X)).mp ?_
  calc ‖Y‖ ^ 2 = ‖Y.conjTranspose * Y‖ := (CStarMatrix.norm_conjTranspose_mul Y).symm
    _ = ‖CStarMatrix.mapₙₐ π (X.conjTranspose * X)‖ := by rw [conjTranspose_mul_map_eq_mapₙₐ]
    _ ≤ ‖X.conjTranspose * X‖ := NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ π) _
    _ = ‖X‖ ^ 2 := CStarMatrix.norm_conjTranspose_mul X

/-- Every injective non-unital $\star$-homomorphism between C⋆-algebras is a complete linear
isometry. -/
theorem isCompleteLinearIsometry_toContinuousLinearMap {π : A →⋆ₙₐ[ℂ] B}
    (hπ : Function.Injective π) :
    π.toContinuousLinearMap.IsCompleteLinearIsometry ℂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  intro m n x
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  set X : CStarMatrix (Fin m) (Fin n) A := CStarMatrix.ofMatrix x
  set Y : CStarMatrix (Fin m) (Fin n) B :=
    CStarMatrix.ofMatrix (x.map π.toContinuousLinearMap)
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) π) := fun M₁ M₂ h ↦ by
    ext i j
    exact hπ (CStarMatrix.ext_iff.mpr h i j)
  refine (sq_eq_sq₀ (norm_nonneg Y) (norm_nonneg X)).mp ?_
  calc ‖Y‖ ^ 2 = ‖Y.conjTranspose * Y‖ := (CStarMatrix.norm_conjTranspose_mul Y).symm
    _ = ‖CStarMatrix.mapₙₐ π (X.conjTranspose * X)‖ := by rw [conjTranspose_mul_map_eq_mapₙₐ]
    _ = ‖X.conjTranspose * X‖ := NonUnitalStarAlgHom.norm_map (CStarMatrix.mapₙₐ π) hinj _
    _ = ‖X‖ ^ 2 := CStarMatrix.norm_conjTranspose_mul X

end OperatorSpace

section HilbertRepresentation
variable [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Faithful $\star$-representations are complete linear isometries**: for any complex Hilbert
space $H$ and any injective $\star$-homomorphism $\pi : A \hookrightarrow B(H)$, the continuous
linear map `π.toContinuousLinearMap` is a complete linear isometry. -/
theorem isCompleteLinearIsometry_representation {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Function.Injective π) :
    (π : A →L[ℂ] (H →L[ℂ] H)).IsCompleteLinearIsometry ℂ :=
  π.isCompleteLinearIsometry_toContinuousLinearMap hπ

/-- Any isometric $\star$-representation $\pi : A \hookrightarrow B(H)$ on a complex Hilbert space
$H$ is a complete linear isometry. -/
theorem isCompleteLinearIsometry_representation_of_isometry {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Isometry π) :
    (π : A →L[ℂ] (H →L[ℂ] H)).IsCompleteLinearIsometry ℂ :=
  isCompleteLinearIsometry_representation hπ.injective

end HilbertRepresentation

end CStarHom

end NonUnitalStarAlgHom

/-! ### Scalar-constant diagonal C⋆-matrix helper -/

namespace CStarMatrix

section DiagConst

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] in
/-- The $n \times n$ scalar-constant diagonal matrix $\mathrm{diag}(b, \dots, b)$ has C⋆-matrix
norm at most $\|b\|$ for every $n \in \mathbb{N}$. -/
theorem norm_ofMatrix_diag_const_le (n : ℕ) (b : B) :
    ‖(ofMatrix (Matrix.of fun i j : Fin n ↦ if i = j then b else 0) :
        CStarMatrix (Fin n) (Fin n) B)‖ ≤ ‖b‖ := by
  change ‖(ofMatrix (Matrix.diagonal fun _ : Fin n ↦ b) : CStarMatrix (Fin n) (Fin n) B)‖ ≤ ‖b‖
  induction n with
  | zero =>
    have h0 : (ofMatrix (Matrix.diagonal fun _ : Fin 0 ↦ b) :
        CStarMatrix (Fin 0) (Fin 0) B) = 0 := by
      ext i; exact i.elim0
    rw [h0, norm_zero]
    exact norm_nonneg b
  | succ n ih =>
    have h1 : ‖(ofMatrix (Matrix.diagonal fun _ : Fin 1 ↦ b) :
        CStarMatrix (Fin 1) (Fin 1) B)‖ = ‖b‖ := by
      have heq : (Matrix.diagonal fun _ : Fin 1 ↦ b) = Matrix.of fun _ _ ↦ b := by
        ext i j; simp [Subsingleton.elim i j]
      rw [heq]
      exact norm_ofMatrix_fin_one b
    rw [← Matrix.finBlockDiag_diagonal_const, norm_ofMatrix_finBlockDiag, h1]
    exact max_le ih le_rfl

private lemma norm_apply_le_of_norm_map_fin_one {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {f : A → B} {C : ℝ}
    (h : ∀ X : CStarMatrix (Fin 1) (Fin 1) A, ‖X.map f‖ ≤ C * ‖X‖) (a : A) :
    ‖f a‖ ≤ C * ‖a‖ := by
  let X : CStarMatrix (Fin 1) (Fin 1) A := ofMatrix (Matrix.of fun _ _ ↦ a)
  have hX : ‖X‖ = ‖a‖ := norm_ofMatrix_fin_one a
  have hmap : X.map f = ofMatrix (Matrix.of fun _ _ ↦ f a) := by ext i j; rfl
  have hXmap : ‖X.map f‖ = ‖f a‖ := by rw [hmap]; exact norm_ofMatrix_fin_one (f a)
  simpa [hX, hXmap] using h X

end DiagConst

end CStarMatrix

private lemma norm_one_le_one {C : Type*} [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  by_cases hC : Nontrivial C
  · exact norm_one.le
  · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp hC
    rw [Subsingleton.elim (1 : C) 0, norm_zero]
    exact zero_le_one

/-! ### Paulsen's completely bounded norm theorem and conditional expectations -/

namespace CompletelyPositiveMap

section UnitalPaulsen
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Key matrix estimate in Paulsen's theorem: for any completely positive map $\varphi : A \to B$
between unital C⋆-algebras and any $n \times n$ matrix $X \in M_n(A)$,
$\|\varphi^{(n)}(X)\|_{M_n(B)} \le \|\varphi(1)\|_B \|X\|_{M_n(A)}$. -/
theorem norm_map_cstarMatrix_le (φ : A →CP B) (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A) :
    ‖X.map φ‖ ≤ ‖φ 1‖ * ‖X‖ := by
  obtain h0 | hpos := (norm_nonneg X).eq_or_lt
  · have hX : X = 0 := norm_eq_zero.mp h0.symm
    have hmap0 : (0 : CStarMatrix (Fin n) (Fin n) A).map φ = 0 := by ext i j; simp
    rw [hX, hmap0, norm_zero, norm_zero, mul_zero]
  · set c : ℂ := ((‖X‖⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = ‖X‖⁻¹ := by simp [c]
    set Y : CStarMatrix (Fin n) (Fin n) A := c • X
    have hY_norm : ‖Y‖ ≤ 1 := by
      rw [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have h2_A : 0 ≤ CStarMatrix.twoByTwo 1 Y (star Y) 1 :=
      (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y).mpr hY_norm
    have hflat_B := φ.map_cstarMatrix_nonneg _
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr h2_A)
    have h2_B_raw := (CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff _).mpr hflat_B
    have h2_B :
        0 ≤ CStarMatrix.twoByTwo ((1 : CStarMatrix (Fin n) (Fin n) A).map φ)
          (Y.map φ) (star (Y.map φ)) ((1 : CStarMatrix (Fin n) (Fin n) A).map φ) := by
      have heq :
          CStarMatrix.blockNonUnitalStarAlgEquiv.symm
            ((CStarMatrix.blockNonUnitalStarAlgEquiv
              (CStarMatrix.twoByTwo 1 Y (star Y) 1)).map φ) =
            CStarMatrix.twoByTwo ((1 : CStarMatrix (Fin n) (Fin n) A).map φ)
              (Y.map φ) (star (Y.map φ)) ((1 : CStarMatrix (Fin n) (Fin n) A).map φ) := by
        ext p q i j
        fin_cases p <;> fin_cases q <;> simp [CStarMatrix.star_apply, StarHomClass.map_star]
      rwa [← heq]
    have hdom : ‖Y.map φ‖ ≤ ‖(1 : CStarMatrix (Fin n) (Fin n) A).map φ‖ :=
      CStarMatrix.norm_le_of_nonneg_twoByTwo h2_B
    have h1_le : ‖(1 : CStarMatrix (Fin n) (Fin n) A).map φ‖ ≤ ‖φ 1‖ := by
      have h1_eq : (1 : CStarMatrix (Fin n) (Fin n) A).map φ =
          CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ if i = j then φ 1 else 0) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h1_eq]; exact CStarMatrix.norm_ofMatrix_diag_const_le n (φ 1)
    have hY_map : Y.map φ = c • X.map φ := by ext i j; simp [Y]
    have hbound : ‖X‖⁻¹ * ‖X.map φ‖ ≤ ‖φ 1‖ := by
      have h := hdom.trans h1_le
      rwa [hY_map, norm_smul, hc_norm] at h
    simpa only [mul_comm ‖X‖ ‖φ 1‖] using (inv_mul_le_iff₀ hpos).mp hbound

/-- Level-$1$ norm bound $\|\varphi(a)\| \le \|\varphi(1)\| \|a\|$ for a completely positive map
between unital C⋆-algebras. -/
theorem norm_apply_le (φ : A →CP B) (a : A) : ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ :=
  CStarMatrix.norm_apply_le_of_norm_map_fin_one (norm_map_cstarMatrix_le φ 1) a

/-- Every completely positive map between unital C⋆-algebras is automatically continuous. -/
theorem continuous (φ : A →CP B) : Continuous φ :=
  (φ.toLinearMap.mkContinuous ‖φ 1‖ φ.norm_apply_le).continuous

/-- A completely positive map between unital C⋆-algebras bundled as a `ContinuousLinearMap`. -/
def _root_.PaperLib.Analysis.OperatorSpace.toContinuousLinearMap (φ : A →CP B) : A →L[ℂ] B :=
  φ.toLinearMap.mkContinuous ‖φ 1‖ φ.norm_apply_le

/-- Explicit linear-map characterization of `PaperLib.Analysis.OperatorSpace.toContinuousLinearMap`.
-/
theorem toContinuousLinearMap_def (φ : A →CP B) :
    ((PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ) : A →ₗ[ℂ] B) = φ.toLinearMap := rfl

/-- Pointwise evaluation of `(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)` agrees with
`φ`. -/
@[simp,
  grind =] theorem _root_.PaperLib.Analysis.OperatorSpace.toContinuousLinearMap_apply (φ : A →CP B)
  (a : A) :
    (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ) a = φ a := rfl

private lemma norm_map_one_le_opNorm (φ : A →CP B) :
    ‖φ 1‖ ≤ ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)‖ :=
  ((PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ).le_opNorm 1).trans
    (mul_le_of_le_one_right (norm_nonneg _) norm_one_le_one)

/-- Operator norm equality $\|\varphi\| = \|\varphi(1)\|_B$ for any completely positive map between
unital C⋆-algebras. -/
@[simp] theorem _root_.PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap (φ : A →CP B) :
    ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)‖ = ‖φ 1‖ :=
  le_antisymm
    (LinearMap.mkContinuous_norm_le φ.toLinearMap (norm_nonneg (φ 1)) φ.norm_apply_le)
    φ.norm_map_one_le_opNorm

section OperatorSpace
variable [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
  [OperatorSpace ℂ B] [CStarAlgebra.IsCStarOperatorSpace B]

/-- **Paulsen's theorem (complete boundedness)**: every completely positive map $\varphi : A \to B$
between unital C⋆-algebras is completely bounded. -/
theorem isCompletelyBounded_toContinuousLinearMap (φ : A →CP B) :
    (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ).IsCompletelyBounded ℂ := by
  rw [ContinuousLinearMap.isCompletelyBounded_iff_exists_bound]
  refine ⟨‖φ 1‖, norm_nonneg (φ 1), fun n x ↦ ?_⟩
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  exact φ.norm_map_cstarMatrix_le n (CStarMatrix.ofMatrix x)

/-- A completely positive map between unital C⋆-algebras bundled as a `CompletelyBoundedMap`. -/
def toCompletelyBoundedMap (φ : A →CP B) : CompletelyBoundedMap ℂ A B :=
  CompletelyBoundedMap.mkOfBound (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ) ‖φ 1‖
    (norm_nonneg (φ 1)) fun n x ↦ by
    rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
    exact φ.norm_map_cstarMatrix_le n (CStarMatrix.ofMatrix x)

/-- The underlying continuous linear map of `φ.toCompletelyBoundedMap` is
`(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)`. -/
@[simp] theorem toContinuousLinearMap_toCompletelyBoundedMap (φ : A →CP B) :
    φ.toCompletelyBoundedMap.toContinuousLinearMap
      = (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ) := rfl

/-- Pointwise evaluation of `φ.toCompletelyBoundedMap` agrees with `φ`. -/
@[simp, grind =] theorem toCompletelyBoundedMap_apply (φ : A →CP B) (a : A) :
    φ.toCompletelyBoundedMap a = φ a := rfl

/-- **Paulsen's Completely Bounded Norm Theorem**: for any completely positive map
$\varphi : A \to B$ between unital C⋆-algebras, $\|\varphi\|_{\mathrm{cb}} = \|\varphi(1)\|_B$. -/
@[simp] theorem norm_toCompletelyBoundedMap (φ : A →CP B) :
    ‖φ.toCompletelyBoundedMap‖ = ‖φ 1‖ := by
  refine le_antisymm (CompletelyBoundedMap.norm_mkOfBound_le _ _ _ _) ?_
  calc
    ‖φ 1‖
    = ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)‖
    := (PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap φ).symm
    _ ≤ ‖φ.toCompletelyBoundedMap‖ :=
        CompletelyBoundedMap.norm_coe_le_norm φ.toCompletelyBoundedMap

/-- For every completely positive map $\varphi : A \to B$ between unital C⋆-algebras, the
completely bounded norm coincides with the operator norm: $\|\varphi\|_{\mathrm{cb}} = \|\varphi\|$.
-/
theorem norm_toCompletelyBoundedMap_eq_opNorm (φ : A →CP B) :
    ‖φ.toCompletelyBoundedMap‖ = ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ)‖ := by
  rw [φ.norm_toCompletelyBoundedMap, (PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap φ)]

/-- Every unital completely positive map ($\varphi(1) = 1$) between unital C⋆-algebras has
completely bounded norm at most $1$. -/
theorem norm_toCompletelyBoundedMap_le_one_of_map_one (φ : A →CP B) (h1 : φ 1 = 1) :
    ‖φ.toCompletelyBoundedMap‖ ≤ 1 := by
  rw [φ.norm_toCompletelyBoundedMap, h1]
  exact norm_one_le_one

/-- Every unital completely positive map ($\varphi(1) = 1$) between unital C⋆-algebras is a
complete contraction. -/
theorem isCompleteContraction_of_map_one (φ : A →CP B) (h1 : φ 1 = 1) :
    (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap φ).IsCompleteContraction ℂ := by
  rw [ContinuousLinearMap.isCompleteContraction_iff,
    ← φ.toContinuousLinearMap_toCompletelyBoundedMap, ← CompletelyBoundedMap.coe_nnnorm_eq_ecbNorm]
  exact_mod_cast φ.norm_toCompletelyBoundedMap_le_one_of_map_one h1

/-- Every unital completely positive map into a nontrivial unital C⋆-algebra $B$ has completely
bounded norm equal to $1$. -/
theorem norm_toCompletelyBoundedMap_of_map_one [Nontrivial B] (φ : A →CP B) (h1 : φ 1 = 1) :
    ‖φ.toCompletelyBoundedMap‖ = 1 := by
  rw [φ.norm_toCompletelyBoundedMap, h1, norm_one]

end OperatorSpace

end UnitalPaulsen

end CompletelyPositiveMap

namespace TauCeti.CStarConditionalExpectation

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {ι : B →⋆ₐ[ℂ] A}

private lemma toContinuousLinearMap_eq_cp (E : TauCeti.CStarConditionalExpectation ι) :
    E.toContinuousLinearMap
      = (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap E.toCompletelyPositiveMap) := by
  ext a
  simp

variable [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
  [OperatorSpace ℂ B] [CStarAlgebra.IsCStarOperatorSpace B]

/-- Every C⋆-conditional expectation $E : A \to B$ is a complete contraction. -/
theorem isCompleteContraction_toContinuousLinearMap
    (E : TauCeti.CStarConditionalExpectation ι) :
    E.toContinuousLinearMap.IsCompleteContraction ℂ := by
  rw [E.toContinuousLinearMap_eq_cp]
  exact E.toCompletelyPositiveMap.isCompleteContraction_of_map_one (map_one E)

/-- Every C⋆-conditional expectation $E : A \to B$ is completely bounded. -/
theorem isCompletelyBounded_toContinuousLinearMap
    (E : TauCeti.CStarConditionalExpectation ι) :
    E.toContinuousLinearMap.IsCompletelyBounded ℂ :=
  E.isCompleteContraction_toContinuousLinearMap.isCompletelyBounded

/-- A C⋆-conditional expectation $E : A \to B$ bundled as a `CompletelyBoundedMap`. -/
def toCompletelyBoundedMap (E : TauCeti.CStarConditionalExpectation ι) :
    CompletelyBoundedMap ℂ A B :=
  ⟨E.toContinuousLinearMap, E.isCompletelyBounded_toContinuousLinearMap⟩

/-- The underlying continuous linear map of `E.toCompletelyBoundedMap` is
`E.toContinuousLinearMap`. -/
@[simp] theorem toContinuousLinearMap_toCompletelyBoundedMap
    (E : TauCeti.CStarConditionalExpectation ι) :
    E.toCompletelyBoundedMap.toContinuousLinearMap = E.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `E.toCompletelyBoundedMap` agrees with `E`. -/
@[simp, grind =]
theorem toCompletelyBoundedMap_apply (E : TauCeti.CStarConditionalExpectation ι) (a : A) :
    E.toCompletelyBoundedMap a = E a := by
  simp [toCompletelyBoundedMap]

private lemma toCompletelyBoundedMap_eq_cp (E : TauCeti.CStarConditionalExpectation ι) :
    E.toCompletelyBoundedMap = E.toCompletelyPositiveMap.toCompletelyBoundedMap := by
  ext a
  simp

/-- Every C⋆-conditional expectation has completely bounded norm at most $1$. -/
theorem norm_toCompletelyBoundedMap_le (E : TauCeti.CStarConditionalExpectation ι) :
    ‖E.toCompletelyBoundedMap‖ ≤ 1 := by
  rw [E.toCompletelyBoundedMap_eq_cp]
  exact E.toCompletelyPositiveMap.norm_toCompletelyBoundedMap_le_one_of_map_one (map_one E)

/-- Equality $\|E\|_{\mathrm{cb}} = \|E\|$ for any C⋆-conditional expectation $E : A \to B$. -/
theorem norm_toCompletelyBoundedMap_eq_opNorm (E : TauCeti.CStarConditionalExpectation ι) :
    ‖E.toCompletelyBoundedMap‖ = ‖E.toContinuousLinearMap‖ := by
  rw [E.toCompletelyBoundedMap_eq_cp, E.toContinuousLinearMap_eq_cp]
  exact E.toCompletelyPositiveMap.norm_toCompletelyBoundedMap_eq_opNorm

/-- When the target C⋆-algebra $B$ is nontrivial, $\|E\|_{\mathrm{cb}} = 1$. -/
@[simp] theorem norm_toCompletelyBoundedMap [Nontrivial B]
    (E : TauCeti.CStarConditionalExpectation ι) :
    ‖E.toCompletelyBoundedMap‖ = 1 := by
  rw [E.toCompletelyBoundedMap_eq_cp]
  exact E.toCompletelyPositiveMap.norm_toCompletelyBoundedMap_of_map_one (map_one E)

/-- When the target C⋆-algebra $B$ is a subsingleton ($B = \{0\}$), $\|E\|_{\mathrm{cb}} = 0$. -/
theorem norm_toCompletelyBoundedMap_of_subsingleton [Subsingleton B]
    (E : TauCeti.CStarConditionalExpectation ι) :
    ‖E.toCompletelyBoundedMap‖ = 0 := by
  have h0 : E.toCompletelyBoundedMap = 0 := by
    ext a
    exact Subsingleton.elim _ 0
  rw [h0, norm_zero]

end TauCeti.CStarConditionalExpectation

/-! ### Christensen–Sinclair bimodule estimate and exact Tomiyama–Smith transpose norm -/

namespace CStarAlgebra

section BimoduleEstimate
variable {A B ι : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Fintype ι]

private lemma norm_cstarMatrix_bimodule_le (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B)
    (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A) :
    ‖X.map (fun a ↦ ∑ i : ι, v i * π a * w i)‖ ≤
      √‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖ * ‖X‖ := by
  classical
  let V : CStarMatrix (Fin n) (Fin n × ι) B :=
    CStarMatrix.ofMatrix (Matrix.of fun r p ↦ if r = p.1 then v p.2 else 0)
  let W : CStarMatrix (Fin n × ι) (Fin n) B :=
    CStarMatrix.ofMatrix (Matrix.of fun q s ↦ if q.1 = s then w q.2 else 0)
  let D := CStarMatrix.diagAmplify π (Fin n) ι
  have hV_sq : ‖V‖ ^ 2 ≤ ‖∑ i : ι, v i * star (v i)‖ := by
    have hVV : V * V.conjTranspose =
        CStarMatrix.ofMatrix
          (Matrix.of fun r s : Fin n ↦ if r = s then ∑ i : ι, v i * star (v i) else 0) := by
      ext r s
      simp only [V, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hrs : r = s
      · subst hrs
        rw [Finset.sum_eq_single r]
        · simp
        · intro p _ hp; simp [hp.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hrs, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hrp : r = p
        · subst hrp
          have hsp : ¬ s = r := fun h ↦ hrs h.symm
          simp [hsp]
        · simp [hrp]
    rw [← CStarMatrix.norm_mul_conjTranspose, hVV]
    exact CStarMatrix.norm_ofMatrix_diag_const_le n _
  have hV : ‖V‖ ≤ √‖∑ i : ι, v i * star (v i)‖ := by
    refine (sq_le_sq₀ (norm_nonneg V) (Real.sqrt_nonneg _)).mp ?_
    rwa [Real.sq_sqrt (norm_nonneg _)]
  have hW_sq : ‖W‖ ^ 2 ≤ ‖∑ i : ι, star (w i) * w i‖ := by
    have hWW : W.conjTranspose * W =
        CStarMatrix.ofMatrix
          (Matrix.of fun r s : Fin n ↦ if r = s then ∑ i : ι, star (w i) * w i else 0) := by
      ext r s
      simp only [W, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hrs : r = s
      · subst hrs
        rw [Finset.sum_eq_single r]
        · simp
        · intro q _ hq; simp [hq]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hrs, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hqr : q = r
        · subst hqr; simp [hrs]
        · simp [hqr]
    rw [← CStarMatrix.norm_conjTranspose_mul, hWW]
    exact CStarMatrix.norm_ofMatrix_diag_const_le n _
  have hW : ‖W‖ ≤ √‖∑ i : ι, star (w i) * w i‖ := by
    refine (sq_le_sq₀ (norm_nonneg W) (Real.sqrt_nonneg _)).mp ?_
    rwa [Real.sq_sqrt (norm_nonneg _)]
  have hD : ‖D X‖ ≤ ‖X‖ := NonUnitalStarAlgHom.norm_apply_le D X
  have hprod : V * D X * W = X.map (fun a ↦ ∑ i : ι, v i * π a * w i) := by
    ext r s
    have hVD (p : Fin n) (j : ι) : (V * D X) r (p, j) = v j * π (X r p) := by
      rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
      simp only [V, D, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.diagAmplify_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro hq; exact absurd (Finset.mem_univ j) hq
      · intro q _ hq; simp [hq.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [CStarMatrix.mul_apply, CStarMatrix.map_apply, Fintype.sum_prod_type]
    have hstep :
        (∑ p : Fin n, ∑ j : ι, (V * D X) r (p, j) * W (p, j) s) =
          ∑ p : Fin n, ∑ j : ι, v j * π (X r p) * (if p = s then w j else 0) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hVD p j]; rfl
    rw [hstep, Finset.sum_eq_single s]
    · simp
    · intro p _ hp; simp [hp]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [← hprod]
  calc ‖V * D X * W‖ ≤ ‖V * D X‖ * ‖W‖ := CStarMatrix.norm_mul_le (V * D X) W
    _ ≤ (‖V‖ * ‖D X‖) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (CStarMatrix.norm_mul_le V (D X)) (norm_nonneg W)
    _ ≤ (√‖∑ i : ι, v i * star (v i)‖ * ‖X‖) * √‖∑ i : ι, star (w i) * w i‖ :=
        mul_le_mul (mul_le_mul hV hD (norm_nonneg _) (Real.sqrt_nonneg _)) hW
          (norm_nonneg W) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg X))
    _ = √‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖ * ‖X‖ := by ring

/-- The continuous $\mathbb{C}$-linear C⋆-bimodule map $\Psi(a) = \sum_{i \in \iota} v_i \pi(a) w_i$
associated to a non-unital $\star$-homomorphism $\pi : A \to B$ and finite families
$v, w : \iota \to B$. -/
def bimoduleCLM (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) : A →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun a := ∑ i : ι, v i * π a * w i
      map_add' a₁ a₂ := by simp [map_add, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' c a := by simp [map_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum] }
    (√‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖)
    (by exact CStarMatrix.norm_apply_le_of_norm_map_fin_one (norm_cstarMatrix_bimodule_le π v w 1))

/-- Pointwise evaluation of `CStarAlgebra.bimoduleCLM π v w` at `a : A`. -/
@[simp, grind =] theorem bimoduleCLM_apply (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) (a : A) :
    bimoduleCLM π v w a = ∑ i : ι, v i * π a * w i := rfl

section OperatorSpace
variable [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
  [OperatorSpace ℂ B] [CStarAlgebra.IsCStarOperatorSpace B]

/-- Complete boundedness of the C⋆-bimodule map `CStarAlgebra.bimoduleCLM π v w`. -/
theorem isCompletelyBounded_bimoduleCLM (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) :
    (bimoduleCLM π v w).IsCompletelyBounded ℂ := by
  rw [ContinuousLinearMap.isCompletelyBounded_iff_exists_bound]
  refine ⟨√‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖, by positivity,
    fun n x ↦ ?_⟩
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  exact norm_cstarMatrix_bimodule_le π v w n (CStarMatrix.ofMatrix x)

/-- Bundled `CompletelyBoundedMap` for $a \mapsto \sum_{i \in \iota} v_i \pi(a) w_i$. -/
def bimoduleCBMap (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) : CompletelyBoundedMap ℂ A B :=
  CompletelyBoundedMap.mkOfBound (bimoduleCLM π v w)
    (√‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖) (by positivity) fun n x ↦ by
      rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
      exact norm_cstarMatrix_bimodule_le π v w n (CStarMatrix.ofMatrix x)

/-- The underlying continuous linear map of `CStarAlgebra.bimoduleCBMap π v w` is
`CStarAlgebra.bimoduleCLM π v w`. -/
@[simp] theorem toContinuousLinearMap_bimoduleCBMap (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) :
    (bimoduleCBMap π v w).toContinuousLinearMap = bimoduleCLM π v w := rfl

/-- Pointwise evaluation of `CStarAlgebra.bimoduleCBMap π v w` at `a : A`. -/
@[simp, grind =] theorem bimoduleCBMap_apply (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) (a : A) :
    bimoduleCBMap π v w a = ∑ i : ι, v i * π a * w i := rfl

/-- **Generalized Kraus / Christensen–Sinclair bimodule estimate**: for any non-unital
$\star$-homomorphism $\pi : A \to B$ between (possibly non-unital) C⋆-algebras and finite families
$v, w : \iota \to B$,
$\|\Psi\|_{\mathrm{cb}} \le \|\sum_{i \in \iota} v_i v_i^*\|^{1/2}
\|\sum_{i \in \iota} w_i^* w_i\|^{1/2}$. -/
theorem norm_bimoduleCBMap_le (π : A →⋆ₙₐ[ℂ] B) (v w : ι → B) :
    ‖bimoduleCBMap π v w‖ ≤
      √‖∑ i : ι, v i * star (v i)‖ * √‖∑ i : ι, star (w i) * w i‖ :=
  CompletelyBoundedMap.norm_mkOfBound_le _ _ _ _

end OperatorSpace

end BimoduleEstimate

end CStarAlgebra

namespace CStarMatrix

section TransposeCBNorm

/-- Continuous $\mathbb{C}$-linear matrix transpose operator $\tau_n(M) = M^{\mathsf{T}}$ on
`CStarMatrix n n ℂ`. -/
def transposeCLM (n : Type*) [Fintype n] :
    CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ :=
  (transposeLinearIsometry n).toContinuousLinearMap

/-- Evaluating `CStarMatrix.transposeCLM n` on a matrix $M$ yields $M^{\mathsf{T}}$. -/
@[simp, grind =] theorem transposeCLM_apply {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    transposeCLM n M = M.transpose := rfl

/-- For any nonempty finite index type $n$, the transpose operator $\tau_n$ has operator
norm $1$. -/
@[simp] theorem norm_transposeCLM (n : Type*) [Fintype n] [Nonempty n] :
    ‖transposeCLM n‖ = 1 :=
  (transposeLinearIsometry n).norm_toContinuousLinearMap

private lemma transpose_eq_sum_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    (M : CStarMatrix n n ℂ) :
    M.transpose = ∑ p : n × n, stdBasis p.2 p.1 * M * stdBasis p.2 p.1 := by
  ext k l
  simp only [transpose_apply, sum_apply, Fintype.sum_prod_type]
  have hentry (i j : n) :
      (stdBasis j i * M * stdBasis j i) k l =
        if j = k ∧ i = l then M i j else 0 := by
    have hL (r : n) : (stdBasis j i * M) k r = if j = k then M i r else 0 := by
      rw [mul_apply, Finset.sum_eq_single i]
      · by_cases hjk : j = k <;> simp [stdBasis_apply, hjk]
      · intro a _ ha; simp [stdBasis_apply, ha.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [mul_apply]
    simp_rw [hL]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [stdBasis_apply, hjk, hil]
    · intro r _ hr; simp [stdBasis_apply, hr.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hentry]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma norm_sum_stdBasis_mul_star_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖∑ p : n × n, stdBasis p.2 p.1 * star (stdBasis p.2 p.1)‖ ≤ Fintype.card n := by
  have hsum :
      (∑ p : n × n, stdBasis p.2 p.1 * star (stdBasis p.2 p.1)) =
        (Fintype.card n : ℂ) • (1 : CStarMatrix n n ℂ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : n,
        (∑ j : n, stdBasis j i * star (stdBasis j i)) = (1 : CStarMatrix n n ℂ) := fun i ↦ by
      simp only [star_stdBasis, stdBasis_mul, ↓reduceIte, ← one_eq_sum_stdBasis]
    simp_rw [hinner]
    simp [Nat.cast_smul_eq_nsmul]
  rw [hsum, norm_smul, Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) norm_one_le_one

private lemma norm_sum_star_mul_stdBasis_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖∑ p : n × n, star (stdBasis p.2 p.1) * stdBasis p.2 p.1‖ ≤ Fintype.card n := by
  have hsum :
      (∑ p : n × n, star (stdBasis p.2 p.1) * stdBasis p.2 p.1) =
        (Fintype.card n : ℂ) • (1 : CStarMatrix n n ℂ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : n,
        (∑ j : n, star (stdBasis j i) * stdBasis j i) =
          (Fintype.card n : ℂ) • stdBasis i i := fun i ↦ by
      simp [Nat.cast_smul_eq_nsmul]
    simp_rw [hinner, ← Finset.smul_sum, ← one_eq_sum_stdBasis]
  rw [hsum, norm_smul, Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) norm_one_le_one

private lemma transposeCLM_eq_bimoduleCLM {n : Type*} [Fintype n] [DecidableEq n] :
    transposeCLM n =
      CStarAlgebra.bimoduleCLM (NonUnitalStarAlgHom.id ℂ (CStarMatrix n n ℂ))
        (fun p : n × n ↦ stdBasis p.2 p.1) (fun p : n × n ↦ stdBasis p.2 p.1) :=
  ContinuousLinearMap.ext fun M ↦ transpose_eq_sum_stdBasis M

/-- Matrix transposition on `CStarMatrix n n ℂ` is completely bounded. -/
theorem isCompletelyBounded_transposeCLM (n : Type*) [Fintype n] :
    (transposeCLM n).IsCompletelyBounded ℂ := by
  classical
  rw [transposeCLM_eq_bimoduleCLM]
  exact CStarAlgebra.isCompletelyBounded_bimoduleCLM _ _ _

/-- Matrix transposition on `CStarMatrix n n ℂ` bundled as a `CompletelyBoundedMap`. -/
def transposeCBMap (n : Type*) [Fintype n] :
    CompletelyBoundedMap ℂ (CStarMatrix n n ℂ) (CStarMatrix n n ℂ) :=
  ⟨transposeCLM n, isCompletelyBounded_transposeCLM n⟩

/-- The underlying continuous linear map of `CStarMatrix.transposeCBMap n` is
`CStarMatrix.transposeCLM n`. -/
@[simp] theorem toContinuousLinearMap_transposeCBMap (n : Type*) [Fintype n] :
    (transposeCBMap n).toContinuousLinearMap = transposeCLM n := rfl

/-- Evaluating `CStarMatrix.transposeCBMap n` on a matrix $M$ yields $M^{\mathsf{T}}$. -/
@[simp, grind =] theorem transposeCBMap_apply {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    transposeCBMap n M = M.transpose := rfl

private lemma norm_transposeCBMap_le_card (n : Type*) [Fintype n] :
    ‖transposeCBMap n‖ ≤ Fintype.card n := by
  classical
  have heq : transposeCBMap n =
      CStarAlgebra.bimoduleCBMap (NonUnitalStarAlgHom.id ℂ (CStarMatrix n n ℂ))
        (fun p : n × n ↦ stdBasis p.2 p.1) (fun p : n × n ↦ stdBasis p.2 p.1) :=
    CompletelyBoundedMap.ext fun M ↦ transpose_eq_sum_stdBasis M
  rw [heq]
  refine (CStarAlgebra.norm_bimoduleCBMap_le _ _ _).trans ?_
  calc √‖∑ p : n × n, stdBasis p.2 p.1 * star (stdBasis p.2 p.1)‖ *
          √‖∑ p : n × n, star (stdBasis p.2 p.1) * stdBasis p.2 p.1‖
      ≤ √(Fintype.card n : ℝ) * √(Fintype.card n : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt norm_sum_stdBasis_mul_star_le)
          (Real.sqrt_le_sqrt norm_sum_star_mul_stdBasis_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Fintype.card n := Real.mul_self_sqrt (Nat.cast_nonneg _)

private lemma card_le_norm_opAmplify_transposeCLM (n : Type*) [Fintype n] :
    (Fintype.card n : ℝ) ≤ ‖(transposeCLM n).opAmplify (Fintype.card n) (Fintype.card n)‖ := by
  classical
  by_cases hne : Nonempty n
  · set k := Fintype.card n
    let e : n ≃ Fin k := Fintype.equivFin n
    let W : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ) :=
      reindexₐ ℂ (CStarMatrix n n ℂ) e (swapChoi n)
    have hW_norm : ‖W‖ = 1 := by rw [StarAlgEquiv.norm_map, norm_swapChoi]
    have hW_map :
        W.map (transposeCLM n) = reindexₐ ℂ (CStarMatrix n n ℂ) e (universalChoi n) := by
      have h1 : W.map (transposeCLM n) =
          (reindexₐ ℂ (CStarMatrix n n ℂ) e (swapChoi n)).mapₗ (transposeLinearMap n) := rfl
      have h2 : (swapChoi n).mapₗ (transposeLinearMap n) =
          (swapChoi n).map (transposeLinearMap n) := rfl
      rw [h1, ← mapₗ_reindexₐ, h2, map_transposeLinearMap_swapChoi]
    have hW_map_norm : ‖W.map (transposeCLM n)‖ = k := by
      rw [hW_map, StarAlgEquiv.norm_map, norm_universalChoi]
    have hamp := ContinuousLinearMap.matrixNorm_map_le_opAmplify k k
      (transposeCLM n) (ofMatrix.symm W)
    rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq] at hamp
    have hsymm : ofMatrix ((ofMatrix.symm W).map (transposeCLM n)) = W.map (transposeCLM n) := rfl
    rw [Equiv.apply_symm_apply, hsymm, hW_norm, mul_one, hW_map_norm] at hamp
    exact hamp
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact ContinuousLinearMap.opNorm_nonneg _

/-- **Tomiyama–Smith Transpose Norm Theorem**: for any finite index type $n$, the completely
bounded norm of matrix transposition $\tau_n : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ equals $|n|$. -/
@[simp] theorem norm_transposeCBMap (n : Type*) [Fintype n] :
    ‖transposeCBMap n‖ = Fintype.card n :=
  le_antisymm (norm_transposeCBMap_le_card n)
    ((card_le_norm_opAmplify_transposeCLM n).trans
      (CompletelyBoundedMap.norm_opAmplify_le_norm (Fintype.card n) (Fintype.card n)
        (transposeCBMap n)))

/-- At square amplification level $|n| \times |n|$, the transpose map already attains its full
completely bounded norm: $\|\tau_n^{(|n|)}\| = |n|$. -/
@[simp] theorem norm_opAmplify_transposeCLM_card (n : Type*) [Fintype n] :
    ‖(transposeCLM n).opAmplify (Fintype.card n) (Fintype.card n)‖ = Fintype.card n :=
  le_antisymm
    ((CompletelyBoundedMap.norm_opAmplify_le_norm (Fintype.card n) (Fintype.card n)
      (transposeCBMap n)).trans_eq (norm_transposeCBMap n))
    (card_le_norm_opAmplify_transposeCLM n)

/-- Specialization of the Tomiyama–Smith transpose CB norm formula to `Fin d`:
$\|\tau_d\|_{\mathrm{cb}} = d$ for every $d \in \mathbb{N}$. -/
theorem norm_transposeCBMap_fin (d : ℕ) :
    ‖transposeCBMap (Fin d)‖ = d := by
  simp

/-- Specialization of the level-$d$ transpose amplification norm formula to `Fin d`:
$\|\tau_d^{(d)}\| = d$ for every $d \in \mathbb{N}$. -/
theorem norm_opAmplify_transposeCLM_fin (d : ℕ) :
    ‖(transposeCLM (Fin d)).opAmplify d d‖ = d := by
  have h : ∀ {k : ℕ}, k = Fintype.card (Fin d) →
      ‖(transposeCLM (Fin d)).opAmplify k k‖ = (d : ℝ) := by
    rintro _ rfl
    simp
  exact h (Fintype.card_fin d).symm

/-- Concrete separation witness on the nontrivial unital C⋆-algebra $M_2(\mathbb{C})$: matrix
transposition $\tau_2$ is a unital positive linear isometry ($\|\tau_2\| = 1$) whose completely
bounded norm strictly exceeds its operator norm ($\|\tau_2\|_{\mathrm{cb}} = 2 > 1$), in contrast to
completely positive maps where Paulsen's theorem forces $\|\varphi\|_{\mathrm{cb}} = \|\varphi\|$.
-/
theorem norm_transposeCLM_lt_norm_transposeCBMap_fin_two :
    ‖transposeCLM (Fin 2)‖ = 1 ∧
      ‖transposeCBMap (Fin 2)‖ = 2 ∧
      ‖transposeCLM (Fin 2)‖ < ‖transposeCBMap (Fin 2)‖ := by
  have h1 : ‖transposeCLM (Fin 2)‖ = 1 := norm_transposeCLM (Fin 2)
  have h2 : ‖transposeCBMap (Fin 2)‖ = 2 := by simp
  exact ⟨h1, h2, by linarith⟩

end TransposeCBNorm

end CStarMatrix

namespace CStarAlgebra

/-- Negative witness for `CStarAlgebra.IsCStarOperatorSpace` on the nontrivial unital
C⋆-algebra $M_2(\mathbb{C})$: pulling back the canonical C⋆-operator space structure along the
linear isometry `CStarMatrix.transposeLinearIsometry` yields an `OperatorSpace` structure on
$M_2(\mathbb{C})$ that does not satisfy `CStarAlgebra.IsCStarOperatorSpace` (separated at
level $(2, 2)$ by `CStarMatrix.swapChoi (Fin 2)`, which has norm $1$ vs $2$). -/
theorem exists_not_isCStarOperatorSpace :
    ∃ O : OperatorSpace ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      ¬ @IsCStarOperatorSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) _ O := by
  let T : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗᵢ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.transposeLinearIsometry (Fin 2)
  let O0 : OperatorSpace ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := CStarAlgebra.instOperatorSpace
  let O : OperatorSpace ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { matrixNorm m n x := O0.matrixNorm m n (x.map T)
      matrixNorm_one_one v := by
        have hmap : (Matrix.of fun (_ _ : Fin 1) ↦ v).map T =
            Matrix.of fun (_ _ : Fin 1) ↦ T v := by ext i j; rfl
        rw [hmap, O0.matrixNorm_one_one, T.norm_map]
      matrixNorm_add_le x y := by
        have hmap : (x + y).map T = x.map T + y.map T := by ext i j; simp
        rw [hmap]
        exact O0.matrixNorm_add_le (x.map T) (y.map T)
      matrixNorm_smul c x := by
        have hmap : (c • x).map T = c • x.map T := by ext i j; simp
        rw [hmap, O0.matrixNorm_smul]
      ruan_bimodule_le α x β := by
        rw [Matrix.map_opBimodule]
        exact O0.ruan_bimodule_le α (x.map T) β
      ruan_blockDiag x y := by
        rw [Matrix.map_finBlockDiag, O0.ruan_blockDiag] }
  refine ⟨O, fun h ↦ ?_⟩
  have heq : O = O0 := h.eq_cstar
  let x : Matrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.swapChoi (Fin 2))
  have hval : O.matrixNorm 2 2 x = O0.matrixNorm 2 2 x :=
    congrArg (fun inst ↦ inst.matrixNorm 2 2 x) heq
  have hL : O.matrixNorm 2 2 x = 2 := by
    have hO : O.matrixNorm 2 2 x = O0.matrixNorm 2 2 (x.map T) := rfl
    rw [hO, CStarAlgebra.matrixNorm_apply]
    have hmap : CStarMatrix.ofMatrix (x.map T) =
        (CStarMatrix.swapChoi (Fin 2)).map (CStarMatrix.transposeLinearMap (Fin 2)) := by
      ext i j; rfl
    rw [hmap, CStarMatrix.map_transposeLinearMap_swapChoi, CStarMatrix.norm_universalChoi]
    norm_num
  have hR : O0.matrixNorm 2 2 x = 1 := by
    rw [CStarAlgebra.matrixNorm_apply]
    simp [x]
  linarith

end CStarAlgebra

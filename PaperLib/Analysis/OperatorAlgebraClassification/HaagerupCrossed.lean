module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.ConjOperator
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Lp.Reindex
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.Analysis.VonNeumannAlgebra.Density

import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Dyadic Crossed Product and Bounded Modular Data for Haagerup's Reduction

Under standard Lean axioms, crossed-product construction $N \rtimes_\sigma G$ over the countable
discrete dyadic
rationals $G = \bigcup_{n \ge 0} 2^{-n} \mathbb{Z} \subset \mathbb{Q}$, acting on the separable
Hilbert space $K' = \ell^2(G, K)$, together with its explicit bounded Tomita modular operators
$(\tilde{H}, \tilde{J}, \tilde{U})$ and canonical ucp compression $E_0 : \mathcal{B}(K')
\to \mathcal{B}(K)$.

## Main declarations
- `VonNeumannAlgebra.DyadicG`, `VonNeumannAlgebra.dyadicToReal`, `VonNeumannAlgebra.dyadicUnit`
- `VonNeumannAlgebra.conjOperatorRealStarAlgHom`, `VonNeumannAlgebra.conjOperator_cfc_real`
- `VonNeumannAlgebra.HaagerupSpace`, `VonNeumannAlgebra.lpShift`, `VonNeumannAlgebra.lpEmbed₀`,
  `VonNeumannAlgebra.lpCompress₀`, `VonNeumannAlgebra.ampliation_cfc_real`
- `VonNeumannAlgebra.crossedRep`, `VonNeumannAlgebra.crossedVNA`, `VonNeumannAlgebra.crossedOmega`,
  `VonNeumannAlgebra.crossedJ`, `VonNeumannAlgebra.crossedJEquiv`,
  `VonNeumannAlgebra.crossedOmega_isCyclic`, `VonNeumannAlgebra.crossedOmega_isSeparating`,
  `VonNeumannAlgebra.crossed_kms`
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal ENNReal

namespace VonNeumannAlgebra

/-! ### Section 1: Countable Discrete Dyadic Rationals `DyadicG` -/

section DyadicGroup

/-- Subgroup of dyadic rationals $\bigcup_{n \ge 0} 2^{-n}\mathbb{Z} \subseteq \mathbb{Q}$. -/
def dyadicSubgroup : AddSubgroup ℚ :=
  AddSubgroup.closure (Set.range fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ n)
/-- The countable discrete additive group of dyadic rationals $G = \mathbb{Z}[1/2]$. -/
def DyadicG : Type := dyadicSubgroup
/-- Additive commutative group structure on `DyadicG`. -/
instance : AddCommGroup DyadicG := inferInstanceAs (AddCommGroup dyadicSubgroup)
/-- Countability of `DyadicG`. -/
instance : Countable DyadicG := inferInstanceAs (Countable dyadicSubgroup)
/-- Decidable equality on `DyadicG`. -/
instance : DecidableEq DyadicG := inferInstanceAs (DecidableEq dyadicSubgroup)
/-- Underlying rational value of an element of `DyadicG`. -/
def dyadicToRat : DyadicG →+ ℚ := dyadicSubgroup.subtype
/-- `dyadicToRat` is injective. -/
theorem dyadicToRat_injective : Function.Injective dyadicToRat := Subtype.val_injective
/-- Real embedding $G \hookrightarrow \mathbb{R}$ of the dyadic rationals. -/
def dyadicToReal : DyadicG →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp dyadicToRat
/-- The $n$-th dyadic generator $2^{-n} \in G$. -/
def dyadicUnit (n : ℕ) : DyadicG := ⟨(2 : ℚ)⁻¹ ^ n, AddSubgroup.subset_closure ⟨n, rfl⟩⟩
/-- Rational value of `dyadicUnit n`. -/
@[simp] theorem dyadicToRat_dyadicUnit (n : ℕ) :
    dyadicToRat (dyadicUnit n) = (2 : ℚ)⁻¹ ^ n := rfl
/-- Real value of `dyadicUnit n`. -/
@[simp] theorem dyadicToReal_dyadicUnit (n : ℕ) :
    dyadicToReal (dyadicUnit n) = (2 : ℝ)⁻¹ ^ n := by
  change (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ n; simp
/-- Real value of an integer multiple of `dyadicUnit n`. -/
theorem dyadicToReal_zsmul_dyadicUnit (n : ℕ) (k : ℤ) :
    dyadicToReal (k • dyadicUnit n) = (k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  rw [map_zsmul, zsmul_eq_mul, dyadicToReal_dyadicUnit]
/-- Integer multiples of `dyadicUnit n` are injective. -/
theorem zsmul_dyadicUnit_injective (n : ℕ) :
    Function.Injective fun k : ℤ ↦ k • dyadicUnit n := by
  intro k m h
  have hq : dyadicToRat (k • dyadicUnit n) = dyadicToRat (m • dyadicUnit n) :=
    congrArg dyadicToRat h
  simp only [map_zsmul, dyadicToRat_dyadicUnit, zsmul_eq_mul] at hq
  exact Int.cast_injective (mul_right_cancel₀ (pow_ne_zero n (inv_ne_zero two_ne_zero)) hq)

end DyadicGroup

/-! ### Section 2: Antilinear Unitary Conjugation Helpers and Real CFC Intertwining -/

section AntiConj

/-- An antilinear inner-product-conjugating map preserves vector norms. -/
theorem norm_eq_of_antilinear_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {J : H → H}
    (hJ : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (x : H) : ‖J x‖ = ‖x‖ := by
  have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hJ]
  nlinarith [norm_nonneg (J x), norm_nonneg x]
/-- An isometry `star U * U = 1` preserves vector norms. -/
theorem norm_eq_of_unitary_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : star U * U = 1) (x : H) : ‖U x‖ = ‖x‖ := by
  have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hU, one_apply_eq_self]
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
  nlinarith [norm_nonneg (U x), norm_nonneg x]
/-- An isometry `star U * U = 1` has operator norm at most `1`. -/
theorem opNorm_le_one_of_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_eq_of_unitary_apply hU]

section AntiConjBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma antiConj_zero_vec {J : H → H}
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) : J 0 = 0 := by simpa using hJ_smul 0 0
/-- An antilinear map preserves vector subtraction. -/
theorem antiConj_sub_vec {J : H → H} (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) (x y : H) :
    J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, hJ_add, ← neg_one_smul ℂ y, hJ_smul, star_neg, star_one, neg_one_smul,
    ← sub_eq_add_neg]

end AntiConjBasic

section AntiConjComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation by an antilinear isometry equivalence `e` packaged as an `ℝ`-algebra
$*$-homomorphism `(H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H)`. -/
def conjOperatorRealStarAlgHom (e : H ≃ₗᵢ⋆[ℂ] H) :
    (H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun := e.conjOperator
  map_one' := e.conjOperator_one
  map_mul' := e.conjOperator_mul
  map_zero' := map_zero e.conjOperator
  map_add' := map_add e.conjOperator
  commutes' r := by
    change e.conjOperator (algebraMap ℂ (H →L[ℂ] H) (r : ℂ)) = algebraMap ℂ (H →L[ℂ] H) (r : ℂ)
    rw [e.conjOperator_algebraMap, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  map_star' := e.conjOperator_star
/-- Conjugation by `e` intertwines the real continuous functional calculus on self-adjoint
operators: `e.conjOperator (cfc f A) = cfc f (e.conjOperator A)`. -/
theorem conjOperator_cfc_real (e : H ≃ₗᵢ⋆[ℂ] H) (f : ℝ → ℝ) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hf : ContinuousOn f (spectrum ℝ A)) :
    e.conjOperator (cfc f A) = cfc f (e.conjOperator A) :=
  StarAlgHom.map_cfc (conjOperatorRealStarAlgHom e) f A hf e.conjOperator.continuous hA
    (hA.map (conjOperatorRealStarAlgHom e))

end AntiConjComplete

end AntiConj

/-! ### Section 3: Crossed-Product Hilbert Space `HaagerupSpace K` and Basic Operators -/

section CrossedSpace

/-- The Hilbert space $K' = \ell^2(G, K)$ on which the crossed product $N \rtimes_\sigma G$ acts. -/
abbrev HaagerupSpace (K : Type) [NormedAddCommGroup K] : Type := lp (fun _ : DyadicG ↦ K) 2

section CrossedSpaceInner

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Left-translation unitary operator $\lambda_h \in \mathcal{B}(\ell^2(G, K))$ given by
$(\lambda_h \xi)(g) = \xi(g - h)$. -/
def lpShift (h : DyadicG) : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  (LinearIsometryEquiv.lpCongrLeft 2 ℂ K (Equiv.addRight h)).toLinearIsometry.toContinuousLinearMap
/-- Coordinate evaluation of `lpShift h`. -/
@[simp] theorem lpShift_apply (h : DyadicG) (ξ : HaagerupSpace K) (g : DyadicG) :
    lpShift h ξ g = ξ (g - h) := by
  simp [lpShift, sub_eq_add_neg]
/-- `lpShift 0` is the identity operator. -/
@[simp] theorem lpShift_zero : lpShift (K := K) 0 = 1 := by ext ξ g; simp
/-- `lpShift` is a group homomorphism from `DyadicG` into bounded operators. -/
theorem lpShift_add (h₁ h₂ : DyadicG) :
    lpShift (K := K) (h₁ + h₂) = lpShift h₁ * lpShift h₂ := by ext ξ g; simp [sub_sub]
/-- Action of `lpShift h` on a single-coordinate vector. -/
@[simp] theorem lpShift_single (h g : DyadicG) (v : K) :
    lpShift h (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) =
      lp.single (E := fun _ : DyadicG ↦ K) 2 (g + h) v :=
  LinearIsometryEquiv.lpCongrLeft_single (Equiv.addRight h) g v
/-- Every shift operator `lpShift h` commutes with every constant diagonal ampliation. -/
theorem lpShift_commute_ampliation (h : DyadicG) (A : K →L[ℂ] K) :
    Commute (lpShift h) (lp.ampliation DyadicG 2 A) := by
  rw [commute_iff_eq]; ext ξ g; simp [lp.ampliation_apply_apply]
/-- `lp.ampliation ι 2 A` is injective whenever `A` is injective. -/
theorem ampliation_injective_of_injective {ι : Type*} {A : K →L[ℂ] K}
    (hA : Function.Injective A) : Function.Injective (lp.ampliation ι 2 A) := fun _ _ h ↦
  lp.ext <| funext fun g ↦ hA <| by
    simpa only [lp.ampliation_apply_apply] using congrArg (fun z : lp (fun _ : ι ↦ K) 2 ↦ z g) h

/-- Isometric embedding $V_0 : K \hookrightarrow \ell^2(G, K)$ into the $0$-coordinate. -/
def lpEmbed₀ : K →ₗᵢ[ℂ] HaagerupSpace K where
  toLinearMap :=
    { toFun := lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG)
      map_add' := lp.single_add (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG)
      map_smul' := fun c v ↦ lp.single_smul (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) c v }
  norm_map' := fun v ↦ lp.norm_single (E := fun _ : DyadicG ↦ K) (by norm_num) (0 : DyadicG) v
/-- Evaluation of `lpEmbed₀` at a vector. -/
@[simp] theorem lpEmbed₀_apply (v : K) :
    lpEmbed₀ v = lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v := rfl

end CrossedSpaceInner

section CrossedSpaceComplete

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `lp.ampliation` intertwines real continuous functional calculus on self-adjoint operators. -/
theorem ampliation_cfc_real {ι : Type*} (f : ℝ → ℝ) {A : K →L[ℂ] K} (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    lp.ampliation ι 2 (cfc f A) = cfc f (lp.ampliation ι 2 A) := by
  have hcont : Continuous (lp.ampliationStarAlgHom ι ℂ K) := by
    simpa [funext (lp.ampliationStarAlgHom_apply (ι := ι) (𝕜 := ℂ) (X := K))] using
      (lp.ampliation ι 2 (𝕜 := ℂ) (X := K) (Y := K)).continuous
  rw [← lp.ampliationStarAlgHom_apply (𝕜 := ℂ), ← lp.ampliationStarAlgHom_apply (𝕜 := ℂ)]
  exact StarAlgHom.map_cfc (R := ℝ) (lp.ampliationStarAlgHom ι ℂ K) f A hf hcont hA
    (hA.map (lp.ampliationStarAlgHom ι ℂ K))
/-- `lp.ampliation` preserves operator positivity. -/
theorem ampliation_nonneg {ι : Type*} {A : K →L[ℂ] K} (hA : 0 ≤ A) :
    0 ≤ lp.ampliation ι 2 A := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [← lp.ampliationStarAlgHom_apply (𝕜 := ℂ), map_mul, map_star]
  exact star_mul_self_nonneg _
/-- `lp.ampliation` is monotone with respect to operator order. -/
theorem ampliation_mono {ι : Type*} {A B : K →L[ℂ] K} (h : A ≤ B) :
    lp.ampliation ι 2 A ≤ lp.ampliation ι 2 B := by
  rw [← sub_nonneg, ← map_sub]
  exact ampliation_nonneg (sub_nonneg.mpr h)
/-- The adjoint of `lpShift h` is `lpShift (-h)`. -/
theorem star_lpShift (h : DyadicG) : star (lpShift (K := K) h) = lpShift (-h) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 := (LinearIsometryEquiv.lpCongrLeft 2 ℂ K (Equiv.addRight h)).inner_map_map
    (lpShift (-h) ξ) η
  have h2 : LinearIsometryEquiv.lpCongrLeft 2 ℂ K (Equiv.addRight h) (lpShift (-h) ξ) = ξ :=
    lp.ext <| funext fun g ↦ by simp
  rwa [h2] at h1
/-- Every left-translation operator `lpShift h` is unitary. -/
theorem lpShift_mem_unitary (h : DyadicG) :
    lpShift (K := K) h ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := by
  rw [Unitary.mem_iff, star_lpShift, ← lpShift_add, ← lpShift_add, neg_add_cancel,
    add_neg_cancel, lpShift_zero]
  exact ⟨rfl, rfl⟩
/-- The adjoint of `lpEmbed₀` extracts the `0`-coordinate of a vector. -/
theorem adjoint_lpEmbed₀_apply (ξ : HaagerupSpace K) :
    ContinuousLinearMap.adjoint lpEmbed₀.toContinuousLinearMap ξ = ξ 0 := by
  apply ext_inner_left ℂ; intro v; rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) (0 : DyadicG) v ξ

end CrossedSpaceComplete

/-- Canonical normal unital completely positive compression
$E_0(T) = V_0^* T V_0 : \mathcal{B}(\ell^2(G, K)) \to \mathcal{B}(K)$. -/
def lpCompress₀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (HaagerupSpace K →L[ℂ] HaagerupSpace K) →CP (K →L[ℂ] K) where
  toLinearMap :=
    { toFun := fun T ↦ T.compression (lpEmbed₀ (K := K)).toContinuousLinearMap
      map_add' := fun S T ↦ ContinuousLinearMap.compression_add S _ T
      map_smul' := fun c T ↦ ContinuousLinearMap.compression_smul T _ c }
  map_cstarMatrix_nonneg' := fun _ M hM ↦ by
    refine CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mpr fun ξ ↦ ?_
    simpa only [CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.compression_apply, ContinuousLinearMap.adjoint_inner_right] using
      (CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp hM) fun i ↦
        (lpEmbed₀ (K := K)).toContinuousLinearMap (ξ i)

section CrossedSpaceCompressLemmas

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Evaluation of the compression `lpCompress₀ K T` on a vector `v : K`. -/
theorem lpCompress₀_apply (T : HaagerupSpace K →L[ℂ] HaagerupSpace K) (v : K) :
    lpCompress₀ K T v = T (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v) 0 := by
  change (T.compression lpEmbed₀.toContinuousLinearMap) v = _
  rw [ContinuousLinearMap.compression_apply]
  exact adjoint_lpEmbed₀_apply (T (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v))
/-- `lpCompress₀` is unital. -/
@[simp] theorem lpCompress₀_one : lpCompress₀ K 1 = 1 := by ext v; rw [lpCompress₀_apply]; simp
/-- Action of `lpCompress₀` on a diagonal-times-shift monomial. -/
theorem lpCompress₀_mapCLM_mul_lpShift (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (h : DyadicG) :
    lpCompress₀ K (lp.mapCLM 2 T hM hT * lpShift h) = if h = 0 then T 0 else 0 := by
  ext v
  rw [lpCompress₀_apply, mul_apply_eq_comp]
  change T 0 ((lpShift h (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v)) 0) = _
  rw [lpShift_single, zero_add, lp.single_apply, Pi.single_apply]
  by_cases hh : h = 0
  · subst hh; simp
  · have hne : (0 : DyadicG) ≠ h := Ne.symm hh
    simp [hh, hne]

end CrossedSpaceCompressLemmas

end CrossedSpace

/-! ### Section 4: Crossed Product `N ⋊_σ G` and Bounded Modular Data -/

section CrossedProduct

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Crossed-product representation $\pi(x)$ acting on $\ell^2(G, K)$ by
$(\pi(x) \xi)(g) = U(-g) x U(g) (\xi(g))$. -/
def crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (HaagerupSpace K →L[ℂ] HaagerupSpace K) where
  toFun x := lp.mapCLM 2 (fun g ↦ U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g))
    (norm_nonneg x) fun g ↦ by
      calc ‖U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)‖
          ≤ ‖U_mod (-dyadicToReal g) * x‖ * ‖U_mod (dyadicToReal g)‖ := norm_mul_le _ _
        _ ≤ ‖U_mod (-dyadicToReal g)‖ * ‖x‖ * ‖U_mod (dyadicToReal g)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ 1 * ‖x‖ * 1 := by
            gcongr
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
        _ = ‖x‖ := by ring
  map_one' := by
    ext ξ g
    change (U_mod (-dyadicToReal g) * 1 * U_mod (dyadicToReal g)) (ξ g) = ξ g
    rw [mul_one, ← hU_star, (hU_unitary _).2]; rfl
  map_mul' x y := by
    ext ξ g
    have hmid : U_mod (dyadicToReal g) * U_mod (-dyadicToReal g) = 1 := by
      rw [← hU_star]; exact (hU_unitary _).1
    have hassoc : U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g) =
        (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) *
          (U_mod (-dyadicToReal g) * y * U_mod (dyadicToReal g)) := by
      calc U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g)
          = U_mod (-dyadicToReal g) * x * 1 * y * U_mod (dyadicToReal g) := by
            simp only [mul_one, mul_assoc]
        _ = U_mod (-dyadicToReal g) * x * (U_mod (dyadicToReal g) * U_mod (-dyadicToReal g)) *
              y * U_mod (dyadicToReal g) := by rw [hmid]
        _ = _ := by simp only [mul_assoc]
    change (U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g)) (ξ g) =
      ((U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) *
        (U_mod (-dyadicToReal g) * y * U_mod (dyadicToReal g))) (ξ g)
    rw [hassoc]
  map_zero' := by
    ext ξ g
    change (U_mod (-dyadicToReal g) * 0 * U_mod (dyadicToReal g)) (ξ g) = 0
    simp
  map_add' x y := by
    ext ξ g
    change (U_mod (-dyadicToReal g) * (x + y) * U_mod (dyadicToReal g)) (ξ g) =
      (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) (ξ g) +
        (U_mod (-dyadicToReal g) * y * U_mod (dyadicToReal g)) (ξ g)
    simp [mul_add, add_mul]
  commutes' c := by
    ext ξ g
    have hmid : U_mod (-dyadicToReal g) * U_mod (dyadicToReal g) = 1 := by
      rw [← hU_star]; exact (hU_unitary _).2
    change (U_mod (-dyadicToReal g) * algebraMap ℂ (K →L[ℂ] K) c * U_mod (dyadicToReal g)) (ξ g) =
      (algebraMap ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) c ξ) g
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      mul_smul_comm, smul_mul_assoc, mul_one, hmid]
  map_star' x := by
    rw [lp.star_mapCLM (L := ‖x‖) _ _ _ (norm_nonneg x) (fun g ↦ by
      rw [norm_star]
      calc ‖U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)‖
          ≤ ‖U_mod (-dyadicToReal g) * x‖ * ‖U_mod (dyadicToReal g)‖ := norm_mul_le _ _
        _ ≤ ‖U_mod (-dyadicToReal g)‖ * ‖x‖ * ‖U_mod (dyadicToReal g)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ 1 * ‖x‖ * 1 := by
            gcongr
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
        _ = ‖x‖ := by ring)]
    ext ξ g
    change (U_mod (-dyadicToReal g) * star x * U_mod (dyadicToReal g)) (ξ g) =
      (star (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g))) (ξ g)
    simp only [star_mul, hU_star, neg_neg, mul_assoc]

/-- Coordinate evaluation of `crossedRep`. -/
@[simp] theorem crossedRep_apply (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (x : K →L[ℂ] K) (ξ : HaagerupSpace K) (g : DyadicG) :
    crossedRep U_mod hU_unitary hU_star x ξ g =
      (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) (ξ g) := rfl
/-- Compressing `crossedRep ... x` to the `0`-coordinate recovers `x`. -/
theorem lpCompress₀_crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (x : K →L[ℂ] K) :
    lpCompress₀ K (crossedRep U_mod hU_unitary hU_star x) = x := by
  ext v; rw [lpCompress₀_apply, crossedRep_apply, map_zero, neg_zero, hU_zero, one_mul, mul_one]
  simp
/-- Covariance relation $\lambda_h \pi(x) \lambda_{-h} = \pi(U(h) x U(-h))$. -/
theorem lpShift_mul_crossedRep_mul_lpShift (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (h : DyadicG) (x : K →L[ℂ] K) :
    lpShift h * crossedRep U_mod hU_unitary hU_star x * lpShift (-h) =
      crossedRep U_mod hU_unitary hU_star
        (U_mod (dyadicToReal h) * x * U_mod (-dyadicToReal h)) := by
  ext ξ g
  have h1 : U_mod (-dyadicToReal (g - h)) = U_mod (-dyadicToReal g) * U_mod (dyadicToReal h) := by
    rw [map_sub, neg_sub, sub_eq_add_neg, add_comm, hU_add]
  have h2 : U_mod (dyadicToReal (g - h)) = U_mod (-dyadicToReal h) * U_mod (dyadicToReal g) := by
    rw [map_sub, sub_eq_neg_add, hU_add]
  have heq : U_mod (-dyadicToReal (g - h)) * x * U_mod (dyadicToReal (g - h)) =
      U_mod (-dyadicToReal g) * (U_mod (dyadicToReal h) * x * U_mod (-dyadicToReal h)) *
        U_mod (dyadicToReal g) := by
    rw [h1, h2]; simp only [mul_assoc]
  simpa only [mul_apply_eq_comp, lpShift_apply, crossedRep_apply, sub_neg_eq_add,
    sub_add_cancel] using congrArg (fun f : K →L[ℂ] K ↦ f (ξ g)) heq
/-- Conjugating `crossedRep ... x` by `lp.ampliation DyadicG 2 (U_mod t)` implements the modular
flow on `x`. -/
theorem ampliation_U_mul_crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (t : ℝ) (x : K →L[ℂ] K) :
    lp.ampliation DyadicG 2 (U_mod t) * crossedRep U_mod hU_unitary hU_star x *
        lp.ampliation DyadicG 2 (U_mod (-t)) =
      crossedRep U_mod hU_unitary hU_star (U_mod t * x * U_mod (-t)) := by
  ext ξ g
  simp only [mul_apply_eq_comp, lp.ampliation_apply_apply, crossedRep_apply]
  have hcomm (s r : ℝ) : U_mod s * U_mod r = U_mod r * U_mod s := by
    rw [← hU_add, ← hU_add, add_comm]
  have heq : U_mod t * (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) * U_mod (-t) =
      U_mod (-dyadicToReal g) * (U_mod t * x * U_mod (-t)) * U_mod (dyadicToReal g) := by
    calc U_mod t * (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) * U_mod (-t)
        = (U_mod t * U_mod (-dyadicToReal g)) * x * (U_mod (dyadicToReal g) * U_mod (-t)) := by
          simp only [mul_assoc]
      _ = (U_mod (-dyadicToReal g) * U_mod t) * x * (U_mod (-t) * U_mod (dyadicToReal g)) := by
          rw [hcomm t (-dyadicToReal g), hcomm (dyadicToReal g) (-t)]
      _ = _ := by simp only [mul_assoc]
  exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ g)) heq

/-- Generating set of the crossed-product von Neumann algebra $N \rtimes_\sigma G$. -/
def crossedGenSet (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    Set (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
  (crossedRep U_mod hU_unitary hU_star '' (N : Set (K →L[ℂ] K))) ∪ Set.range (lpShift (K := K))
/-- Crossed-product von Neumann algebra $\tilde{N} = N \rtimes_\sigma G$ on `HaagerupSpace K`. -/
def crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    VonNeumannAlgebra (HaagerupSpace K) :=
  VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star)
/-- Definitional unfolding of `crossedVNA`. -/
theorem crossedVNA_def (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    crossedVNA N U_mod hU_unitary hU_star =
      VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star) := rfl
/-- Every represented element `crossedRep ... x` with `x ∈ N` belongs to `crossedVNA`. -/
theorem crossedRep_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) {x : K →L[ℂ] K} (hx : x ∈ N) :
    crossedRep U_mod hU_unitary hU_star x ∈ crossedVNA N U_mod hU_unitary hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inl ⟨x, hx, rfl⟩)
/-- Every dyadic translation unitary `lpShift h` belongs to `crossedVNA`. -/
theorem lpShift_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (h : DyadicG) :
    lpShift (K := K) h ∈ crossedVNA N U_mod hU_unitary hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inr ⟨h, rfl⟩)

/-- Every element of `StarAlgebra.adjoin ℂ (crossedGenSet ...)` is a finite linear combination
of monomials `π(x) * λ(h)` with `x ∈ N`. -/
theorem mem_starAlgebraAdjoin_crossedGenSet (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {s : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
    s ∈ Submodule.span ℂ {T | ∃ (x : K →L[ℂ] K) (_ : x ∈ N) (h : DyadicG),
      T = crossedRep U_mod hU_unitary hU_star x * lpShift h} := by
  let S₀ : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    {T | ∃ (x : K →L[ℂ] K) (_ : x ∈ N) (h : DyadicG),
      T = crossedRep U_mod hU_unitary hU_star x * lpShift h}
  let L : Submodule ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) := Submodule.span ℂ S₀
  have hS₀_mul (A B : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hA : A ∈ S₀) (hB : B ∈ S₀) :
      A * B ∈ S₀ := by
    rcases hA with ⟨x, hx, h₁, rfl⟩; rcases hB with ⟨y, hy, h₂, rfl⟩
    refine ⟨x * (U_mod (dyadicToReal h₁) * y * U_mod (-dyadicToReal h₁)),
      N.mul_mem hx (hU_N _ y hy), h₁ + h₂, ?_⟩
    rw [map_mul, lpShift_add, ← lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add]
    have hinv : lpShift (K := K) (-h₁) * lpShift h₁ = 1 := by
      rw [← lpShift_add, neg_add_cancel, lpShift_zero]
    calc crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            (crossedRep U_mod hU_unitary hU_star y * lpShift h₂)
        = crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            crossedRep U_mod hU_unitary hU_star y * 1 * lpShift h₂ := by
          simp only [mul_one, mul_assoc]
      _ = crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            crossedRep U_mod hU_unitary hU_star y * (lpShift (-h₁) * lpShift h₁) * lpShift h₂ := by
          rw [hinv]
      _ = _ := by simp only [mul_assoc]
  have hS₀_star (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hA : A ∈ S₀) : star A ∈ S₀ := by
    rcases hA with ⟨x, hx, h, rfl⟩
    refine ⟨U_mod (-dyadicToReal h) * star x * U_mod (dyadicToReal h),
      by simpa using hU_N (-dyadicToReal h) (star x) (star_mem hx), -h, ?_⟩
    rw [star_mul, star_lpShift, ← map_star]
    have hcov := lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add (-h) (star x)
    simp only [map_neg, neg_neg] at hcov
    have hinv : lpShift (K := K) h * lpShift (-h) = 1 := by
      rw [← lpShift_add, add_neg_cancel, lpShift_zero]
    rw [← hcov, mul_assoc, mul_assoc, hinv, mul_one]
  let A_star : StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    { carrier := L
      mul_mem' := fun {a b} ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem u hu =>
          induction hb using Submodule.span_induction with
          | mem v hv => exact Submodule.subset_span (hS₀_mul u v hu hv)
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact L.add_mem ih₁ ih₂
          | smul c _ _ ih => rw [mul_smul_comm]; exact L.smul_mem c ih
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact L.add_mem ih₁ ih₂
        | smul c _ _ ih => rw [smul_mul_assoc]; exact L.smul_mem c ih
      one_mem' := Submodule.subset_span ⟨1, N.one_mem, 0, by simp⟩
      add_mem' := fun ha hb ↦ L.add_mem ha hb
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact L.smul_mem c (Submodule.subset_span ⟨1, N.one_mem, 0, by simp⟩)
      star_mem' := fun {a} ha ↦ by
        induction ha using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span (hS₀_star u hu)
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact L.add_mem ih₁ ih₂
        | smul c _ _ ih => rw [star_smul]; exact L.smul_mem (star c) ih }
  exact (StarAlgebra.adjoin_le (S := A_star) (by
    rintro T (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
    · exact Submodule.subset_span ⟨x, hx, 0, by simp⟩
    · exact Submodule.subset_span ⟨1, N.one_mem, h, by simp⟩)) hs

/-- `lpCompress₀` maps the entire crossed-product von Neumann algebra `crossedVNA` into `N`. -/
theorem lpCompress₀_mem_of_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    lpCompress₀ K y ∈ N := by
  have hmem_adjoin (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
      lpCompress₀ K s ∈ N := by
    have hsp := mem_starAlgebraAdjoin_crossedGenSet N U_mod hU_unitary hU_star hU_add hU_N hs
    clear hs
    induction hsp using Submodule.span_induction with
    | mem T hT =>
      rcases hT with ⟨x, hx, h, rfl⟩
      have hcmp : lpCompress₀ K (crossedRep U_mod hU_unitary hU_star x * lpShift h) =
          if h = 0 then x else 0 := by
        ext v
        rw [lpCompress₀_apply, mul_apply_eq_comp, crossedRep_apply, lpShift_single, zero_add,
          lp.single_apply, Pi.single_apply]
        by_cases hh : h = 0
        · subst hh; simp [hU_zero]
        · have hne : (0 : DyadicG) ≠ h := Ne.symm hh
          simp [hh, hne]
      rw [hcmp]; split_ifs <;> [exact hx; exact N.zero_mem]
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact N.add_mem iha ihb
    | smul c _ _ iha => rw [map_smul]; exact N.smul_mem iha c
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  ext v
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  let δ : ℝ := ε / (‖B‖ + 2)
  have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg B])
  let vecs : Fin 2 → HaagerupSpace K :=
    ![lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v,
      lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v)]
  obtain ⟨s, hs, happrox⟩ :=
    VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs hδ
  have hcomm_s : lpCompress₀ K s * B = B * lpCompress₀ K s :=
    (VonNeumannAlgebra.mem_commutant_iff.mp hB) (lpCompress₀ K s) (hmem_adjoin s hs)
  have h0 : ‖lpCompress₀ K y v - lpCompress₀ K s v‖ < δ := by
    rw [lpCompress₀_apply, lpCompress₀_apply]
    exact (lp.norm_apply_le_norm (by norm_num)
      (y (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v) -
        s (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v)) (0 : DyadicG)).trans_lt
      (happrox 0)
  have h1 : ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ < δ := by
    rw [lpCompress₀_apply, lpCompress₀_apply]
    exact (lp.norm_apply_le_norm (by norm_num)
      (y (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v)) -
        s (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v))) (0 : DyadicG)).trans_lt
      (happrox 1)
  have hdiff : (B * lpCompress₀ K y) v - (lpCompress₀ K y * B) v =
      B (lpCompress₀ K y v - lpCompress₀ K s v) -
        (lpCompress₀ K y (B v) - lpCompress₀ K s (B v)) := by
    have hs_v : B (lpCompress₀ K s v) = lpCompress₀ K s (B v) :=
      (congrArg (fun f : K →L[ℂ] K ↦ f v) hcomm_s).symm
    simp only [mul_apply_eq_comp, map_sub, hs_v]; abel
  rw [hdiff]
  calc ‖B (lpCompress₀ K y v - lpCompress₀ K s v) -
          (lpCompress₀ K y (B v) - lpCompress₀ K s (B v))‖
      ≤ ‖B (lpCompress₀ K y v - lpCompress₀ K s v)‖ +
          ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖lpCompress₀ K y v - lpCompress₀ K s v‖ +
          ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ := by gcongr; exact B.le_opNorm _
    _ ≤ ‖B‖ * δ + δ := by gcongr
    _ = (‖B‖ + 1) * δ := by ring
    _ ≤ (‖B‖ + 2) * δ := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg B])

/-- Conjugation by `lp.ampliation DyadicG 2 (U_mod t)` preserves `crossedVNA`. -/
theorem ampliation_U_conj_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (t : ℝ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    lp.ampliation DyadicG 2 (U_mod t) * y * lp.ampliation DyadicG 2 (U_mod (-t)) ∈
      crossedVNA N U_mod hU_unitary hU_star := by
  have hu : lp.ampliation DyadicG 2 (U_mod t) ∈
      unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := by
    rw [Unitary.mem_iff, lp.star_ampliation, ← lp.ampliation_mul, ← lp.ampliation_mul,
      (hU_unitary t).2, (hU_unitary t).1, lp.ampliation_one]
    exact ⟨rfl, rfl⟩
  have hstar_eq : star (lp.ampliation DyadicG 2 (U_mod t)) =
      lp.ampliation DyadicG 2 (U_mod (-t)) := by
    rw [lp.star_ampliation, hU_star]
  rw [← hstar_eq]
  refine VonNeumannAlgebra.conj_mem_adjoin hu ?_ hy
  rintro T (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
  · rw [hstar_eq, ampliation_U_mul_crossedRep U_mod hU_unitary hU_star hU_add]
    exact Or.inl ⟨U_mod t * x * U_mod (-t), hU_N t x hx, rfl⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [hstar_eq, ← (lpShift_commute_ampliation h (U_mod t)).eq, mul_assoc, ← lp.ampliation_mul,
      ← hU_star, (hU_unitary t).1, lp.ampliation_one, mul_one]

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega \in \ell^2(G, K)$. -/
def crossedOmega (Ω : K) : HaagerupSpace K :=
  lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) Ω
omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Definitional unfolding of `crossedOmega Ω`. -/
theorem crossedOmega_def (Ω : K) :
    crossedOmega Ω = lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) Ω := rfl
omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- The vacuum vector `crossedOmega Ω` has the same norm as `Ω`. -/
@[simp] theorem norm_crossedOmega (Ω : K) : ‖crossedOmega Ω‖ = ‖Ω‖ :=
  lp.norm_single (E := fun _ : DyadicG ↦ K) (by norm_num) (0 : DyadicG) Ω

/-- The modular conjugation $\tilde{J} : K' \to K'$ on $\ell^2(G, K)$ given by
$(\tilde{J} \xi)(g) = U(-g) (J (\xi(-g)))$. -/
def crossedJ (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ : HaagerupSpace K) : HaagerupSpace K :=
  ⟨fun g ↦ U_mod (-dyadicToReal g) (J (ξ (-g))), by
    change Memℓp (fun g : DyadicG ↦ U_mod (-dyadicToReal g) (J (ξ (-g)))) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hbase := ((Equiv.neg DyadicG).summable_iff
      (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp ξ).summable (by norm_num))
    refine hbase.congr fun g ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply,
      norm_eq_of_unitary_apply (hU_unitary _).2, norm_eq_of_antilinear_inner hJ_inner]⟩
/-- Coordinate evaluation of `crossedJ`. -/
@[simp] theorem crossedJ_apply (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ : HaagerupSpace K) (g : DyadicG) :
    crossedJ U_mod J hJ_inner hU_unitary ξ g = U_mod (-dyadicToReal g) (J (ξ (-g))) := rfl
/-- `crossedJ` is additive. -/
theorem crossedJ_add (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ η : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (ξ + η) =
      crossedJ U_mod J hJ_inner hU_unitary ξ + crossedJ U_mod J hJ_inner hU_unitary η := by
  ext g; simp [hJ_add]
/-- `crossedJ` is conjugate-linear for complex scalar multiplication. -/
theorem crossedJ_smul (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (c : ℂ) (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (c • ξ) =
      star c • crossedJ U_mod J hJ_inner hU_unitary ξ := by ext g; simp [hJ_smul]
/-- `crossedJ` conjugates inner products on `HaagerupSpace K`. -/
theorem crossedJ_inner (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ η : HaagerupSpace K) :
    ⟪crossedJ U_mod J hJ_inner hU_unitary ξ,
      crossedJ U_mod J hJ_inner hU_unitary η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K)
    (crossedJ U_mod J hJ_inner hU_unitary ξ) (crossedJ U_mod J hJ_inner hU_unitary η)
  have h2 := (Equiv.neg DyadicG).hasSum_iff.mpr
    (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) η ξ)
  refine h1.unique (h2.congr_fun fun g ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, crossedJ_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, (hU_unitary _).2, one_apply_eq_self, hJ_inner]
/-- Continuity of `crossedJ`. -/
theorem continuous_crossedJ (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1) :
    Continuous (crossedJ U_mod J hJ_inner hU_unitary) :=
  Isometry.continuous fun ξ η ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← antiConj_sub_vec (crossedJ_add U_mod J hJ_add hJ_inner hU_unitary)
        (crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary),
      norm_eq_of_antilinear_inner (crossedJ_inner U_mod J hJ_inner hU_unitary)]
/-- `crossedJ` is involutive when `J` is involutive and commutes with `U_mod`. -/
theorem crossedJ_invol (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (crossedJ U_mod J hJ_inner hU_unitary ξ) = ξ := by
  ext g; rw [crossedJ_apply, crossedJ_apply, map_neg, neg_neg, hU_J, hJ_invol,
    ← mul_apply_eq_comp, ← hU_star, (hU_unitary _).2, one_apply_eq_self, neg_neg]
/-- `crossedJ` fixes the vacuum vector `crossedOmega Ω`. -/
theorem crossedJ_omega (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K) (Ω : K)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_Ω : J Ω = Ω)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_zero : U_mod 0 = 1) :
    crossedJ U_mod J hJ_inner hU_unitary (crossedOmega Ω) = crossedOmega Ω := by
  ext g; rw [crossedJ_apply, crossedOmega, lp.single_apply, lp.single_apply, Pi.single_apply,
    Pi.single_apply]
  by_cases hg : g = 0
  · subst hg; simp [hJ_Ω, hU_zero]
  · have hng : -g ≠ 0 := neg_ne_zero.mpr hg; simp [hg, hng, antiConj_zero_vec hJ_smul]
/-- `crossedJ` intertwines `lp.ampliation DyadicG 2 H_mod` with
`2 - lp.ampliation DyadicG 2 H_mod`. -/
theorem crossedJ_H (H_mod : K →L[ℂ] K) (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_H : ∀ x : K, J (H_mod x) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (J x))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
    (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (lp.ampliation DyadicG 2 H_mod ξ) =
      ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - lp.ampliation DyadicG 2 H_mod)
        (crossedJ U_mod J hJ_inner hU_unitary ξ) := by
  ext g
  simp only [crossedJ_apply, lp.ampliation_apply_apply, hJ_H, sub_apply, smul_apply,
    one_apply_eq_self, map_sub]
  change U_mod (-dyadicToReal g) ((2 : ℝ) • J (ξ (-g))) -
      U_mod (-dyadicToReal g) (H_mod (J (ξ (-g)))) =
    (2 : ℝ) • U_mod (-dyadicToReal g) (J (ξ (-g))) -
      H_mod (U_mod (-dyadicToReal g) (J (ξ (-g))))
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  congr 1; exact congrArg (fun f : K →L[ℂ] K ↦ f (J (ξ (-g)))) (hU_H (-dyadicToReal g))
/-- `crossedJ` commutes with the diagonal modular unitary `lp.ampliation DyadicG 2 (U_mod t)`. -/
theorem crossedJ_U (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (t : ℝ) (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (lp.ampliation DyadicG 2 (U_mod t) ξ) =
      lp.ampliation DyadicG 2 (U_mod t) (crossedJ U_mod J hJ_inner hU_unitary ξ) := by
  ext g
  rw [crossedJ_apply, lp.ampliation_apply_apply, lp.ampliation_apply_apply, crossedJ_apply, hU_J,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← hU_add, ← hU_add, add_comm]

/-- `crossedJ` packaged as an involutive antilinear isometry equivalence
`HaagerupSpace K ≃ₗᵢ⋆[ℂ] HaagerupSpace K`. -/
def crossedJEquiv (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ)) :
    HaagerupSpace K ≃ₗᵢ⋆[ℂ] HaagerupSpace K where
  toFun := crossedJ U_mod J hJ_inner hU_unitary
  invFun := crossedJ U_mod J hJ_inner hU_unitary
  map_add' := crossedJ_add U_mod J hJ_add hJ_inner hU_unitary
  map_smul' := crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary
  left_inv := crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  right_inv := crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  norm_map' := norm_eq_of_antilinear_inner (crossedJ_inner U_mod J hJ_inner hU_unitary)
/-- Forward application of `crossedJEquiv`. -/
@[simp] theorem crossedJEquiv_apply (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ)) (ξ : HaagerupSpace K) :
    crossedJEquiv U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary hU_star hU_J ξ =
      crossedJ U_mod J hJ_inner hU_unitary ξ := rfl
/-- Inverse application of `crossedJEquiv`. -/
@[simp] theorem crossedJEquiv_symm_apply (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ)) (ξ : HaagerupSpace K) :
    (crossedJEquiv U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary hU_star hU_J).symm ξ =
      crossedJ U_mod J hJ_inner hU_unitary ξ := rfl

/-- `J̃ N_tilde J̃ ⊆ N_tilde'`: conjugating any element of `crossedVNA` by `crossedJEquiv` yields an
element of its commutant. -/
theorem conjOperator_crossedJ_mem_commutant (N : VonNeumannAlgebra K)
    (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hJ_N : ∀ x : K →L[ℂ] K, x ∈ N →
      ∃ y : K →L[ℂ] K, y ∈ N.commutant ∧ ∀ ξ : K, y ξ = J (x (J ξ)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    (crossedJEquiv U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary hU_star hU_J).conjOperator
      y ∈ (crossedVNA N U_mod hU_unitary hU_star).commutant := by
  let J' := crossedJEquiv U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary hU_star hU_J
  let M := crossedVNA N U_mod hU_unitary hU_star
  have hgen (T : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hT : T ∈ crossedGenSet N U_mod hU_unitary hU_star) :
      J'.conjOperator T ∈ M.commutant := by
    change J'.conjOperator T ∈
      (VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star)).commutant
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    have hcomm_gen (S : HaagerupSpace K →L[ℂ] HaagerupSpace K)
        (hS : S ∈ crossedGenSet N U_mod hU_unitary hU_star) :
        S * J'.conjOperator T = J'.conjOperator T * S := by
      rcases hT with ⟨x, hx, rfl⟩ | ⟨h, rfl⟩
      · obtain ⟨x', hx', hx'_eq⟩ := hJ_N x hx
        have hT_eq : J'.conjOperator (crossedRep U_mod hU_unitary hU_star x) =
            lp.ampliation DyadicG 2 x' := by
          ext ξ g
          dsimp only [J']
          simp only [LinearIsometryEquiv.conjOperator_apply, crossedJEquiv_apply,
            crossedJEquiv_symm_apply, crossedJ_apply, crossedRep_apply,
            lp.ampliation_apply_apply, map_neg, neg_neg, hx'_eq]
          have h1 : (U_mod (dyadicToReal g) * x * U_mod (-dyadicToReal g))
              (U_mod (dyadicToReal g) (J (ξ g))) = U_mod (dyadicToReal g) (x (J (ξ g))) := by
            rw [← hU_star, mul_apply_eq_comp (U_mod _ * x), ← mul_apply_eq_comp (star _),
              (hU_unitary _).2, one_apply_eq_self, mul_apply_eq_comp]
          rw [h1, hU_J, ← mul_apply_eq_comp, ← hU_star, (hU_unitary _).2, one_apply_eq_self]
        rw [hT_eq]
        rcases hS with ⟨a, ha, rfl⟩ | ⟨k, rfl⟩
        · ext ξ g
          simp only [mul_apply_eq_comp, crossedRep_apply, lp.ampliation_apply_apply]
          have ha_g : U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g) ∈ N := by
            simpa using hU_N (-dyadicToReal g) a ha
          exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ g))
            ((VonNeumannAlgebra.mem_commutant_iff.mp hx') _ ha_g)
        · exact (lpShift_commute_ampliation k x').eq
      · have hT_eq (ξ : HaagerupSpace K) (g : DyadicG) :
            J'.conjOperator (lpShift h) ξ g = U_mod (dyadicToReal h) (ξ (g + h)) := by
          dsimp only [J']
          simp only [LinearIsometryEquiv.conjOperator_apply, crossedJEquiv_apply,
            crossedJEquiv_symm_apply, crossedJ_apply, lpShift_apply]
          have hneg : -(-g - h) = g + h := by abel
          rw [hneg, hU_J, hJ_invol, ← mul_apply_eq_comp, ← hU_add]
          have harg : -dyadicToReal g + -dyadicToReal (-g - h) = dyadicToReal h := by
            rw [map_sub, map_neg]; ring
          rw [harg]
        rcases hS with ⟨a, _, rfl⟩ | ⟨k, rfl⟩
        · ext ξ g
          simp only [mul_apply_eq_comp, crossedRep_apply, hT_eq]
          have h1 : U_mod (dyadicToReal h) * U_mod (-dyadicToReal (g + h)) =
              U_mod (-dyadicToReal g) := by
            rw [← hU_add, map_add]; congr 1; ring
          have h2 : U_mod (dyadicToReal (g + h)) =
              U_mod (dyadicToReal g) * U_mod (dyadicToReal h) := by
            rw [map_add, hU_add]
          have heq : (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) *
              U_mod (dyadicToReal h) = U_mod (dyadicToReal h) *
                (U_mod (-dyadicToReal (g + h)) * a * U_mod (dyadicToReal (g + h))) := by
            calc (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * U_mod (dyadicToReal h)
                = U_mod (-dyadicToReal g) * a *
                    (U_mod (dyadicToReal g) * U_mod (dyadicToReal h)) := by simp only [mul_assoc]
              _ = (U_mod (dyadicToReal h) * U_mod (-dyadicToReal (g + h))) * a *
                    U_mod (dyadicToReal (g + h)) := by rw [h1, h2]
              _ = _ := by simp only [mul_assoc]
          exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ (g + h))) heq
        · ext ξ g
          simp only [mul_apply_eq_comp, lpShift_apply, hT_eq]
          have hidx : g - k + h = g + h - k := by abel
          rw [hidx]
    rintro S (hS | hS)
    · exact hcomm_gen S hS
    · rw [Set.mem_star] at hS
      rcases hS with ⟨x, hx, hSx⟩ | ⟨k, hSk⟩
      · have hS_eq : S = crossedRep U_mod hU_unitary hU_star (star x) := by
          rw [← star_star S, ← hSx, ← map_star]
        exact hcomm_gen S (hS_eq ▸ Or.inl ⟨star x, star_mem hx, rfl⟩)
      · have hS_eq : S = lpShift (-k) := by rw [← star_star S, ← hSk, star_lpShift]
        exact hcomm_gen S (hS_eq ▸ Or.inr ⟨-k, rfl⟩)
  have hadj (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
      J'.conjOperator s ∈ M.commutant := by
    let S' : StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
      { carrier := {a | J'.conjOperator a ∈ M.commutant}
        mul_mem' := fun {a b} ha hb ↦ by
          change J'.conjOperator (a * b) ∈ M.commutant
          rw [J'.conjOperator_mul]; exact M.commutant.mul_mem ha hb
        one_mem' := by
          change J'.conjOperator 1 ∈ M.commutant
          rw [J'.conjOperator_one]; exact M.commutant.one_mem
        add_mem' := fun {a b} ha hb ↦ by
          change J'.conjOperator (a + b) ∈ M.commutant
          rw [map_add]; exact M.commutant.add_mem ha hb
        zero_mem' := by
          change J'.conjOperator 0 ∈ M.commutant
          rw [map_zero]; exact M.commutant.zero_mem
        algebraMap_mem' := fun c ↦ by
          change J'.conjOperator (algebraMap ℂ _ c) ∈ M.commutant
          rw [J'.conjOperator_algebraMap]
          exact M.commutant.algebraMap_mem (starRingEnd ℂ c)
        star_mem' := fun {a} ha ↦ by
          change J'.conjOperator (star a) ∈ M.commutant
          rw [J'.conjOperator_star]; exact star_mem ha }
    exact (StarAlgebra.adjoin_le (S := S') hgen) hs
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro A hA
  ext1 ξ
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  let δ : ℝ := ε / (‖A‖ + 2)
  have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg A])
  let vecs : Fin 2 → HaagerupSpace K := ![J'.symm ξ, J'.symm (A ξ)]
  obtain ⟨s, hs, happrox⟩ :=
    VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs hδ
  have hcomm_s : A * J'.conjOperator s = J'.conjOperator s * A :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hadj s hs)) A hA
  have h0 : ‖J'.conjOperator y ξ - J'.conjOperator s ξ‖ < δ := by
    rw [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.conjOperator_apply,
      ← map_sub, J'.norm_map]
    exact happrox 0
  have h1 : ‖J'.conjOperator y (A ξ) - J'.conjOperator s (A ξ)‖ < δ := by
    rw [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.conjOperator_apply,
      ← map_sub, J'.norm_map]
    exact happrox 1
  have hdiff : (A * J'.conjOperator y) ξ - (J'.conjOperator y * A) ξ =
      A (J'.conjOperator y ξ - J'.conjOperator s ξ) -
        (J'.conjOperator y (A ξ) - J'.conjOperator s (A ξ)) := by
    have hs_ξ : A (J'.conjOperator s ξ) = J'.conjOperator s (A ξ) :=
      congrArg (fun f : HaagerupSpace K →L[ℂ] HaagerupSpace K ↦ f ξ) hcomm_s
    simp only [mul_apply_eq_comp, map_sub, hs_ξ]; abel
  rw [hdiff]
  calc ‖A (J'.conjOperator y ξ - J'.conjOperator s ξ) -
          (J'.conjOperator y (A ξ) - J'.conjOperator s (A ξ))‖
      ≤ ‖A (J'.conjOperator y ξ - J'.conjOperator s ξ)‖ +
          ‖J'.conjOperator y (A ξ) - J'.conjOperator s (A ξ)‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖J'.conjOperator y ξ - J'.conjOperator s ξ‖ +
          ‖J'.conjOperator y (A ξ) - J'.conjOperator s (A ξ)‖ := by gcongr; exact A.le_opNorm _
    _ ≤ ‖A‖ * δ + δ := by gcongr
    _ = (‖A‖ + 1) * δ := by ring
    _ ≤ (‖A‖ + 2) * δ := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg A])

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega$ is cyclic for `crossedVNA`
whenever `Ω` is cyclic for `N`. -/
theorem crossedOmega_isCyclic (N : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (crossedVNA N U_mod hU_unitary hU_star).IsCyclicVector (crossedOmega Ω) := by
  let M := crossedVNA N U_mod hU_unitary hU_star
  rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  have hsingle (g : DyadicG) (v : K) :
      lp.single (E := fun _ : DyadicG ↦ K) 2 g v ∈ M.cyclicSubspace (crossedOmega Ω) := by
    have hv : v ∈ N.cyclicSubspace Ω := by
      rw [VonNeumannAlgebra.isCyclicVector_iff.mp hΩ_cyc]; trivial
    have hclosed : IsClosed (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
      Submodule.isClosed_topologicalClosure _
    have hpre : N.cyclicSubspace Ω ≤
        (M.cyclicSubspace (crossedOmega Ω)).comap (lp.singleContinuousLinearMap ℂ
          (fun _ : DyadicG ↦ K) 2 g).toLinearMap := by
      rw [VonNeumannAlgebra.cyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        (hclosed.preimage (lp.singleContinuousLinearMap ℂ (fun _ : DyadicG ↦ K) 2 g).continuous)
      rintro _ ⟨x, hx, rfl⟩
      change lp.single (E := fun _ : DyadicG ↦ K) 2 g (x Ω) ∈ M.cyclicSubspace (crossedOmega Ω)
      let y : K →L[ℂ] K := U_mod (dyadicToReal g) * x * U_mod (-dyadicToReal g)
      have hy : y ∈ N := hU_N (dyadicToReal g) x hx
      have heq : (crossedRep U_mod hU_unitary hU_star y * lpShift (K := K) g) (crossedOmega Ω) =
          lp.single (E := fun _ : DyadicG ↦ K) 2 g (x Ω) := by
        ext h
        rw [mul_apply_eq_comp, crossedRep_apply, crossedOmega, lpShift_single, zero_add,
          lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs with hh
        · subst hh
          simp only [y, ← hU_star]
          have hu := (hU_unitary (dyadicToReal h)).2
          calc (star (U_mod (dyadicToReal h)) *
                  (U_mod (dyadicToReal h) * x * star (U_mod (dyadicToReal h))) *
                  U_mod (dyadicToReal h)) Ω
              = ((star (U_mod (dyadicToReal h)) * U_mod (dyadicToReal h)) * x *
                  (star (U_mod (dyadicToReal h)) * U_mod (dyadicToReal h))) Ω := by
                simp only [mul_assoc]
            _ = x Ω := by rw [hu, one_mul, mul_one]
        · simp
      rw [← heq]
      exact Submodule.le_topologicalClosure _ ⟨_, M.mul_mem
        (crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star hy)
        (lpShift_mem_crossedVNA N U_mod hU_unitary hU_star g), rfl⟩
    exact hpre hv
  intro ξ _
  have hclosed : IsClosed (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ :=
    ((lp.hasSum_single (by norm_num) ξ).eventually (Metric.ball_mem_nhds ξ hε)).exists
  refine ⟨∑ g ∈ s, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g),
    Submodule.sum_mem _ fun g _ ↦ hsingle g (ξ g), ?_⟩
  rw [dist_comm]; exact hs

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega$ is separating for `crossedVNA`. -/
theorem crossedOmega_isSeparating (N : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x) (hJ_Ω : J Ω = Ω)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hJ_N : ∀ x : K →L[ℂ] K, x ∈ N →
      ∃ y : K →L[ℂ] K, y ∈ N.commutant ∧ ∀ ξ : K, y ξ = J (x (J ξ)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (crossedOmega Ω) := by
  let M := crossedVNA N U_mod hU_unitary hU_star
  let J' := crossedJEquiv U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary hU_star hU_J
  have hJ'_Ω : J' (crossedOmega Ω) = crossedOmega Ω :=
    crossedJ_omega U_mod J Ω hJ_smul hJ_inner hJ_Ω hU_unitary hU_zero
  have hcyc : M.IsCyclicVector (crossedOmega Ω) :=
    crossedOmega_isCyclic N Ω hΩ_cyc U_mod hU_unitary hU_star hU_N
  rw [VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant,
    VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hJξ : J'.symm ξ ∈ (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) := by
    rw [VonNeumannAlgebra.isCyclicVector_iff.mp hcyc]; trivial
  have hclosed : IsClosed (M.commutant.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
    Submodule.isClosed_topologicalClosure _
  have hsub : (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) ⊆
      J' ⁻¹' (M.commutant.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) := by
    rw [VonNeumannAlgebra.cyclicSubspace_def, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (hclosed.preimage J'.continuous)
    rintro _ ⟨y, hy, rfl⟩
    change J' (y (crossedOmega Ω)) ∈ M.commutant.cyclicSubspace (crossedOmega Ω)
    have hmem : J'.conjOperator y ∈ M.commutant :=
      conjOperator_crossedJ_mem_commutant N U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary
        hU_star hU_add hU_J hJ_N hU_N hy
    have heq : J'.conjOperator y (crossedOmega Ω) = J' (y (crossedOmega Ω)) := by
      rw [LinearIsometryEquiv.conjOperator_apply, crossedJEquiv_symm_apply]
      change J' (y (J' (crossedOmega Ω))) = J' (y (crossedOmega Ω))
      rw [hJ'_Ω]
    rw [← heq]
    exact Submodule.le_topologicalClosure _ ⟨_, hmem, rfl⟩
  have hmem := hsub hJξ
  change J' (J'.symm ξ) ∈ M.commutant.cyclicSubspace (crossedOmega Ω) at hmem
  rwa [J'.apply_symm_apply] at hmem

/-- **Bounded KMS identity on `crossedVNA`**: for every `y ∈ crossedVNA`,
`√(2 - H̃) (y Ω̃) = √H̃ (J̃ (star y Ω̃))`. -/
theorem crossed_kms (N : VonNeumannAlgebra K) (Ω : K)
    (H_mod : K →L[ℂ] K) (J : K → K) (U_mod : ℝ → (K →L[ℂ] K))
    (hH_sa : IsSelfAdjoint H_mod)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_Ω : ∀ t : ℝ, U_mod t Ω = Ω)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
    (hS_N : ∀ x : K →L[ℂ] K, x ∈ N →
      cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω) =
        cfc Real.sqrt H_mod (J ((star x) Ω)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    cfc Real.sqrt
        ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - lp.ampliation DyadicG 2 H_mod)
        (y (crossedOmega Ω)) =
      cfc Real.sqrt (lp.ampliation DyadicG 2 H_mod)
        (crossedJ U_mod J hJ_inner hU_unitary ((star y) (crossedOmega Ω))) := by
  let H' := lp.ampliation DyadicG 2 H_mod
  let J' := crossedJ U_mod J hJ_inner hU_unitary
  have hJ'_inner : ∀ ξ η : HaagerupSpace K, ⟪J' ξ, J' η⟫_ℂ = ⟪η, ξ⟫_ℂ :=
    crossedJ_inner U_mod J hJ_inner hU_unitary
  have hJ'_invol : ∀ ξ : HaagerupSpace K, J' (J' ξ) = ξ :=
    crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  have h2H_sa : IsSelfAdjoint ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, star_trivial, hH_sa.star_eq]
  have hA_eq : cfc Real.sqrt ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H') =
      lp.ampliation DyadicG 2 (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)) := by
    have hsub : (2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H' =
        lp.ampliation DyadicG 2 ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) := by
      ext ξ g
      simp only [H', sub_apply, smul_apply, one_apply_eq_self, lp.ampliation_apply_apply]
    rw [hsub]
    exact (ampliation_cfc_real Real.sqrt h2H_sa Real.continuous_sqrt.continuousOn).symm
  have hB_eq : cfc Real.sqrt H' = lp.ampliation DyadicG 2 (cfc Real.sqrt H_mod) :=
    (ampliation_cfc_real Real.sqrt hH_sa Real.continuous_sqrt.continuousOn).symm
  let A := cfc Real.sqrt ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H')
  let B := cfc Real.sqrt H'
  have hA_sa : IsSelfAdjoint A := cfc_predicate _ _
  have hB_sa : IsSelfAdjoint B := cfc_predicate _ _
  have hmon (x : K →L[ℂ] K) (hx : x ∈ N) (h : DyadicG) :
      A ((crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h) (crossedOmega Ω)) =
        B (J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
          (crossedOmega Ω))) := by
    have hU_comm_sqrt (t : ℝ) :
        Commute (U_mod t) (cfc Real.sqrt H_mod) ∧
          Commute (U_mod t) (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)) := by
      have hc1 : Commute (U_mod t) H_mod := hU_H t
      have hc2 : Commute (U_mod t) ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) :=
        ((Commute.one_right (U_mod t)).smul_right (2 : ℝ)).sub_right hc1
      exact ⟨(hc1.symm.cfc_real Real.sqrt).symm, (hc2.symm.cfc_real Real.sqrt).symm⟩
    ext g
    dsimp only [A, B, J']
    rw [hA_eq, hB_eq, lp.ampliation_apply_apply, lp.ampliation_apply_apply, mul_apply_eq_comp,
      crossedRep_apply, crossedOmega, lpShift_single, zero_add, lp.single_apply, Pi.single_apply,
      crossedJ_apply, star_mul, star_lpShift, ← map_star, mul_apply_eq_comp (lpShift (-h)),
      lpShift_apply, crossedRep_apply, lp.single_apply, Pi.single_apply]
    have hcond : (-g - -h = 0) ↔ (g = h) :=
      ⟨fun heq ↦ neg_add_eq_zero.mp (by simpa [sub_neg_eq_add] using heq),
        fun heq ↦ by subst heq; simp⟩
    by_cases hg : g = h
    · subst hg
      have h0 : -g - -g = 0 := sub_self _
      simp only [ite_true, h0, map_zero, neg_zero, hU_zero, one_mul, mul_one, mul_apply_eq_comp,
        hU_Ω]
      have hcA : cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)
          (U_mod (-dyadicToReal g) (x Ω)) =
          U_mod (-dyadicToReal g) (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω)) :=
        (congrArg (fun f : K →L[ℂ] K ↦ f (x Ω)) (hU_comm_sqrt (-dyadicToReal g)).2.eq).symm
      have hcB : cfc Real.sqrt H_mod (U_mod (-dyadicToReal g) (J (star x Ω))) =
          U_mod (-dyadicToReal g) (cfc Real.sqrt H_mod (J (star x Ω))) :=
        (congrArg (fun f : K →L[ℂ] K ↦ f (J (star x Ω))) (hU_comm_sqrt (-dyadicToReal g)).1.eq).symm
      rw [hcA, hcB, hS_N x hx]
    · have hne : -g - -h ≠ 0 := mt hcond.mp hg
      simp only [hg, hne, ite_false, map_zero, antiConj_zero_vec hJ_smul]
  have hinner_s (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star))
      (ξ : HaagerupSpace K) :
      ⟪A ξ, s (crossedOmega Ω)⟫_ℂ = ⟪crossedOmega Ω, s (J' (B ξ))⟫_ℂ := by
    have hsp := mem_starAlgebraAdjoin_crossedGenSet N U_mod hU_unitary hU_star hU_add hU_N hs
    clear hs
    induction hsp using Submodule.span_induction with
    | mem T hT =>
      rcases hT with ⟨x, hx, h, rfl⟩
      calc ⟪A ξ, (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h) (crossedOmega Ω)⟫_ℂ
          = ⟪ξ, A ((crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)
              (crossedOmega Ω))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              hA_sa.star_eq]
        _ = ⟪ξ, B (J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
              (crossedOmega Ω)))⟫_ℂ := by rw [hmon x hx h]
        _ = ⟪B ξ, J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
              (crossedOmega Ω))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              hB_sa.star_eq]
        _ = ⟪(star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)) (crossedOmega Ω),
              J' (B ξ)⟫_ℂ := by
            have hinv := hJ'_inner (J' (B ξ))
              ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
                (crossedOmega Ω))
            rwa [hJ'_invol] at hinv
        _ = ⟪crossedOmega Ω, (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)
              (J' (B ξ))⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    | zero => simp
    | add _ _ _ _ iha ihb => simp [inner_add_right, iha, ihb]
    | smul _ _ _ iha => simp [inner_smul_right, iha]
  apply ext_inner_left ℂ
  intro ξ
  have hinner_y : ⟪A ξ, y (crossedOmega Ω)⟫_ℂ = ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    let C : ℝ := ‖A ξ‖ + ‖crossedOmega Ω‖ + 1
    have hC : 0 < C := by positivity
    let δ : ℝ := ε / C
    let vecs : Fin 2 → HaagerupSpace K := ![crossedOmega Ω, J' (B ξ)]
    obtain ⟨s, hs, happrox⟩ :=
      VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs (div_pos hε hC)
    have hdiff : ⟪A ξ, y (crossedOmega Ω)⟫_ℂ - ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ =
        ⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ -
          ⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, hinner_s s hs ξ]; ring
    rw [hdiff]
    calc ‖⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ -
            ⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ‖
        ≤ ‖⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ‖ +
            ‖⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖A ξ‖ * ‖y (crossedOmega Ω) - s (crossedOmega Ω)‖ +
            ‖crossedOmega Ω‖ * ‖y (J' (B ξ)) - s (J' (B ξ))‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ ‖A ξ‖ * δ + ‖crossedOmega Ω‖ * δ := by
          gcongr
          · exact (happrox 0).le
          · exact (happrox 1).le
      _ ≤ C * δ := by
          have : (‖A ξ‖ + ‖crossedOmega Ω‖) * δ ≤ C * δ := by
            gcongr; dsimp [C]; linarith
          linarith
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  calc ⟪ξ, A (y (crossedOmega Ω))⟫_ℂ
      = ⟪A ξ, y (crossedOmega Ω)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hA_sa.star_eq]
    _ = ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ := hinner_y
    _ = ⟪(star y) (crossedOmega Ω), J' (B ξ)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪B ξ, J' ((star y) (crossedOmega Ω))⟫_ℂ := by
        have hinv := hJ'_inner (J' (B ξ)) ((star y) (crossedOmega Ω))
        rw [hJ'_invol] at hinv; exact hinv.symm
    _ = ⟪ξ, B (J' ((star y) (crossedOmega Ω)))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hB_sa.star_eq]

end CrossedProduct

end VonNeumannAlgebra

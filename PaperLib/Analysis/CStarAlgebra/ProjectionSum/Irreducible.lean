module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Equivalence
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.VonNeumannAlgebra.Density

/-!
# Canonical KRS Models, Irreducibility, and Matrix $C^*$-Isomorphism

This module constructs the canonical finite-dimensional Kruglyak–Rabanovich–Samoilenko (KRS)
projection-sum models on $\mathbb{C}^{d_l}$, establishes the Hilbert-space tensor-product
decomposition theorem for arbitrary projection-sum families at KRS scalars, proves irreducibility
and unitary uniqueness of irreducible representations of $\mathcal{P}_{n, x}$ ($n \ge 3$,
$x \in \Lambda_n$), and deduces the unital $\ast$-isomorphism
$\mathcal{P}_{n, x} \simeq_\ast M_{d_l}(\mathbb{C})$, general nontriviality of
$\mathcal{P}_{n, x}$, and concrete instances for $(n, x) = (3, 3/2)$ and $(n, x) = (4, 4/3)$.

## Main declarations

- `CStarAlgebra.krsCanonicalProjections`,
  `CStarAlgebra.isProjectionSumFamily_krsCanonicalProjections`,
  `CStarAlgebra.krs_decomp_of_isProjectionSumFamily`,
  `CStarAlgebra.exists_krsCanonicalProjections_and_decomp`: canonical finite-dimensional models on
  `EuclideanSpace ℂ (Fin (krsDen n l))` and tensor-product structure theorem on arbitrary Hilbert
  spaces.
- `CStarAlgebra.isIrreducible_of_isProjectionSumFamily_canonical`,
  `CStarAlgebra.isIrreducible_krsCanonicalProjections`, `CStarAlgebra.krsCanonicalRep`,
  `CStarAlgebra.isIrreducible_krsCanonicalRep`,
  `CStarAlgebra.exists_unitary_intertwiner_of_isIrreducible_projectionSum`: irreducibility of
  canonical KRS models and unitary classification of all irreducible Hilbert-space
  $\ast$-representations of $\mathcal{P}_{n, x}$.
- `CStarAlgebra.krsCStarEquiv`, `CStarAlgebra.projectionSumAlgebra_starAlgEquiv_cstarMatrix`,
  `CStarAlgebra.nontrivial_projectionSumAlgebra`: unital $\ast$-algebra isomorphism
  $\mathcal{P}_{n, x} \simeq_\ast M_d(\mathbb{C})$ and nontriviality for $n \ge 3$ and
  $x \in \Lambda_n$.
- `CStarAlgebra.three_halves_mem_krsSpectrumSet`, `CStarAlgebra.four_thirds_mem_krsSpectrumSet`,
  `CStarAlgebra.krsCStarEquivThreeHalves`, `CStarAlgebra.krsCStarEquivFourThirds`,
  `CStarAlgebra.nontrivial_projectionSumAlgebra_three_halves`,
  `CStarAlgebra.nontrivial_projectionSumAlgebra_four_thirds`: concrete matrix isomorphisms
  $\mathcal{P}_{3, 3/2} \simeq_\ast M_2(\mathbb{C})$ and
  $\mathcal{P}_{4, 4/3} \simeq_\ast M_3(\mathbb{C})$ and their nontriviality corollaries.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

namespace CStarAlgebra

universe u

/-! ### Canonical KRS Models and Tensor-Product Structure Theorem -/

private lemma completeSpace_tensorProduct_of_finiteDimensional_left
    {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [FiniteDimensional ℂ H₀]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    CompleteSpace (H₀ ⊗[ℂ] K) := by
  let e := stdOrthonormalBasis ℂ H₀
  let E := PiLp 2 (fun _ : Fin (Module.finrank ℂ H₀) ↦ K)
  let toT : E →ₗ[ℂ] H₀ ⊗[ℂ] K :=
    { toFun := fun f ↦ ∑ i : Fin (Module.finrank ℂ H₀), e i ⊗ₜ[ℂ] f.ofLp i
      map_add' f g := by
        change (∑ i, e i ⊗ₜ[ℂ] (f.ofLp i + g.ofLp i)) = _
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        change (∑ i, e i ⊗ₜ[ℂ] (c • f.ofLp i)) = c • ∑ i, e i ⊗ₜ[ℂ] f.ofLp i
        simp only [TensorProduct.tmul_smul, Finset.smul_sum] }
  let ofTBilin : H₀ →ₗ[ℂ] K →ₗ[ℂ] E :=
    { toFun := fun x ↦
        { toFun := fun k ↦ WithLp.toLp 2 fun i ↦ ⟪e i, x⟫_ℂ • k
          map_add' k₁ k₂ := by ext i; exact smul_add _ _ _
          map_smul' c k := by ext i; exact smul_comm _ _ _ }
      map_add' x₁ x₂ := by
        ext k i; exact (congrArg (· • k) (inner_add_right _ _ _)).trans (add_smul _ _ _)
      map_smul' c x := by
        ext k i; exact (congrArg (· • k) (inner_smul_right _ _ _)).trans (mul_smul _ _ _) }
  let ofT : H₀ ⊗[ℂ] K →ₗ[ℂ] E := TensorProduct.lift ofTBilin
  have hofLp_sum : ∀ (s : Finset (Fin (Module.finrank ℂ H₀)))
      (g : Fin (Module.finrank ℂ H₀) → E) (j : Fin (Module.finrank ℂ H₀)),
      (∑ x ∈ s, g x).ofLp j = ∑ x ∈ s, (g x).ofLp j := by
    intro s g j
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hleft : Function.LeftInverse ofT toT := by
    intro f; ext j
    simp only [toT, ofT, ofTBilin, map_sum, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hofLp_sum]
    refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · change ⟪e j, e i⟫_ℂ • f.ofLp i = 0
      rw [orthonormal_iff_ite.mp e.orthonormal j i, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi,
        zero_smul]
    · change ⟪e j, e j⟫_ℂ • f.ofLp j = f.ofLp j
      rw [orthonormal_iff_ite.mp e.orthonormal j j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        one_smul]
  have hright : Function.RightInverse ofT toT := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x k =>
      simp only [toT, ofT, ofTBilin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      change (∑ i, e i ⊗ₜ[ℂ] (⟪e i, x⟫_ℂ • k)) = x ⊗ₜ[ℂ] k
      simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, e.sum_repr' x]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hnorm : ∀ f : E, ‖toT f‖ = ‖f‖ := by
    intro f
    suffices hinner : ⟪toT f, toT f⟫_ℂ = ⟪f, f⟫_ℂ by
      have hre := congrArg RCLike.re hinner
      simp only [inner_self_eq_norm_sq] at hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
    rw [PiLp.inner_apply]
    simp only [toT, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, sum_inner, TensorProduct.inner_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
    · rw [orthonormal_iff_ite.mp e.orthonormal j i, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        zero_mul]
    · rw [orthonormal_iff_ite.mp e.orthonormal i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        one_mul]
  let eqv : E ≃ₗᵢ[ℂ] H₀ ⊗[ℂ] K :=
    { toFun := toT
      invFun := ofT
      left_inv := hleft
      right_inv := hright
      map_add' := fun f g ↦ toT.map_add f g
      map_smul' := fun c f ↦ toT.map_smul c f
      norm_map' := hnorm }
  exact (eqv.isometry.isUniformInducing.completeSpace_congr eqv.surjective).mp inferInstance

/-- Canonical finite-dimensional projection-sum family on `EuclideanSpace ℂ (Fin (krsDen n l))`
at scalar `krsScalar n l`. -/
def krsCanonicalProjections (n : ℕ) :
    ∀ l : ℕ, Fin n → EuclideanSpace ℂ (Fin (krsDen n l)) →L[ℂ]
      EuclideanSpace ℂ (Fin (krsDen n l))
  | 0 => fun _ ↦ 0
  | l + 1 =>
    let P_l := krsCanonicalProjections n l
    let H' := KrsReflectUpSpace (EuclideanSpace ℂ (Fin (krsDen n l))) n P_l
    let P'_l := krsReflectUpOp (EuclideanSpace ℂ (Fin (krsDen n l))) n (krsScalar n l) P_l
    if hdim : Module.finrank ℂ H' = krsDen n (l + 1) then
      let V : H' ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n (l + 1))) :=
        (stdOrthonormalBasis ℂ H').equiv (EuclideanSpace.basisFun (Fin (krsDen n (l + 1))) ℂ)
          (finCongr hdim)
      conjProjFamily V P'_l
    else
      fun _ ↦ 0

/-- The canonical projection family `krsCanonicalProjections n l` satisfies
`IsProjectionSumFamily` at scalar `krsScalar n l`. -/
theorem isProjectionSumFamily_krsCanonicalProjections {n l : ℕ}
    (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) :
    IsProjectionSumFamily (EuclideanSpace ℂ (Fin (krsDen n l))) n (krsScalar n l)
      (krsCanonicalProjections n l) := by
  induction l with
  | zero =>
    rw [krsScalar_zero]
    exact isProjectionSumFamily_zero (EuclideanSpace ℂ (Fin (krsDen n 0))) n
  | succ l ih =>
    obtain ⟨hn_prev, _, hlt, hsucc, hdim_real⟩ := krs_valid_step hn
    have hP_l := ih hn_prev
    let H₀ := EuclideanSpace ℂ (Fin (krsDen n l))
    let H' := KrsReflectUpSpace H₀ n (krsCanonicalProjections n l)
    have hfin_H₀ : Module.finrank ℂ H₀ = krsDen n l := finrank_euclideanSpace_fin
    have hdim_eq : Module.finrank ℂ H' = krsDen n (l + 1) := by
      have hfr := finrank_krsReflectUpSpace hlt hP_l
      rw [hfin_H₀, hdim_real] at hfr
      exact Nat.cast_injective hfr
    have hup := isProjectionSumFamily_krsReflectUp hlt hP_l
    rw [hsucc] at hup
    change IsProjectionSumFamily (EuclideanSpace ℂ (Fin (krsDen n (l + 1)))) n
      (krsScalar n (l + 1)) (krsCanonicalProjections n (l + 1))
    dsimp only [krsCanonicalProjections]
    rw [dite_eq_left_of_eq_true (eq_true hdim_eq)]
    exact isProjectionSumFamily_conjProjFamily _ hup

private lemma eq_zero_of_sum_isStarProjection_eq_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {R : Fin n → H →L[ℂ] H}
    (hR : IsProjectionSumFamily H n 0 R) (v : Fin n) : R v = 0 := by
  ext ξ
  rw [zero_apply, ← norm_eq_zero]
  have hnonneg : ∀ w : Fin n, 0 ≤ ‖R w ξ‖ ^ 2 := fun w ↦ sq_nonneg _
  have hsum_sq : ∑ w : Fin n, ‖R w ξ‖ ^ 2 = 0 := by
    have hterm : ∀ w : Fin n, ‖R w ξ‖ ^ 2 = RCLike.re ⟪ξ, R w ξ⟫_ℂ := fun w ↦ by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      congr 1
      rw [(isStarProjection_clm_iff.mp (hR.1 w)).1 ξ (R w ξ),
        (isStarProjection_clm_iff.mp (hR.1 w)).2 ξ]
    simp_rw [hterm, ← map_sum, ← inner_sum, ← sum_apply, hR.2, Complex.ofReal_zero, zero_smul,
      zero_apply, inner_zero_right, map_zero]
  have hv_sq := Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hnonneg w) |>.mp hsum_sq v
    (Finset.mem_univ v)
  exact sq_eq_zero_iff.mp hv_sq

private def euclideanFinOneEquiv : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ where
  toFun x := x 0
  invFun c := WithLp.toLp 2 (fun _ ↦ c)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    suffices hinner : ⟪x 0, x 0⟫_ℂ = ⟪x, x⟫_ℂ by
      have hre := congrArg RCLike.re hinner
      simp only [inner_self_eq_norm_sq] at hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
    rw [PiLp.inner_apply]
    simp

/-- Tensor-product structure theorem for arbitrary Hilbert-space projection-sum families at
scalar `krsScalar n l`. -/
theorem krs_decomp_of_isProjectionSumFamily {n l : ℕ}
    (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : Fin n → H →L[ℂ] H)
    (hR : IsProjectionSumFamily H n (krsScalar n l) R) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n l)) ⊗[ℂ] K),
      ∀ (v : Fin n) (ξ : H),
        U (R v ξ) = TensorProduct.mapL (krsCanonicalProjections n l v) 1 (U ξ) := by
  induction l generalizing H with
  | zero =>
    rw [krsScalar_zero] at hR
    let e0 : EuclideanSpace ℂ (Fin (krsDen n 0)) ≃ₗᵢ[ℂ] ℂ :=
      ((EuclideanSpace.basisFun (Fin (krsDen n 0)) ℂ).equiv
        (EuclideanSpace.basisFun (Fin 1) ℂ) (finCongr (krsDen_zero n))).trans euclideanFinOneEquiv
    let U₀ : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n 0)) ⊗[ℂ] H :=
      (TensorProduct.lidIsometry ℂ H).symm.trans (e0.symm.rTensor H)
    refine ⟨H, inferInstance, inferInstance, inferInstance, U₀, fun v ξ ↦ ?_⟩
    rw [eq_zero_of_sum_isStarProjection_eq_zero hR v, zero_apply, map_zero]
    simp [krsCanonicalProjections]
  | succ l ih =>
    obtain ⟨hn_prev, _, hlt, hsucc, hdim_real⟩ := krs_valid_step hn
    have hα_gt1 : 1 < krsScalar n (l + 1) := by
      rw [← hsucc]
      have hpos : 0 < 1 / ((n : ℝ) - 1 - krsScalar n l) := one_div_pos.mpr (sub_pos.mpr hlt)
      linarith
    have hy_back : (n : ℝ) - krsScalar n (l + 1) / (krsScalar n (l + 1) - 1) = krsScalar n l := by
      rw [← hsucc]
      have hne : (n : ℝ) - 1 - krsScalar n l ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne]; ring
    let H_down := KrsReflectDownSpace H n R
    let R_down := krsReflectDownOp H n (krsScalar n (l + 1)) R
    have hR_down : IsProjectionSumFamily H_down n (krsScalar n l) R_down := by
      simpa [hy_back] using isProjectionSumFamily_krsReflectDown hα_gt1 hR
    obtain ⟨K, _, _, _, U_l, hU_l⟩ := ih hn_prev R_down hR_down
    obtain ⟨U₁, hU₁⟩ := krsReflectUp_krsReflectDown_equiv hα_gt1 hR
    have hU₁' : ∀ (v : Fin n) (ξ : H),
        U₁ (R v ξ) = krsReflectUpOp H_down n (krsScalar n l) R_down v (U₁ ξ) := by
      simpa [hy_back] using hU₁
    let H₀ := EuclideanSpace ℂ (Fin (krsDen n l))
    let P_l := krsCanonicalProjections n l
    have hP_l := isProjectionSumFamily_krsCanonicalProjections hn_prev
    have hcomp_tens : CompleteSpace (H₀ ⊗[ℂ] K) :=
      completeSpace_tensorProduct_of_finiteDimensional_left
    have hR_tens := isProjectionSumFamily_tensor_one (K := K) hP_l
    let U₂ := krsReflectUpCongr U_l hU_l
    have hU₂ : ∀ (v : Fin n) (η : KrsReflectUpSpace H_down n R_down),
        U₂ (krsReflectUpOp H_down n (krsScalar n l) R_down v η) =
          krsReflectUpOp (H₀ ⊗[ℂ] K) n (krsScalar n l)
            (fun w ↦ TensorProduct.mapL (P_l w) 1) v (U₂ η) :=
      krsReflectUpCongr_intertwines U_l hU_l hlt hR_down hR_tens
    obtain ⟨U₃, hU₃⟩ := krsReflectUp_tensor_equiv (K := K) hlt hP_l
    let H' := KrsReflectUpSpace H₀ n P_l
    have hdim_eq : Module.finrank ℂ H' = krsDen n (l + 1) := by
      have hfr := finrank_krsReflectUpSpace hlt hP_l
      have hfin_H₀ : Module.finrank ℂ H₀ = krsDen n l := finrank_euclideanSpace_fin
      rw [hfin_H₀, hdim_real] at hfr
      exact Nat.cast_injective hfr
    let V : H' ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n (l + 1))) :=
      (stdOrthonormalBasis ℂ H').equiv (EuclideanSpace.basisFun (Fin (krsDen n (l + 1))) ℂ)
        (finCongr hdim_eq)
    let U₄ : H' ⊗[ℂ] K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n (l + 1))) ⊗[ℂ] K := V.rTensor K
    refine ⟨K, inferInstance, inferInstance, inferInstance, ((U₁.trans U₂).trans U₃).trans U₄,
      fun v ξ ↦ ?_⟩
    simp only [LinearIsometryEquiv.trans_apply]
    rw [hU₁' v ξ, hU₂ v (U₁ ξ), hU₃ v (U₂ (U₁ ξ))]
    have hP_succ : krsCanonicalProjections n (l + 1) v =
        conjProjFamily V (krsReflectUpOp H₀ n (krsScalar n l) P_l) v := by
      dsimp only [krsCanonicalProjections]
      rw [dite_eq_left_of_eq_true (eq_true hdim_eq)]
    rw [hP_succ]
    set z := U₃ (U₂ (U₁ ξ))
    induction z using TensorProduct.inductionOn with
    | tmul η k =>
      change V ((krsReflectUpOp H₀ n (krsScalar n l) P_l v) η) ⊗ₜ[ℂ] k =
        (TensorProduct.mapL (conjProjFamily V (krsReflectUpOp H₀ n (krsScalar n l) P_l) v) 1)
          (V η ⊗ₜ[ℂ] k)
      rw [TensorProduct.mapL_tmul, conjProjFamily_apply, one_apply_eq_self,
        V.symm_apply_apply]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- **KRS canonical finite-dimensional models and tensor-product structure theorem.**
For any `l : ℕ` (`4 ≤ n`, or `l ≤ 1` when `n = 3`), let `d = krsDen n l`. There exist
projections `P` on `EuclideanSpace ℂ (Fin d)` summing to `krsScalar n l • 1`, and any
projection-sum family `R` on any complex Hilbert space `H` at scalar `krsScalar n l` is unitarily
equivalent to `P v ⊗ 1_K` on `EuclideanSpace ℂ (Fin d) ⊗[ℂ] K`. -/
theorem exists_krsCanonicalProjections_and_decomp
    {n l : ℕ} (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) :
    ∃ P : Fin n → EuclideanSpace ℂ (Fin (krsDen n l)) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n l)),
      IsProjectionSumFamily (EuclideanSpace ℂ (Fin (krsDen n l))) n (krsScalar n l) P ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : Fin n → H →L[ℂ] H),
        IsProjectionSumFamily H n (krsScalar n l) R →
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n l)) ⊗[ℂ] K),
          ∀ v ξ, U (R v ξ) = TensorProduct.mapL (P v) 1 (U ξ) :=
  ⟨krsCanonicalProjections n l, isProjectionSumFamily_krsCanonicalProjections hn,
    fun R hR ↦ krs_decomp_of_isProjectionSumFamily hn R hR⟩

/-! ### Irreducibility and Unitary Classification -/

private def restrictProjectionSumFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {P : Fin n → H →L[ℂ] H}
    (M : Submodule ℂ H) (hM : ∀ v ξ, ξ ∈ M → P v ξ ∈ M) :
    Fin n → M →L[ℂ] M := fun v ↦
  { toLinearMap := (P v).toLinearMap.restrict (hM v)
    cont := continuous_induced_rng.mpr ((P v).continuous.comp continuous_subtypeVal) }

private lemma isProjectionSumFamily_restrict {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {x : ℝ}
    {P : Fin n → H →L[ℂ] H} (hP : IsProjectionSumFamily H n x P)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : ∀ v ξ, ξ ∈ M → P v ξ ∈ M) :
    IsProjectionSumFamily M n x (restrictProjectionSumFamily M hM) := by
  refine ⟨fun v ↦ isStarProjection_clm_iff.mpr ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ ?_, fun ⟨a, _⟩ ↦ ?_⟩, ?_⟩
  · exact (isStarProjection_clm_iff.mp (hP.1 v)).1 a b
  · exact Subtype.ext ((isStarProjection_clm_iff.mp (hP.1 v)).2 a)
  · ext ⟨ξ, hξ⟩
    have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → M),
        ((∑ v ∈ s, g v : M) : H) = ∑ v ∈ s, (g v : H) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rfl
      | insert v s hv ih => rw [Finset.sum_insert hv, Finset.sum_insert hv, M.coe_add, ih]
    rw [sum_apply, hsum]
    change (∑ v : Fin n, P v ξ) = (x : ℂ) • ξ
    rw [← sum_apply, hP.2, smul_apply, one_apply_eq_self]

/-- **Irreducibility of canonical KRS representations.** Every projection-sum family `P` on
`EuclideanSpace ℂ (Fin (krsDen n l))` at scalar `krsScalar n l` (`4 ≤ n`, or `l ≤ 1` for
`n = 3`) generates an irreducible unital $\ast$-representation of
`ProjectionSumAlgebra n (krsScalar n l)`. -/
theorem isIrreducible_of_isProjectionSumFamily_canonical
    {n l : ℕ} (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n)
    {P : Fin n → EuclideanSpace ℂ (Fin (krsDen n l)) →L[ℂ]
      EuclideanSpace ℂ (Fin (krsDen n l))}
    (hP : IsProjectionSumFamily (EuclideanSpace ℂ (Fin (krsDen n l))) n (krsScalar n l) P) :
    (ProjectionSumAlgebra.lift P hP.1 hP.2).IsIrreducible := by
  let d := krsDen n l
  let H₀ := EuclideanSpace ℂ (Fin d)
  have hd_pos : 0 < d := krsDen_pos_of_valid hn
  let P' : Fin n → H₀ →L[ℂ] H₀ := P
  have hP' : IsProjectionSumFamily H₀ n (krsScalar n l) P' := hP
  let π := ProjectionSumAlgebra.lift P hP.1 hP.2
  change π.IsIrreducible
  rw [StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff]
  refine ⟨fun h0 ↦ ?_, fun K _ hK ↦ ?_⟩
  · let e₀ : H₀ := PiLp.single 2 ⟨0, hd_pos⟩ (1 : ℂ)
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0' := congrArg (fun f : H₀ ↦ f ⟨0, hd_pos⟩) h
      simp [e₀] at h0'
    have h1 : (π.toNonUnitalStarAlgHom 1) e₀ = e₀ := by
      change π 1 e₀ = e₀
      rw [map_one, one_apply_eq_self]
    have h0_apply : (π.toNonUnitalStarAlgHom 1) e₀ = 0 := by
      have h01 := DFunLike.congr_fun h0 1
      exact DFunLike.congr_fun h01 e₀
    exact he₀_ne (h1.symm.trans h0_apply)
  · have hK_inv : ∀ v (ξ : H₀), ξ ∈ K → P' v ξ ∈ K := fun v ξ hξ ↦ by
      have h := hK (ProjectionSumAlgebra.gen n (krsScalar n l) v) ξ hξ
      simpa [π, P'] using h
    have hK_orth_inv : ∀ v (η : H₀), η ∈ Kᗮ → P' v η ∈ Kᗮ := by
      intro v η hη
      rw [Submodule.mem_orthogonal] at hη ⊢
      intro ξ hξ
      rw [← (isStarProjection_clm_iff.mp (hP'.1 v)).1 ξ η]
      exact hη (P' v ξ) (hK_inv v ξ hξ)
    have hcomp_K : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
    have hfin_H₀ : Module.finrank ℂ H₀ = d := finrank_euclideanSpace_fin
    have hsum_dim := Submodule.finrank_add_finrank_orthogonal K
    have hK_bot_of_zero : Module.finrank ℂ K = 0 → K = ⊥ := Submodule.finrank_eq_zero.mp
    have hK_orth_bot_of_zero : Module.finrank ℂ Kᗮ = 0 → Kᗮ = ⊥ := Submodule.finrank_eq_zero.mp
    have hK_fd : FiniteDimensional ℂ K := inferInstance
    have hK_orth_fd : FiniteDimensional ℂ Kᗮ := inferInstance
    let e₀ : H₀ := PiLp.single 2 ⟨0, hd_pos⟩ (1 : ℂ)
    have he₀_norm : ‖e₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
      have h0' := congrArg (fun f : H₀ ↦ f ⟨0, hd_pos⟩) h
      simp [e₀] at h0'
    have hdim_mul : ∀ (S : Submodule ℂ H₀) [FiniteDimensional ℂ S] [CompleteSpace S],
        (∀ v ξ, ξ ∈ S → P' v ξ ∈ S) → ∃ m : ℕ, Module.finrank ℂ S = d * m := by
      intro S _ _ hS_inv
      obtain ⟨M, _, _, _, U, _⟩ := krs_decomp_of_isProjectionSumFamily hn
        (restrictProjectionSumFamily S hS_inv) (isProjectionSumFamily_restrict hP' S hS_inv)
      have hfd_tens : FiniteDimensional ℂ (H₀ ⊗[ℂ] M) := U.toLinearEquiv.finiteDimensional
      let emb : M →ₗ[ℂ] H₀ ⊗[ℂ] M :=
        { toFun := fun m ↦ e₀ ⊗ₜ[ℂ] m
          map_add' m₁ m₂ := TensorProduct.tmul_add e₀ m₁ m₂
          map_smul' c m := TensorProduct.tmul_smul c e₀ m }
      have hfd_M : FiniteDimensional ℂ M :=
        FiniteDimensional.of_injective emb ((injective_iff_map_eq_zero emb).2 fun m hm ↦ by
          have hm0 : e₀ ⊗ₜ[ℂ] m = 0 := hm
          have hn0 : ‖e₀ ⊗ₜ[ℂ] m‖ = 0 := by rw [hm0, norm_zero]
          rwa [TensorProduct.norm_tmul, mul_eq_zero, or_iff_right he₀_norm, norm_eq_zero] at hn0)
      exact ⟨Module.finrank ℂ M, by
        rw [U.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct, hfin_H₀]⟩
    obtain ⟨m₁, hfin_K⟩ := hdim_mul K hK_inv
    obtain ⟨m₂, hfin_K_orth⟩ := hdim_mul Kᗮ hK_orth_inv
    rw [hfin_H₀, hfin_K, hfin_K_orth, ← mul_add] at hsum_dim
    have hm_sum : m₁ + m₂ = 1 :=
      Nat.eq_of_mul_eq_mul_left hd_pos (by simpa [mul_one] using hsum_dim)
    rcases (by omega : m₁ = 0 ∨ m₂ = 0) with rfl | rfl
    · left; rw [mul_zero] at hfin_K; exact hK_bot_of_zero hfin_K
    · right
      rw [mul_zero] at hfin_K_orth
      rw [← K.orthogonal_orthogonal, hK_orth_bot_of_zero hfin_K_orth,
        Submodule.orthogonal_eq_top_iff]

/-- The canonical projection family `krsCanonicalProjections n l` generates an irreducible
representation of `ProjectionSumAlgebra n (krsScalar n l)`. -/
theorem isIrreducible_krsCanonicalProjections
    {n l : ℕ} (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) :
    (ProjectionSumAlgebra.lift (krsCanonicalProjections n l)
      (isProjectionSumFamily_krsCanonicalProjections hn).1
      (isProjectionSumFamily_krsCanonicalProjections hn).2).IsIrreducible :=
  isIrreducible_of_isProjectionSumFamily_canonical hn
    (isProjectionSumFamily_krsCanonicalProjections hn)

/-- Canonical irreducible unital $\ast$-representation of `ProjectionSumAlgebra n x` on
`EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx)))`. -/
def krsCanonicalRep {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    ProjectionSumAlgebra n x →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx)))) :=
  let l := krsIndex hn hx
  have hfam := isProjectionSumFamily_krsCanonicalProjections (krsIndex_valid hn hx)
  ProjectionSumAlgebra.lift (krsCanonicalProjections n l) hfam.1
    (by
      have hsum := hfam.2
      rwa [← (krsIndex_spec hn hx).2.1] at hsum)

@[simp]
theorem krsCanonicalProjections_zero (n : ℕ) (v : Fin n) :
    krsCanonicalProjections n 0 v = 0 := by
  rfl

@[simp]
theorem krsCanonicalRep_gen {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (v : Fin n) :
    krsCanonicalRep hn hx (ProjectionSumAlgebra.gen n x v) =
      krsCanonicalProjections n (krsIndex hn hx) v :=
  ProjectionSumAlgebra.lift_gen _ _ _ v

private lemma isIrreducible_lift_of_eq_krsScalar {n l : ℕ} {x : ℝ}
    (hn : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) (hx_eq : x = krsScalar n l)
    {P : Fin n → EuclideanSpace ℂ (Fin (krsDen n l)) →L[ℂ]
      EuclideanSpace ℂ (Fin (krsDen n l))}
    (h1 : ∀ v, IsStarProjection (P v)) (h2 : ∑ v, P v = (x : ℂ) • 1) :
    (ProjectionSumAlgebra.lift P h1 h2).IsIrreducible := by
  subst hx_eq
  exact isIrreducible_of_isProjectionSumFamily_canonical hn ⟨h1, h2⟩

/-- `krsCanonicalRep hn hx` is an irreducible representation of `ProjectionSumAlgebra n x`. -/
theorem isIrreducible_krsCanonicalRep {n : ℕ} {x : ℝ}
    (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    (krsCanonicalRep hn hx).IsIrreducible :=
  isIrreducible_lift_of_eq_krsScalar (krsIndex_valid hn hx) (krsIndex_spec hn hx).2.1 _ _

/-- **Unitary classification of irreducible representations of $\mathcal{P}_{n, x}$.**
Every irreducible unital $\ast$-representation `π` of `ProjectionSumAlgebra n x` ($n \ge 3$,
$x \in \Lambda_n$) on any complex Hilbert space `H` is unitarily equivalent to
`krsCanonicalRep hn hx`. -/
theorem exists_unitary_intertwiner_of_isIrreducible_projectionSum
    {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ProjectionSumAlgebra n x →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible) :
    ∃ U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))),
      ∀ (a : ProjectionSumAlgebra n x) (ξ : H),
        U (π a ξ) = krsCanonicalRep hn hx a (U ξ) := by
  let l := krsIndex hn hx
  let d := krsDen n l
  let H₀ := EuclideanSpace ℂ (Fin d)
  have hspec := krsIndex_spec hn hx
  have hvalid := krsIndex_valid hn hx
  have hd_pos : 0 < d := krsDen_pos_of_valid hvalid
  let R : Fin n → H →L[ℂ] H := fun v ↦ π (ProjectionSumAlgebra.gen n x v)
  have hR : IsProjectionSumFamily H n (krsScalar n l) R := by
    refine ⟨fun v ↦ (ProjectionSumAlgebra.isStarProjection_gen n x v).map π, ?_⟩
    rw [← map_sum, ProjectionSumAlgebra.sum_gen_eq, map_smul, map_one, ← hspec.2.1]
  obtain ⟨K, _, _, _, W, hW⟩ := krs_decomp_of_isProjectionSumFamily hvalid R hR
  have hW_all : ∀ (a : ProjectionSumAlgebra n x) (ξ : H),
      W (π a ξ) = TensorProduct.mapL (krsCanonicalRep hn hx a) 1 (W ξ) := by
    have hcomp_tens : CompleteSpace (H₀ ⊗[ℂ] K) :=
      completeSpace_tensorProduct_of_finiteDimensional_left
    let φ₁ : ProjectionSumAlgebra n x →⋆ₐ[ℂ] (H₀ ⊗[ℂ] K →L[ℂ] H₀ ⊗[ℂ] K) :=
      { toFun := fun a ↦
          W.toLinearIsometry.toContinuousLinearMap ∘L π a ∘L
            W.symm.toLinearIsometry.toContinuousLinearMap
        map_one' := by
          ext z; simp [ContinuousLinearMap.comp_apply]
        map_mul' a b := by
          ext z; simp [ContinuousLinearMap.comp_apply]
        map_zero' := by ext z; simp
        map_add' a b := by ext z; simp
        commutes' c := by
          ext z
          simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
            ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, smul_apply, one_apply_eq_self, map_smul,
            W.apply_symm_apply]
        map_star' a := by
          rw [ContinuousLinearMap.star_eq_adjoint]
          apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℂ; intro z
          rw [ContinuousLinearMap.adjoint_inner_right]
          dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry]
          nth_rw 1 [← W.apply_symm_apply z]
          nth_rw 2 [← W.apply_symm_apply y]
          rw [W.inner_map_map, W.inner_map_map, map_star,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] }
    let φ₂ : ProjectionSumAlgebra n x →⋆ₐ[ℂ] (H₀ ⊗[ℂ] K →L[ℂ] H₀ ⊗[ℂ] K) :=
      { toFun := fun a ↦ TensorProduct.mapL (krsCanonicalRep hn hx a) 1
        map_one' := by
          rw [map_one]
          exact TensorProduct.mapL_id_id
        map_mul' a b := by
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ← TensorProduct.mapL_comp]
          rfl
        map_zero' := by rw [map_zero, TensorProduct.mapL_zero_left]
        map_add' a b := by rw [map_add, TensorProduct.mapL_add_left]
        commutes' c := by
          simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
            TensorProduct.mapL_smul_left]
          rw [show TensorProduct.mapL (1 : H₀ →L[ℂ] H₀) (1 : K →L[ℂ] K) = 1 from
            TensorProduct.mapL_id_id]
        map_star' a := by
          rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
            ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
            map_star, star_one] }
    have heq_hom : φ₁ = φ₂ := by
      ext v z
      change W (R v (W.symm z)) =
        TensorProduct.mapL (krsCanonicalRep hn hx (ProjectionSumAlgebra.gen n x v)) 1 z
      rw [krsCanonicalRep_gen, hW v (W.symm z), W.apply_symm_apply]
    intro a ξ
    have hz := DFunLike.congr_fun (DFunLike.congr_fun heq_hom a) (W ξ)
    simpa [φ₁, φ₂] using hz
  have hπ_ne : π.toNonUnitalStarAlgHom ≠ 0 :=
    (NonUnitalStarAlgHom.isIrreducible_iff.mp (StarAlgHom.isIrreducible_iff.mp hπ)).1
  have hK_nontriv : Nontrivial K := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; apply hπ_ne; ext a ξ
    have hW_sub : Subsingleton (H₀ ⊗[ℂ] K) := ⟨fun z₁ z₂ ↦ by
      have hz0 : ∀ z : H₀ ⊗[ℂ] K, z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ k => rw [Subsingleton.elim k 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hz0 z₁, hz0 z₂]⟩
    have hξ0 : ξ = 0 := W.injective (by simpa using (Subsingleton.elim (W ξ) 0))
    simp [hξ0]
  obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
  let u₀ : K := ‖k₀‖⁻¹ • k₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm hk₀
  let Φ : H₀ →ₗᵢ[ℂ] H₀ ⊗[ℂ] K :=
    { toFun := fun z ↦ z ⊗ₜ[ℂ] u₀
      map_add' z₁ z₂ := TensorProduct.add_tmul z₁ z₂ u₀
      map_smul' c z := (TensorProduct.smul_tmul' c z u₀).symm
      norm_map' z := by change ‖z ⊗ₜ[ℂ] u₀‖ = ‖z‖; rw [TensorProduct.norm_tmul, hu₀_norm, mul_one] }
  let M_sub : Submodule ℂ H :=
    { carrier := {ξ : H | ∃ z : H₀, W ξ = z ⊗ₜ[ℂ] u₀}
      add_mem' := fun {_ _} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦
        ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, TensorProduct.add_tmul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {_} ⟨z, hz⟩ ↦ ⟨c • z, by rw [map_smul, hz, TensorProduct.smul_tmul']⟩ }
  have hM_eq_range : M_sub = Submodule.map (W.symm.toLinearMap.comp Φ.toLinearMap) ⊤ := by
    ext ξ; simp only [M_sub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.comp_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by change W.symm (z ⊗ₜ[ℂ] u₀) = ξ; rw [← hz, W.symm_apply_apply]⟩,
      fun ⟨z, h⟩ ↦ ⟨z, by rw [← h]; exact W.apply_symm_apply (z ⊗ₜ[ℂ] u₀)⟩⟩
  have hM_closed : IsClosed (M_sub : Set H) :=
    hM_eq_range ▸ Submodule.isClosed_of_finiteDimensional _
  have hM_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace M_sub := fun a ξ ⟨z, hz⟩ ↦
    ⟨krsCanonicalRep hn hx a z, by
      rw [show π.toNonUnitalStarAlgHom a ξ = π a ξ from rfl, hW_all a ξ, hz]; rfl⟩
  have hM_ne_bot : M_sub ≠ ⊥ := fun hbot ↦ by
    let e₀ : H₀ := PiLp.single 2 ⟨0, hd_pos⟩ (1 : ℂ)
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0' := congrArg (fun f : H₀ ↦ f ⟨0, hd_pos⟩) h; simp [e₀] at h0'
    have hmem : W.symm (e₀ ⊗ₜ[ℂ] u₀) ∈ M_sub := ⟨e₀, W.apply_symm_apply _⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have heq0 : e₀ ⊗ₜ[ℂ] u₀ = 0 := by simpa using congrArg W hmem
    have hn0 : ‖e₀ ⊗ₜ[ℂ] u₀‖ = 0 := by rw [heq0, norm_zero]
    rw [TensorProduct.norm_tmul, hu₀_norm, mul_one, norm_eq_zero] at hn0; exact he₀_ne hn0
  have hM_top : M_sub = ⊤ :=
    ((NonUnitalStarAlgHom.isIrreducible_iff.mp (StarAlgHom.isIrreducible_iff.mp hπ)).2
      M_sub hM_closed hM_inv).resolve_left hM_ne_bot
  have hΦ_surj : Function.Surjective Φ := fun w ↦ by
    obtain ⟨z, hz⟩ : W.symm w ∈ M_sub := hM_top ▸ Submodule.mem_top
    rw [W.apply_symm_apply] at hz; exact ⟨z, hz.symm⟩
  let Φequiv : H₀ ≃ₗᵢ[ℂ] H₀ ⊗[ℂ] K := LinearIsometryEquiv.ofSurjective Φ hΦ_surj
  refine ⟨W.trans Φequiv.symm, fun a ξ ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  apply Φequiv.injective
  rw [Φequiv.apply_symm_apply, hW_all a ξ, ← Φequiv.apply_symm_apply (W ξ)]
  set z := Φequiv.symm (W ξ)
  change TensorProduct.mapL (krsCanonicalRep hn hx a) 1 (Φ z) =
    Φequiv (((krsCanonicalRep hn hx) a) (Φequiv.symm (Φ z)))
  rw [show Φequiv.symm (Φ z) = Φequiv.symm (Φequiv z) from rfl, Φequiv.symm_apply_apply]
  change (krsCanonicalRep hn hx a z) ⊗ₜ[ℂ] u₀ = Φ (((krsCanonicalRep hn hx) a) z)
  rfl

/-! ### Matrix $C^*$-Isomorphism and Nontriviality -/

private def euclideanSpaceCLMStarAlgEquivCStarMatrix (d : ℕ) :
    (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin d) (Fin d) ℂ :=
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  let φ := LinearMap.toMatrix e.toBasis e.toBasis
  let toMat : (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) ≃⋆ₐ[ℂ]
      Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun T ↦ φ (T : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
      invFun := fun M ↦ (φ.symm M).toContinuousLinearMap
      left_inv := fun T ↦ by ext x; simp [φ]
      right_inv := fun M ↦ by ext i j; simp [φ]
      map_mul' := fun T₁ T₂ ↦ LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis
        (T₁ : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
        (T₂ : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
      map_add' := fun T₁ T₂ ↦ φ.map_add
        (T₁ : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
        (T₂ : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
      map_smul' := fun c T ↦ φ.map_smul c
        (T : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
      map_star' := fun T ↦ by
        ext i j
        rw [Matrix.star_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        simp only [e.coe_toBasis, e.coe_toBasis_repr_apply, e.repr_apply_apply]
        change ⟪e i, T.adjoint (e j)⟫_ℂ = star ⟪e j, T (e i)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply] }
  toMat.trans CStarMatrix.ofMatrixStarAlgEquiv

/-- **KRS $C^*$-algebra classification isomorphism.** For $n \ge 3$ and $x \in \Lambda_n$ with
denominator $d = \mathrm{krsDen}\, n\, (\mathrm{krsIndex}\, hn\, hx)$, the universal
projection-sum algebra `ProjectionSumAlgebra n x` is $\ast$-isomorphic to $M_d(\mathbb{C})$. -/
def krsCStarEquiv {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    ProjectionSumAlgebra n x ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (krsDen n (krsIndex hn hx))) (Fin (krsDen n (krsIndex hn hx))) ℂ := by
  let π := krsCanonicalRep hn hx
  have hirr := isIrreducible_krsCanonicalRep hn hx
  have hinj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hnontriv : Nontrivial (ProjectionSumAlgebra n x) := ⟨⟨a, 0, ha0⟩⟩
    obtain ⟨φ, hφ_ext, hφ_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self a
    let ω := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
    have hω_irr : ω.gnsStarAlgHom.IsIrreducible :=
      (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_ext.1).mp hφ_ext
    obtain ⟨U, hU⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum
      hn hx ω.gnsStarAlgHom hω_irr
    have h0 : ω.gnsStarAlgHom a ω.gnsVector = 0 := by
      apply U.injective
      rw [hU a ω.gnsVector, ha, zero_apply, map_zero]
    have hinner : ((‖ω.gnsStarAlgHom a ω.gnsVector‖ : ℂ) ^ 2) = (‖a‖ : ℂ) ^ 2 := by
      have hsq : ⟪ω.gnsStarAlgHom a ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ =
          (‖ω.gnsStarAlgHom a ω.gnsVector‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (ω.gnsStarAlgHom a ω.gnsVector)
      rw [← hsq]
      have hvec := PositiveLinearMap.inner_gnsStarAlgHom_gnsVector ω a a
      rw [hvec, TauCeti.stateToPositiveLinearMap_apply, hφ_val]
    have hnorm0 : ‖ω.gnsStarAlgHom a ω.gnsVector‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm0, Complex.ofReal_zero, zero_pow two_ne_zero] at hinner
    have ha_norm : ‖a‖ = 0 := by
      have hre := congrArg Complex.re hinner
      have hre' : (0 : ℝ) = ‖a‖ ^ 2 := by
        simpa [← Complex.ofReal_pow] using hre
      exact sq_eq_zero_iff.mp hre'.symm
    exact ha0 (norm_eq_zero.mp ha_norm)
  have hsurj : Function.Surjective π := by
    intro T
    let S : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx)))) := π.range
    have hcomm_bot : π.toNonUnitalStarAlgHom.commutant = ⊥ :=
      ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp
        (StarAlgHom.isIrreducible_iff.mp hirr)).2
    have hmem_bicomm : T ∈ (S : Set _).centralizer.centralizer := by
      intro B hB
      have hB_comm : B ∈ π.toNonUnitalStarAlgHom.commutant := by
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro a
        exact (hB (π a) ⟨a, rfl⟩).symm
      rw [hcomm_bot, VonNeumannAlgebra.mem_bot] at hB_comm
      rcases hB_comm with ⟨c, rfl⟩
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    let e := EuclideanSpace.basisFun (Fin (krsDen n (krsIndex hn hx))) ℂ
    have happrox : ∀ k : ℕ, ∃ s ∈ S, ∀ i,
        ‖T (e i) - s (e i)‖ < (1 / ((k : ℝ) + 1)) := fun k ↦
      S.exists_forall_norm_sub_apply_lt_of_mem_centralizer_centralizer hmem_bicomm e
        (by positivity)
    choose s hs_mem hs_bound using happrox
    have hcl : T ∈ closure (S : Set _) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let N := (k + 1) * (krsDen n (krsIndex hn hx) + 1)
      have hN_pos : (0 : ℝ) < ((N : ℝ) + 1) := by positivity
      refine ⟨s N, hs_mem N, ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_) hk
      have hv_decomp : v = ∑ i, v i • e i := (e.sum_repr_symm v).symm
      have hlt_k : (krsDen n (krsIndex hn hx) : ℝ) * (1 / ((N : ℝ) + 1)) ≤
          1 / ((k : ℝ) + 1) := by
        rw [mul_one_div, div_le_div_iff₀ hN_pos (by positivity)]
        have hN_cast : (N : ℝ) + 1 =
            ((k : ℝ) + 1) * ((krsDen n (krsIndex hn hx) : ℝ) + 1) + 1 := by
          simp only [N]; push_cast; ring
        nlinarith
      calc ‖(T - s N) v‖
          = ‖∑ i, v i • (T (e i) - s N (e i))‖ := by
              nth_rw 1 [hv_decomp]; simp [map_sum, map_smul, smul_sub]
        _ ≤ ∑ i, ‖v i • (T (e i) - s N (e i))‖ := norm_sum_le _ _
        _ = ∑ i, ‖v i‖ * ‖T (e i) - s N (e i)‖ := Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _
        _ ≤ ∑ i, ‖v‖ * (1 / ((N : ℝ) + 1)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul (PiLp.norm_apply_le v i)
                (hs_bound N i).le (norm_nonneg _) (norm_nonneg _)
        _ = (krsDen n (krsIndex hn hx) : ℝ) * (1 / ((N : ℝ) + 1)) * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (1 / ((k : ℝ) + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right hlt_k (norm_nonneg v)
    let M : Submodule ℂ (EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx)))) :=
      S.toSubalgebra.toSubmodule
    let _ : FiniteDimensional ℂ M := FiniteDimensional.finiteDimensional_submodule _
    have hclosed : IsClosed (M : Set (EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))))) :=
      Submodule.isClosed_of_finiteDimensional (𝕜 := ℂ) M
    have hclM : T ∈ closure (M : Set (EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))) →L[ℂ]
        EuclideanSpace ℂ (Fin (krsDen n (krsIndex hn hx))))) := hcl
    rw [hclosed.closure_eq] at hclM
    exact hclM
  exact (StarAlgEquiv.ofBijective π ⟨hinj, hsurj⟩).trans
    (euclideanSpaceCLMStarAlgEquivCStarMatrix (krsDen n (krsIndex hn hx)))

/-- Existence of the KRS matrix isomorphism
$\mathcal{P}_{n, x} \simeq_\ast M_d(\mathbb{C})$ for $n \ge 3$ and $x \in \Lambda_n$. -/
theorem projectionSumAlgebra_starAlgEquiv_cstarMatrix
    {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    Nonempty (ProjectionSumAlgebra n x ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (krsDen n (krsIndex hn hx))) (Fin (krsDen n (krsIndex hn hx))) ℂ) :=
  ⟨krsCStarEquiv hn hx⟩

/-- Every KRS projection-sum algebra $\mathcal{P}_{n, x}$ ($n \ge 3$, $x \in \Lambda_n$) is
nontrivial. -/
theorem nontrivial_projectionSumAlgebra {n : ℕ} {x : ℝ}
    (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    Nontrivial (ProjectionSumAlgebra n x) := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  let d := krsDen n (krsIndex hn hx)
  let H₀ := EuclideanSpace ℂ (Fin d)
  have hd_pos : 0 < d := krsDen_pos_of_valid (krsIndex_valid hn hx)
  let e₀ : H₀ := PiLp.single 2 ⟨0, hd_pos⟩ (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0' := congrArg (fun f : H₀ ↦ f ⟨0, hd_pos⟩) h
    simp [e₀] at h0'
  have h1 : krsCanonicalRep hn hx 1 e₀ = e₀ := by
    rw [map_one, one_apply_eq_self]
  have h0 : krsCanonicalRep hn hx 1 e₀ = 0 := by
    rw [h10, map_zero, zero_apply]
  exact he₀_ne (h1.symm.trans h0)

theorem three_halves_mem_krsSpectrumSet : (3 / 2 : ℝ) ∈ krsSpectrumSet 3 := by
  simp [krsSpectrumSet_def]

theorem four_thirds_mem_krsSpectrumSet : (4 / 3 : ℝ) ∈ krsSpectrumSet 4 := by
  rw [krsSpectrumSet_four]; exact ⟨1, by norm_num⟩

/-- Concrete $\ast$-isomorphism $\mathcal{P}_{3, 3/2} \simeq_\ast M_2(\mathbb{C})$. -/
def krsCStarEquivThreeHalves :
    ProjectionSumAlgebra 3 (3 / 2) ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  let hn : 3 ≤ 3 := le_rfl
  let hx : (3 / 2 : ℝ) ∈ krsSpectrumSet 3 := three_halves_mem_krsSpectrumSet
  have hl : krsIndex hn hx = 1 := (krsIndex_spec hn hx).1 rfl
  have hd : krsDen 3 (krsIndex hn hx) = 2 := by rw [hl, krsDen_three_one]
  (krsCStarEquiv hn hx).trans (CStarMatrix.reindexₐ ℂ ℂ (finCongr hd))

/-- Concrete $\ast$-isomorphism $\mathcal{P}_{4, 4/3} \simeq_\ast M_3(\mathbb{C})$. -/
def krsCStarEquivFourThirds :
    ProjectionSumAlgebra 4 (4 / 3) ≃⋆ₐ[ℂ] CStarMatrix (Fin 3) (Fin 3) ℂ :=
  let hn : 3 ≤ 4 := by decide
  let hx : (4 / 3 : ℝ) ∈ krsSpectrumSet 4 := four_thirds_mem_krsSpectrumSet
  have hx_eq : krsScalar 4 (krsIndex hn hx) = krsScalar 4 1 := by
    rw [← (krsIndex_spec hn hx).2.1]
    simp; norm_num
  have hl : krsIndex hn hx = 1 := (strictMono_krsScalar_of_four_le (by decide)).injective hx_eq
  have hd : krsDen 4 (krsIndex hn hx) = 3 := by rw [hl, krsDen_four]
  (krsCStarEquiv hn hx).trans (CStarMatrix.reindexₐ ℂ ℂ (finCongr hd))

/-- Nontriviality of $\mathcal{P}_{3, 3/2}$ ($M_2(\mathbb{C})$). -/
theorem nontrivial_projectionSumAlgebra_three_halves :
    Nontrivial (ProjectionSumAlgebra 3 (3 / 2)) :=
  nontrivial_projectionSumAlgebra le_rfl three_halves_mem_krsSpectrumSet

/-- Nontriviality of $\mathcal{P}_{4, 4/3}$ ($M_3(\mathbb{C})$). -/
theorem nontrivial_projectionSumAlgebra_four_thirds :
    Nontrivial (ProjectionSumAlgebra 4 (4 / 3)) :=
  nontrivial_projectionSumAlgebra (by decide) four_thirds_mem_krsSpectrumSet

end CStarAlgebra

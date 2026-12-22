module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumInstrument

import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Observable-Channel Compatibility, Naimark Extensions, and Parent Channels

This module develops the Choi-Jamiołkowski linear equivalence and topological compactness of the
set of quantum instruments compatible with a finite-dimensional POVM, observable-channel
compatibility, Naimark isometric dilations of POVMs, Lüders instruments and channels of sharp
observables, and the Heinosaari-Miyadera parent-channel factorization theorem characterizing all
channels compatible with an observable via post-processing of any Naimark parent channel.

## Main declarations

- `QuantumInformation.ofChoiMatrix`, `QuantumInformation.choiMatrix_ofChoiMatrix`,
  `QuantumInformation.ofChoiMatrix_choiMatrix`, `QuantumInformation.choiLinearEquiv`.
- `QuantumInformation.IsChannelObservableCompatible`,
  `QuantumInformation.isChannelObservableCompatible_depolarizingChannel`,
  `QuantumInformation.compatibleObservablesOfChannel`,
  `QuantumInformation.compatibleChannelsOfObservable`.
- `QuantumInformation.IsPOVM.nonempty_compatibleInstruments`,
  `QuantumInformation.choiMatrix_image_compatibleInstruments_eq`,
  `QuantumInformation.IsPOVM.isCompact_choiMatrix_image_compatibleInstruments`.
- `QuantumInformation.IsNaimarkExtension`, `QuantumInformation.IsNaimarkExtension.isPOVM`,
  `QuantumInformation.IsPOVM.exists_isNaimarkExtension`,
  `QuantumInformation.naimarkParentInstrument`, `QuantumInformation.naimarkParentChannel`,
  `QuantumInformation.IsNaimarkExtension.isQuantumChannel_naimarkParentChannel`,
  `QuantumInformation.IsNaimarkExtension.isCompatibleInstrument_naimarkParentInstrument`.
- `QuantumInformation.IsSharpObservable.isNaimarkExtension_one`,
  `QuantumInformation.luedersInstrument`, `QuantumInformation.luedersChannel`,
  `QuantumInformation.IsSharpObservable.isCompatibleInstrument_luedersInstrument`,
  `QuantumInformation.IsSharpObservable.isQuantumChannel_luedersChannel`.
- `QuantumInformation.IsNaimarkExtension.exists_quantumChannel_comp_naimarkParentInstrument`,
  `QuantumInformation.IsNaimarkExtension.isChannelObservableCompatible_iff_channelPreorder`,
  `QuantumInformation.IsNaimarkExtension.compatibleChannelsOfObservable_eq`,
  `QuantumInformation.channelEquiv_naimarkParentChannel`.

## References

* Arindam Mitra, Gautam Sharma, Sibasish Ghosh, *Information leak and incompatibility of
  physical context: A modified approach*, arXiv:2102.07732 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace QuantumInformation

/-! ### Private Matrix, Functional-Calculus, and Topological Helpers -/

private lemma matrix_eq_of_trace_mul_eq {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (h : ∀ ρ : Matrix n n ℂ, (ρ * A).trace = (ρ * B).trace) : A = B := by
  classical
  ext i j
  have hij := h (Matrix.single j i 1)
  have hsingle (M : Matrix n n ℂ) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (by simp), Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  rwa [hsingle A, hsingle B] at hij

private lemma cfc_sqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} : (cfc Real.sqrt M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt M)

private lemma cfc_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : cfc Real.sqrt M * cfc Real.sqrt M = M := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ M) := M.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt M hcont hcont]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) M = cfc (fun x : ℝ ↦ x) M :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt
      (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hM) hx)
  rw [hcongr, cfc_id' ℝ M hM.1.isSelfAdjoint]

private lemma continuous_finset_sum_complex {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_apply_le_re_trace_of_posSemidef {m : Type*} [Fintype m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) (p q : m) : ‖M p q‖ ≤ M.trace.re := by
  classical
  set S : Matrix m m ℂ := cfc Real.sqrt M
  have hS : S.IsHermitian := cfc_sqrt_isHermitian
  have hSS : Sᴴ * S = M := by rw [hS.eq, cfc_sqrt_mul_self hM]
  have hM_eq : M p q = ∑ k : m, star (S k p) * S k q := by
    rw [← hSS, Matrix.mul_apply]; rfl
  have hconj_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have htr_eq : M.trace.re = ∑ k : m, ∑ r : m, ‖S k r‖ ^ 2 := by
    rw [← hSS, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, hconj_re]
    exact Finset.sum_comm
  have hrow (k : m) : ‖S k p‖ * ‖S k q‖ ≤ ∑ r : m, ‖S k r‖ ^ 2 := by
    by_cases hpq : p = q
    · subst hpq; rw [← sq]
      exact Finset.single_le_sum (f := fun r ↦ ‖S k r‖ ^ 2) (fun r _ ↦ sq_nonneg _)
        (Finset.mem_univ p)
    · have hsum2 : ‖S k p‖ ^ 2 + ‖S k q‖ ^ 2 ≤ ∑ r : m, ‖S k r‖ ^ 2 := by
        rw [← Finset.sum_pair (f := fun r ↦ ‖S k r‖ ^ 2) hpq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (‖S k p‖ - ‖S k q‖), norm_nonneg (S k p), norm_nonneg (S k q)]
  rw [hM_eq, htr_eq]
  calc ‖∑ k : m, star (S k p) * S k q‖
      ≤ ∑ k : m, ‖star (S k p) * S k q‖ := norm_sum_le _ _
    _ = ∑ k : m, ‖S k p‖ * ‖S k q‖ := by simp
    _ ≤ ∑ k : m, ∑ r : m, ‖S k r‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hrow k

private lemma isClosed_setOf_posSemidef (m : Type*) [Finite m] :
    IsClosed {M : Matrix m m ℂ | M.PosSemidef} := by
  let _ : Fintype m := Fintype.ofFinite m
  have hcoord (p q : m) : Continuous fun M : Matrix m m ℂ ↦ M p q :=
    (continuous_apply q).comp (continuous_apply p)
  have hquad (v : m → ℂ) : Continuous fun M : Matrix m m ℂ ↦ star v ⬝ᵥ M *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact continuous_finset_sum_complex _ fun p _ ↦ continuous_const.mul
      (continuous_finset_sum_complex _ fun q _ ↦ (hcoord p q).mul continuous_const)
  have heq : {M : Matrix m m ℂ | M.PosSemidef} =
      (⋂ p : m, ⋂ q : m, {M : Matrix m m ℂ | star (M q p) = M p q}) ∩
        ⋂ v : m → ℂ, {M : Matrix m m ℂ | 0 ≤ (star v ⬝ᵥ M *ᵥ v).re} ∩
          {M : Matrix m m ℂ | 0 = (star v ⬝ᵥ M *ᵥ v).im} := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    change M.PosSemidef ↔
      (∀ p q : m, star (M q p) = M p q) ∧
        ∀ v : m → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ 0 = (star v ⬝ᵥ M *ᵥ v).im
    rw [posSemidef_iff_dotProduct_mulVec]
    refine and_congr ?_ (forall_congr' fun v ↦ Complex.nonneg_iff)
    exact ⟨fun h p q ↦ congrFun₂ h p q, fun h ↦ Matrix.ext h⟩
  rw [heq]
  refine (isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
    isClosed_eq (continuous_star.comp (hcoord q p)) (hcoord p q)).inter
    (isClosed_iInter fun v ↦ ?_)
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (hquad v))).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp (hquad v)))

/-! ### Inverse Choi Map and Choi Linear Equivalence -/

section ChoiEquiv

/-- The inverse Choi map reconstructing a linear map `Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ`
from its Choi matrix `C : Matrix (n₁ × n₂) (n₁ × n₂) ℂ`. -/
def ofChoiMatrix {n₁ n₂ : Type*} [Fintype n₁] :
    Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) where
  toFun C :=
    { toFun := fun X ↦ Matrix.of fun i₂ j₂ ↦ ∑ a : n₁, ∑ b : n₁, X a b * C (a, i₂) (b, j₂)
      map_add' := fun X Y ↦ by ext i₂ j₂; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by ext i₂ j₂; simp [mul_assoc, Finset.mul_sum] }
  map_add' C₁ C₂ := by ext X i₂ j₂; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c C := by ext X i₂ j₂; simp [mul_left_comm, Finset.mul_sum]

theorem ofChoiMatrix_def {n₁ n₂ : Type*} [Fintype n₁]
    (C : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) (X : Matrix n₁ n₁ ℂ) :
    ofChoiMatrix C X = Matrix.of fun i₂ j₂ ↦ ∑ a : n₁, ∑ b : n₁, X a b * C (a, i₂) (b, j₂) := by
  rfl

@[simp, grind =] theorem ofChoiMatrix_apply {n₁ n₂ : Type*} [Fintype n₁]
    (C : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) (X : Matrix n₁ n₁ ℂ) (i₂ j₂ : n₂) :
    ofChoiMatrix C X i₂ j₂ = ∑ a : n₁, ∑ b : n₁, X a b * C (a, i₂) (b, j₂) := by rfl

@[simp, grind =] theorem choiMatrix_ofChoiMatrix {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (C : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) : choiMatrix (ofChoiMatrix C) = C := by
  ext ⟨a, i₂⟩ ⟨b, j₂⟩
  rw [choiMatrix_apply, ofChoiMatrix_apply,
    Fintype.sum_eq_single a fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm],
    Fintype.sum_eq_single b fun y hy ↦ by simp [hy.symm]]
  simp

@[simp, grind =] theorem ofChoiMatrix_choiMatrix {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) : ofChoiMatrix (choiMatrix Φ) = Φ := by
  ext X i₂ j₂
  have hX : X = ∑ a : n₁, ∑ b : n₁, X a b • Matrix.single a b (1 : ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Fintype.sum_eq_single x fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha],
      Fintype.sum_eq_single y fun b hb ↦ by simp [hb]]
    simp
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ofChoiMatrix_apply, choiMatrix_apply]

/-- Linear equivalence between superoperators `Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` and Choi
matrices `Matrix (n₁ × n₂) (n₁ × n₂) ℂ`. -/
def choiLinearEquiv (n₁ n₂ : Type*) [Fintype n₁] [DecidableEq n₁] :
    (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) ≃ₗ[ℂ] Matrix (n₁ × n₂) (n₁ × n₂) ℂ where
  toFun := choiMatrix
  map_add' Φ Ψ := by ext ⟨a, i₂⟩ ⟨b, j₂⟩; simp
  map_smul' c Φ := by ext ⟨a, i₂⟩ ⟨b, j₂⟩; simp
  invFun := ofChoiMatrix
  left_inv := ofChoiMatrix_choiMatrix
  right_inv := choiMatrix_ofChoiMatrix

@[simp, grind =] theorem choiLinearEquiv_apply {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) : choiLinearEquiv n₁ n₂ Φ = choiMatrix Φ := by rfl

@[simp, grind =] theorem choiLinearEquiv_symm_apply {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (C : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) : (choiLinearEquiv n₁ n₂).symm C = ofChoiMatrix C := by rfl

end ChoiEquiv

/-! ### Observable-Channel Compatibility and Choi-Space Compactness -/

/-- A quantum channel `Λ` and an observable `A` are compatible if there exists an `A`-compatible
quantum instrument `Φ` whose total channel `instrumentChannel Φ` equals `Λ`. -/
def IsChannelObservableCompatible {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁] [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (A : Ω → Matrix n₁ n₁ ℂ) : Prop :=
  ∃ Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ),
    IsCompatibleInstrument A Φ ∧ instrumentChannel Φ = Λ

theorem isChannelObservableCompatible_def {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁] [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (A : Ω → Matrix n₁ n₁ ℂ) :
    IsChannelObservableCompatible Λ A =
      (∃ Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ),
        IsCompatibleInstrument A Φ ∧ instrumentChannel Φ = Λ) := by rfl

@[simp, grind =] theorem isChannelObservableCompatible_iff {Ω n₁ n₂ : Type*} [Fintype Ω]
    [Fintype n₁] [Fintype n₂] {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {A : Ω → Matrix n₁ n₁ ℂ} :
    IsChannelObservableCompatible Λ A ↔
      ∃ Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ),
        IsCompatibleInstrument A Φ ∧ instrumentChannel Φ = Λ := by rfl

/-- Any completely depolarizing channel `depolarizingChannel n₁ η` (with `η.IsDensityMatrix`) is
compatible with every POVM `A`. -/
theorem isChannelObservableCompatible_depolarizingChannel {Ω n₁ n₂ : Type*} [Fintype Ω]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {A : Ω → Matrix n₁ n₁ ℂ} (hA : IsPOVM A)
    {η : Matrix n₂ n₂ ℂ} (hη : η.IsDensityMatrix) :
    IsChannelObservableCompatible (depolarizingChannel n₁ η) A := by
  let Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) := fun x ↦
    { toFun := fun ρ ↦ (ρ * A x).trace • η
      map_add' := fun ρ₁ ρ₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, add_smul]
      map_smul' := fun c ρ ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_assoc, RingHom.id_apply] }
  have hΦ_cp (x : Ω) : IsCPMap (Φ x) := by
    rw [isCPMap_iff_choiMatrix_posSemidef]
    have hchoi : choiMatrix (Φ x) = (A x)ᵀ ⊗ₖ η := by
      ext ⟨a, i₂⟩ ⟨b, j₂⟩
      simp only [Φ, choiMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
        smul_eq_mul, kroneckerMap_apply, transpose_apply]
      have htr : (Matrix.single a b (1 : ℂ) * A x).trace = A x b a := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Fintype.sum_eq_single a fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm],
          Fintype.sum_eq_single b fun v hv ↦ by simp [hv.symm]]
        simp
      rw [htr]
    rw [hchoi]
    exact (hA.posSemidef x).transpose.kronecker hη.posSemidef
  have hsum : instrumentChannel Φ = depolarizingChannel n₁ η := by
    ext ρ i j
    simp only [instrumentChannel_apply, depolarizingChannel_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hΦ_apply (c : Ω) : Φ c ρ i j = (ρ * A c).trace * η i j := rfl
    simp_rw [hΦ_apply, ← Finset.sum_mul, hA.sum_trace_mul]
  refine ⟨Φ, isCompatibleInstrument_iff.mpr ⟨isQuantumInstrument_iff.mpr
    ⟨hΦ_cp, hsum ▸ isQuantumChannel_depolarizingChannel hη⟩, fun x ρ ↦ ?_⟩, hsum⟩
  simp [Φ, Matrix.trace_smul, hη.trace]

/-- The set of all observables (POVMs) with outcome set `Ω` compatible with a channel `Λ`. -/
def compatibleObservablesOfChannel (Ω : Type*) [Fintype Ω] {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Set (Ω → Matrix n₁ n₁ ℂ) :=
  {X | IsPOVM X ∧ IsChannelObservableCompatible Λ X}

theorem compatibleObservablesOfChannel_def (Ω : Type*) [Fintype Ω] {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    compatibleObservablesOfChannel Ω Λ = {X | IsPOVM X ∧ IsChannelObservableCompatible Λ X} := by
  rfl

@[simp, grind =] theorem mem_compatibleObservablesOfChannel_iff {Ω n₁ n₂ : Type*} [Fintype Ω]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {X : Ω → Matrix n₁ n₁ ℂ} :
    X ∈ compatibleObservablesOfChannel Ω Λ ↔ IsPOVM X ∧ IsChannelObservableCompatible Λ X := by rfl

/-- The set of all quantum channels with codomain `Matrix n₂ n₂ ℂ` compatible with an observable
`A`. -/
def compatibleChannelsOfObservable (n₂ : Type*) [Fintype n₂] {Ω n₁ : Type*} [Fintype Ω]
    [Fintype n₁] (A : Ω → Matrix n₁ n₁ ℂ) : Set (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :=
  {Γ | IsQuantumChannel Γ ∧ IsChannelObservableCompatible Γ A}

theorem compatibleChannelsOfObservable_def (n₂ : Type*) [Fintype n₂] {Ω n₁ : Type*} [Fintype Ω]
    [Fintype n₁] (A : Ω → Matrix n₁ n₁ ℂ) :
    compatibleChannelsOfObservable n₂ A =
      {Γ | IsQuantumChannel Γ ∧ IsChannelObservableCompatible Γ A} := by rfl

@[simp, grind =] theorem mem_compatibleChannelsOfObservable_iff {Ω n₁ n₂ : Type*} [Fintype Ω]
    [Fintype n₁] [Fintype n₂] {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {A : Ω → Matrix n₁ n₁ ℂ} :
    Γ ∈ compatibleChannelsOfObservable n₂ A ↔
      IsQuantumChannel Γ ∧ IsChannelObservableCompatible Γ A := by rfl

/-- For every POVM `A` and nonempty output index set `n₂`, the set `compatibleInstruments n₂ A` is
nonempty. -/
theorem IsPOVM.nonempty_compatibleInstruments {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [Nonempty n₂] {A : Ω → Matrix n₁ n₁ ℂ} (hA : IsPOVM A) :
    (compatibleInstruments n₂ A).Nonempty := by
  classical
  let η : Matrix n₂ n₂ ℂ := (Fintype.card n₂ : ℝ)⁻¹ • 1
  obtain ⟨Φ, hΦ, _⟩ := isChannelObservableCompatible_iff.mp
    (isChannelObservableCompatible_depolarizingChannel hA
      (η := η) Matrix.isDensityMatrix_inv_card_smul_one)
  exact ⟨Φ, mem_compatibleInstruments_iff.mpr hΦ⟩

/-- Characterization of the Choi-matrix image of `compatibleInstruments n₂ A` via the inverse Choi
map `ofChoiMatrix`. -/
theorem choiMatrix_image_compatibleInstruments_eq {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] (A : Ω → Matrix n₁ n₁ ℂ) :
    (fun Φ x ↦ choiMatrix (Φ x)) '' compatibleInstruments n₂ A =
      {C : Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ |
        (fun x ↦ ofChoiMatrix (C x)) ∈ compatibleInstruments n₂ A} := by
  ext C
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    simpa [ofChoiMatrix_choiMatrix] using hΦ
  · intro hC
    exact ⟨fun x ↦ ofChoiMatrix (C x), hC, funext fun x ↦ choiMatrix_ofChoiMatrix (C x)⟩

/-- For every POVM `A`, the Choi-matrix image of `compatibleInstruments n₂ A` is compact in the
product topology on `Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ`. -/
theorem IsPOVM.isCompact_choiMatrix_image_compatibleInstruments {Ω n₁ n₂ : Type*} [Fintype Ω]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {A : Ω → Matrix n₁ n₁ ℂ} (hA : IsPOVM A) :
    IsCompact ((fun Φ x ↦ choiMatrix (Φ x)) '' compatibleInstruments n₂ A) := by
  classical
  rw [choiMatrix_image_compatibleInstruments_eq]
  let S : Set (Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ) :=
    {C | (fun x ↦ ofChoiMatrix (C x)) ∈ compatibleInstruments n₂ A}
  have hS_iff (C : Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ) :
      C ∈ S ↔ (∀ x, (C x).PosSemidef) ∧
        ∀ (x : Ω) (ρ : Matrix n₁ n₁ ℂ), (ρ * A x).trace = (ofChoiMatrix (C x) ρ).trace := by
    change (fun x ↦ ofChoiMatrix (C x)) ∈ compatibleInstruments n₂ A ↔ _
    rw [mem_compatibleInstruments_iff, isCompatibleInstrument_iff, isQuantumInstrument_iff,
      isQuantumChannel_iff]
    constructor
    · rintro ⟨⟨hcp, _⟩, htr⟩
      refine ⟨fun x ↦ ?_, htr⟩
      simpa [choiMatrix_ofChoiMatrix] using
        isCPMap_iff_choiMatrix_posSemidef.mp (hcp x)
    · rintro ⟨hpsd, htr⟩
      have hcp (x : Ω) : IsCPMap (ofChoiMatrix (C x)) := by
        rw [isCPMap_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
        exact hpsd x
      refine ⟨⟨hcp, ?_, fun ρ ↦ ?_⟩, htr⟩
      · rw [instrumentChannel_def]
        exact isCPMap_sum Finset.univ _ fun x _ ↦ hcp x
      · rw [instrumentChannel_apply, Matrix.trace_sum]
        simp_rw [← htr _ ρ]
        exact hA.sum_trace_mul ρ
  have hbox : IsCompact {C : Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ |
      ∀ x p q, C x p q ∈ Metric.closedBall (0 : ℂ) (A x).trace.re} :=
    isCompact_pi_infinite fun x ↦ isCompact_pi_infinite fun p ↦
      isCompact_pi_infinite fun q ↦ isCompact_closedBall (0 : ℂ) (A x).trace.re
  refine hbox.of_isClosed_subset ?_ fun C hC x p q ↦ ?_
  · have hS_eq : S =
        (⋂ x : Ω, {C | (C x).PosSemidef}) ∩
          ⋂ (x : Ω) (ρ : Matrix n₁ n₁ ℂ), {C | (ρ * A x).trace = (ofChoiMatrix (C x) ρ).trace} := by
      ext C; simp only [Set.mem_inter_iff, Set.mem_iInter]; exact hS_iff C
    change IsClosed S
    rw [hS_eq]
    refine (isClosed_iInter fun x ↦
      (isClosed_setOf_posSemidef (n₁ × n₂)).preimage (continuous_apply x)).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun ρ ↦ ?_)
    refine isClosed_eq continuous_const ?_
    have htr_fn : (fun C : Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ ↦ (ofChoiMatrix (C x) ρ).trace) =
        fun C ↦ ∑ i₂ : n₂, ∑ a : n₁, ∑ b : n₁, ρ a b * C x (a, i₂) (b, i₂) := by
      ext C; simp [Matrix.trace, ofChoiMatrix_apply]
    rw [htr_fn]
    exact continuous_finset_sum_complex _ fun i₂ _ ↦ continuous_finset_sum_complex _ fun a _ ↦
      continuous_finset_sum_complex _ fun b _ ↦ continuous_const.mul
        ((continuous_apply (b, i₂)).comp
          ((continuous_apply (ι := n₁ × n₂) (A := fun _ ↦ n₁ × n₂ → ℂ) (a, i₂)).comp
            (continuous_apply x)))
  · obtain ⟨hpsd, htr⟩ := (hS_iff C).mp hC
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr_eq : (C x).trace = (A x).trace := by
      calc (C x).trace
          = ∑ a : n₁, ∑ i₂ : n₂, C x (a, i₂) (a, i₂) := by
              simp [Matrix.trace, Fintype.sum_prod_type]
        _ = ∑ a : n₁, (ofChoiMatrix (C x) (Matrix.single a a 1)).trace := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [Matrix.trace, Matrix.diag_apply, ofChoiMatrix_apply]
              refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
              rw [Fintype.sum_eq_single a fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm],
                Fintype.sum_eq_single a fun v hv ↦ by simp [hv.symm]]
              simp
        _ = ∑ a : n₁, (Matrix.single a a (1 : ℂ) * A x).trace :=
              Finset.sum_congr rfl fun a _ ↦ (htr x (Matrix.single a a 1)).symm
        _ = (A x).trace := by
              rw [Matrix.trace]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Matrix.trace]
              simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
              rw [Fintype.sum_eq_single a fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm],
                Fintype.sum_eq_single a fun v hv ↦ by simp [hv.symm]]
              simp
    rw [← congrArg Complex.re htr_eq]
    exact norm_apply_le_re_trace_of_posSemidef (hpsd x) p q

/-! ### Naimark Extensions, Parent Channels, and Lüders Instruments -/

/-- A Naimark extension `(V, A_hat)` of an observable `A : Ω → Matrix n n ℂ` consists of an
isometry `V : Matrix k n ℂ` (`Vᴴ * V = 1`) and a sharp observable `A_hat : Ω → Matrix k k ℂ`
such that `Vᴴ * A_hat x * V = A x` for all `x`. -/
def IsNaimarkExtension {Ω n k : Type*} [Fintype Ω] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Ω → Matrix n n ℂ) (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) : Prop :=
  Vᴴ * V = 1 ∧ IsSharpObservable A_hat ∧ ∀ x, Vᴴ * A_hat x * V = A x

theorem isNaimarkExtension_def {Ω n k : Type*} [Fintype Ω] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : Ω → Matrix n n ℂ) (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) :
    IsNaimarkExtension A V A_hat =
      (Vᴴ * V = 1 ∧ IsSharpObservable A_hat ∧ ∀ x, Vᴴ * A_hat x * V = A x) := by rfl

@[simp, grind =] theorem isNaimarkExtension_iff {Ω n k : Type*} [Fintype Ω] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ}
    {A_hat : Ω → Matrix k k ℂ} :
    IsNaimarkExtension A V A_hat ↔
      Vᴴ * V = 1 ∧ IsSharpObservable A_hat ∧ ∀ x, Vᴴ * A_hat x * V = A x := by rfl

theorem IsNaimarkExtension.conjTranspose_mul_self {Ω n k : Type*} [Fintype Ω] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ}
    {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) : Vᴴ * V = 1 := hN.1

theorem IsNaimarkExtension.isSharpObservable {Ω n k : Type*} [Fintype Ω] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ}
    {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) :
    IsSharpObservable A_hat := hN.2.1

theorem IsNaimarkExtension.conjTranspose_mul_mul {Ω n k : Type*} [Fintype Ω] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ}
    {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) (x : Ω) :
    Vᴴ * A_hat x * V = A x := hN.2.2 x

/-- Any operator family admitting a Naimark extension is a POVM. -/
theorem IsNaimarkExtension.isPOVM {Ω n k : Type*} [Fintype Ω] [Finite n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ}
    {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) : IsPOVM A := by
  let _ : Fintype n := Fintype.ofFinite n
  refine isPOVM_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [← hN.conjTranspose_mul_mul x]
    exact (hN.isSharpObservable.isPOVM.posSemidef x).conjTranspose_mul_mul_same V
  · calc ∑ x : Ω, A x = ∑ x : Ω, Vᴴ * A_hat x * V :=
          Finset.sum_congr rfl fun x _ ↦ (hN.conjTranspose_mul_mul x).symm
      _ = Vᴴ * (∑ x : Ω, A_hat x) * V := by symm; rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = Vᴴ * V := by rw [hN.isSharpObservable.isPOVM.sum_eq_one, Matrix.mul_one]
      _ = 1 := hN.conjTranspose_mul_self

/-- **Naimark Dilation Theorem**: every POVM `A : Ω → Matrix n n ℂ` admits a Naimark extension on
`Ω × n` given explicitly by `V (x, i) j = (cfc Real.sqrt (A x)) i j` and the block-projection
sharp observable `A_hat`. -/
theorem IsPOVM.exists_isNaimarkExtension {Ω n : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype n]
    [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsPOVM A) :
    ∃ (V : Matrix (Ω × n) n ℂ) (A_hat : Ω → Matrix (Ω × n) (Ω × n) ℂ),
      IsNaimarkExtension A V A_hat := by
  let V : Matrix (Ω × n) n ℂ := Matrix.of fun p j ↦ cfc Real.sqrt (A p.1) p.2 j
  let A_hat : Ω → Matrix (Ω × n) (Ω × n) ℂ := fun x ↦
    Matrix.of fun p q ↦ if p.1 = x ∧ q.1 = x ∧ p.2 = q.2 then 1 else 0
  have hS (x : Ω) : (cfc Real.sqrt (A x)).IsHermitian := cfc_sqrt_isHermitian
  have hSS (x : Ω) : cfc Real.sqrt (A x) * cfc Real.sqrt (A x) = A x :=
    cfc_sqrt_mul_self (hA.posSemidef x)
  have hVAV (x : Ω) : Vᴴ * A_hat x * V = A x := by
    rw [← hSS x]
    ext i j
    simp only [V, A_hat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    have houter :
        ∑ a : Ω, ∑ a' : n, (∑ b : Ω, ∑ c : n,
            star (cfc Real.sqrt (A b) c i) *
              (if b = x ∧ a = x ∧ c = a' then (1 : ℂ) else 0)) *
            cfc Real.sqrt (A a) a' j =
          ∑ a' : n, star (cfc Real.sqrt (A x) a' i) * cfc Real.sqrt (A x) a' j := by
      rw [Fintype.sum_eq_single x (fun a ha ↦ Finset.sum_eq_zero fun a' _ ↦ by simp [ha])]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul, Fintype.sum_eq_single x (fun b hb ↦ by simp [hb]),
        Finset.sum_mul, Fintype.sum_eq_single a' (fun c hc ↦ by simp [hc])]
      simp
    rw [houter]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [← conjTranspose_apply, (hS x).eq]
  have hAhat_pos (x : Ω) : (A_hat x).PosSemidef := by
    let P : Matrix (Ω × n) n ℂ := Matrix.of fun p j ↦ if p.1 = x ∧ p.2 = j then 1 else 0
    have hPP : A_hat x = P * Pᴴ := by
      ext ⟨y, i⟩ ⟨z, j⟩
      simp only [A_hat, P, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      by_cases hy : y = x <;> by_cases hz : z = x <;> by_cases hij : i = j <;> simp [hy, hz, hij]
    rw [hPP]; exact posSemidef_self_mul_conjTranspose P
  have hAhat_sum : ∑ x : Ω, A_hat x = 1 := by
    ext ⟨y, i⟩ ⟨z, j⟩
    simp only [A_hat, Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Fintype.sum_eq_single y (fun x hx ↦ by simp [hx.symm])]
    by_cases hyz : y = z <;> by_cases hij : i = j
    · simp [hyz, hij]
    · simp [hyz, hij]
    · simpa [hyz, hij] using Ne.symm hyz
    · simp [hyz, hij]
  have hAhat_idem (x : Ω) : A_hat x * A_hat x = A_hat x := by
    ext ⟨y, i⟩ ⟨z, j⟩
    simp only [A_hat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
    by_cases hy : y = x <;> by_cases hz : z = x
    · rw [Fintype.sum_eq_single x (fun w hw ↦ by simp [hw]),
        Fintype.sum_eq_single i (fun k hk ↦ by simp [hy, hk.symm])]
      by_cases hij : i = j <;> simp [hy, hz, hij]
    all_goals simp [hy, hz]
  have hVV : Vᴴ * V = 1 := by
    have hsum : ∑ x : Ω, Vᴴ * A_hat x * V = Vᴴ * (∑ x : Ω, A_hat x) * V := by
      symm; rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hAhat_sum, Matrix.mul_one] at hsum
    rw [← hsum]
    simp_rw [hVAV]
    exact hA.sum_eq_one
  exact ⟨V, A_hat, hVV, isSharpObservable_iff.mpr ⟨isPOVM_iff.mpr ⟨hAhat_pos, hAhat_sum⟩,
    hAhat_idem⟩, hVAV⟩

/-- The Naimark parent instrument `Φ_A(x)(ρ) = A_hat(x) V ρ Vᴴ A_hat(x)ᴴ` associated with an
isometry `V` and operator family `A_hat`. -/
def naimarkParentInstrument {Ω n k : Type*} [Fintype n] [Fintype k]
    (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) (x : Ω) : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ :=
  krausConjLinearMap (A_hat x * V)

theorem naimarkParentInstrument_def {Ω n k : Type*} [Fintype n] [Fintype k]
    (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) (x : Ω) :
    naimarkParentInstrument V A_hat x = krausConjLinearMap (A_hat x * V) := by rfl

@[simp, grind =] theorem naimarkParentInstrument_apply {Ω n k : Type*} [Fintype n] [Fintype k]
    (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) (x : Ω) (ρ : Matrix n n ℂ) :
    naimarkParentInstrument V A_hat x ρ = A_hat x * V * ρ * Vᴴ * (A_hat x)ᴴ := by
  simp only [naimarkParentInstrument, krausConjLinearMap_apply, conjTranspose_mul,
    Matrix.mul_assoc]

/-- The Naimark parent channel `Λ_A(ρ) = ∑ x, A_hat(x) V ρ Vᴴ A_hat(x)ᴴ` associated with an
isometry `V` and operator family `A_hat`. -/
def naimarkParentChannel {Ω n k : Type*} [Fintype Ω] [Fintype n] [Fintype k]
    (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ :=
  instrumentChannel (naimarkParentInstrument V A_hat)

theorem naimarkParentChannel_def {Ω n k : Type*} [Fintype Ω] [Fintype n] [Fintype k]
    (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) :
    naimarkParentChannel V A_hat = instrumentChannel (naimarkParentInstrument V A_hat) := by rfl

@[simp, grind =] theorem naimarkParentChannel_apply {Ω n k : Type*} [Fintype Ω] [Fintype n]
    [Fintype k] (V : Matrix k n ℂ) (A_hat : Ω → Matrix k k ℂ) (ρ : Matrix n n ℂ) :
    naimarkParentChannel V A_hat ρ = ∑ x, A_hat x * V * ρ * Vᴴ * (A_hat x)ᴴ := by
  simp [naimarkParentChannel, instrumentChannel_apply]

/-- The Naimark parent channel of a Naimark extension is a quantum channel. -/
theorem IsNaimarkExtension.isQuantumChannel_naimarkParentChannel {Ω n k : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ}
    {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) :
    IsQuantumChannel (naimarkParentChannel V A_hat) := by
  refine isQuantumChannel_iff.mpr ⟨?_, fun X ↦ ?_⟩
  · rw [naimarkParentChannel_def, instrumentChannel_def]
    exact isCPMap_sum Finset.univ _ fun x _ ↦
      isCPMap_conj (A_hat x * V)
  · rw [naimarkParentChannel_apply, Matrix.trace_sum]
    have htr (x : Ω) : (A_hat x * V * X * Vᴴ * (A_hat x)ᴴ).trace = (X * A x).trace := by
      rw [hN.isSharpObservable.conjTranspose_eq x]
      calc (A_hat x * V * X * Vᴴ * A_hat x).trace
          = (V * X * Vᴴ * (A_hat x * A_hat x)).trace := by
            simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (A_hat x)]
            simp only [Matrix.mul_assoc]
        _ = (V * X * Vᴴ * A_hat x).trace := by rw [hN.isSharpObservable.mul_self x]
        _ = (X * (Vᴴ * A_hat x * V)).trace := by
            simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm V]; simp only [Matrix.mul_assoc]
        _ = (X * A x).trace := by rw [hN.conjTranspose_mul_mul x]
    simp_rw [htr]
    exact hN.isPOVM.sum_trace_mul X

/-- The Naimark parent instrument of a Naimark extension is an `A`-compatible quantum
instrument. -/
theorem IsNaimarkExtension.isCompatibleInstrument_naimarkParentInstrument {Ω n k : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {A : Ω → Matrix n n ℂ}
    {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ} (hN : IsNaimarkExtension A V A_hat) :
    IsCompatibleInstrument A (naimarkParentInstrument V A_hat) := by
  refine isCompatibleInstrument_iff.mpr ⟨isQuantumInstrument_iff.mpr
    ⟨fun x ↦ isCPMap_conj (A_hat x * V), hN.isQuantumChannel_naimarkParentChannel⟩,
    fun x ρ ↦ ?_⟩
  rw [naimarkParentInstrument_apply, hN.isSharpObservable.conjTranspose_eq x]
  calc (ρ * A x).trace = (ρ * (Vᴴ * A_hat x * V)).trace := by rw [hN.conjTranspose_mul_mul x]
    _ = (Vᴴ * A_hat x * V * ρ).trace := Matrix.trace_mul_comm ρ _
    _ = (A_hat x * V * ρ * Vᴴ).trace := by
        rw [Matrix.mul_assoc Vᴴ (A_hat x) V]
        exact (Matrix.trace_mul_cycle (A_hat x * V) ρ Vᴴ).symm
    _ = (A_hat x * A_hat x * (V * ρ * Vᴴ)).trace := by
        rw [hN.isSharpObservable.mul_self x]; simp only [Matrix.mul_assoc]
    _ = (A_hat x * (A_hat x * V * ρ * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (A_hat x * V * ρ * Vᴴ * A_hat x).trace := Matrix.trace_mul_comm (A_hat x) _

/-- Every sharp observable `A` is its own Naimark extension via the identity isometry `1`. -/
theorem IsSharpObservable.isNaimarkExtension_one {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) :
    IsNaimarkExtension A (1 : Matrix n n ℂ) A :=
  ⟨by rw [conjTranspose_one, Matrix.mul_one], hA,
    fun x ↦ by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- The Lüders instrument `Φ_A(x)(ρ) = A(x) ρ A(x)ᴴ` associated with an operator family `A`,
defined as `naimarkParentInstrument 1 A`. -/
def luedersInstrument {Ω n : Type*} [Fintype n] [DecidableEq n]
    (A : Ω → Matrix n n ℂ) : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  naimarkParentInstrument (1 : Matrix n n ℂ) A

theorem luedersInstrument_def {Ω n : Type*} [Fintype n] [DecidableEq n]
    (A : Ω → Matrix n n ℂ) :
    luedersInstrument A = naimarkParentInstrument (1 : Matrix n n ℂ) A := by rfl

@[simp, grind =] theorem luedersInstrument_apply {Ω n : Type*} [Fintype n] [DecidableEq n]
    (A : Ω → Matrix n n ℂ) (x : Ω) (ρ : Matrix n n ℂ) :
    luedersInstrument A x ρ = A x * ρ * (A x)ᴴ := by
  simp [luedersInstrument, naimarkParentInstrument_apply]

theorem IsSharpObservable.luedersInstrument_apply {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A)
    (x : Ω) (ρ : Matrix n n ℂ) : luedersInstrument A x ρ = A x * ρ * A x := by
  rw [QuantumInformation.luedersInstrument_apply, hA.conjTranspose_eq x]

/-- The Lüders dephasing channel `Λ_A(ρ) = ∑ x, A(x) ρ A(x)ᴴ` associated with `A`, defined as
`naimarkParentChannel 1 A`. -/
def luedersChannel {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (A : Ω → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  naimarkParentChannel (1 : Matrix n n ℂ) A

theorem luedersChannel_def {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (A : Ω → Matrix n n ℂ) :
    luedersChannel A = naimarkParentChannel (1 : Matrix n n ℂ) A := by rfl

@[simp, grind =] theorem luedersChannel_apply {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] (A : Ω → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    luedersChannel A ρ = ∑ x, A x * ρ * (A x)ᴴ := by
  simp [luedersChannel, naimarkParentChannel_apply]

theorem IsSharpObservable.luedersChannel_apply {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) (ρ : Matrix n n ℂ) :
    luedersChannel A ρ = ∑ x, A x * ρ * A x := by
  rw [QuantumInformation.luedersChannel_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hA.conjTranspose_eq x]

theorem IsSharpObservable.isCompatibleInstrument_luedersInstrument {Ω n : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) :
    IsCompatibleInstrument A (luedersInstrument A) :=
  hA.isNaimarkExtension_one.isCompatibleInstrument_naimarkParentInstrument

theorem IsSharpObservable.isQuantumChannel_luedersChannel {Ω n : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) :
    IsQuantumChannel (luedersChannel A) :=
  hA.isNaimarkExtension_one.isQuantumChannel_naimarkParentChannel

/-! ### Parent-Channel Factorization and Concatenation Uniqueness -/

/-- **Parent-Channel Instrument Factorization**: for any Naimark extension `(V, A_hat)` of `A`,
every `A`-compatible quantum instrument `Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)` with nonempty
codomain index set `m` factors as `Φ x = Θ ∘ (naimarkParentInstrument V A_hat x)` for some
quantum channel `Θ`. -/
theorem IsNaimarkExtension.exists_quantumChannel_comp_naimarkParentInstrument {Ω n k m : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) {Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)}
    (hΦ : IsCompatibleInstrument A Φ) :
    ∃ Θ : Matrix k k ℂ →ₗ[ℂ] Matrix m m ℂ,
      IsQuantumChannel Θ ∧ ∀ x, Φ x = Θ.comp (naimarkParentInstrument V A_hat x) := by
  classical
  let η : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • 1
  have hη : η.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hfactor (x : Ω) :
      ∃ (P : Matrix k k ℂ) (K : (n × m) → Matrix m k ℂ),
        P.PosSemidef ∧ P * P = P ∧ P * (A_hat x) = P ∧ (A_hat x) * P = P ∧
        P * (A_hat x * V) = A_hat x * V ∧ (∀ s, K s * P = K s) ∧ ∑ s, (K s)ᴴ * K s = P ∧
        ∀ ρ : Matrix n n ℂ, Φ x ρ = ∑ s, (K s * (A_hat x * V)) * ρ * (K s * (A_hat x * V))ᴴ := by
    obtain ⟨J, hJ⟩ := isCPMap_iff_exists_kraus.mp
      (hΦ.isQuantumInstrument.isCPMap x)
    have hJsum : ∑ s, (J s)ᴴ * J s = A x := by
      apply matrix_eq_of_trace_mul_eq; intro ρ
      rw [hΦ.trace_eq x ρ, hJ ρ, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    let Z : Matrix k n ℂ := A_hat x * V
    have hZZ : Zᴴ * Z = A x := by
      dsimp only [Z]
      rw [conjTranspose_mul, Matrix.mul_assoc, hN.isSharpObservable.conjTranspose_eq x,
        ← Matrix.mul_assoc (A_hat x), hN.isSharpObservable.mul_self x, ← Matrix.mul_assoc,
        hN.conjTranspose_mul_mul x]
    let E_k := EuclideanSpace ℂ k
    let E_n := EuclideanSpace ℂ n
    let Zlin : E_n →ₗ[ℂ] E_k := Matrix.toEuclideanLin Z
    let S : Submodule ℂ E_k := LinearMap.range Zlin
    let proj : E_k →ₗ[ℂ] E_k := (S.starProjection : E_k →L[ℂ] E_k).toLinearMap
    let P : Matrix k k ℂ := LinearMap.toMatrix (EuclideanSpace.basisFun k ℂ).toBasis
      (EuclideanSpace.basisFun k ℂ).toBasis proj
    have hP_proj : P.toEuclideanLin = proj := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    have hP_idem : P * P = P := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul 2 2 2, hP_proj]; ext v i
      simp only [LinearMap.comp_apply, proj, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)]
    have hP_herm : P.IsHermitian := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff, hP_proj]
      exact fun u v ↦ S.starProjection_isSymmetric u v
    have hP_pos : P.PosSemidef := by
      have hPP : P * P = Pᴴ * P := by rw [hP_herm.eq]
      rw [← hP_idem, hPP]
      exact posSemidef_conjTranspose_mul_self P
    have hZ_mem (v : E_n) : Zlin v ∈ S := LinearMap.mem_range_self Zlin v
    have hPZ : P * Z = Z := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul 2 2 2, hP_proj]; ext v i
      simp only [LinearMap.comp_apply, proj, ContinuousLinearMap.coe_coe]
      change (S.starProjection (Zlin v)).ofLp i = (Zlin v).ofLp i
      rw [Submodule.starProjection_eq_self_iff.mpr (hZ_mem v)]
    have hS_le_Ahat : ∀ w ∈ S, (A_hat x).toEuclideanLin w = w := by
      rintro w ⟨v, rfl⟩
      have hAZ : A_hat x * Z = Z := by
        dsimp only [Z]; rw [← Matrix.mul_assoc, hN.isSharpObservable.mul_self x]
      have := congrArg (fun M : Matrix k n ℂ ↦ M.toEuclideanLin v) hAZ
      rwa [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply] at this
    have hAhatP : A_hat x * P = P := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul 2 2 2, hP_proj]; ext v i
      simp only [LinearMap.comp_apply, proj, ContinuousLinearMap.coe_coe]
      exact congrFun (congrArg (fun w : E_k ↦ w.ofLp)
        (hS_le_Ahat _ (S.starProjection_apply_mem v))) i
    have hPAhat : P * A_hat x = P := by
      calc P * A_hat x = Pᴴ * (A_hat x)ᴴ := by
            rw [hP_herm.eq, hN.isSharpObservable.conjTranspose_eq x]
        _ = (A_hat x * P)ᴴ := by rw [conjTranspose_mul]
        _ = Pᴴ := by rw [hAhatP]
        _ = P := hP_herm.eq
    have hker (s : n × m) (v : E_n) (hv : Zlin v = 0) : (J s).toEuclideanLin v = 0 := by
      have hZv : ‖Zlin v‖ ^ 2 = 0 := by rw [hv, norm_zero, zero_pow two_ne_zero]
      have hnorm_Z : (‖Zlin v‖ ^ 2 : ℝ) = (star v.ofLp ⬝ᵥ A x *ᵥ v.ofLp).re := by
        have h1 : ‖Zlin v‖ ^ 2 = RCLike.re (inner ℂ (Zlin v) (Zlin v)) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [h1]
        have h2 : inner ℂ (Zlin v) (Zlin v) = star v.ofLp ⬝ᵥ (Zᴴ * Z) *ᵥ v.ofLp := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change (Z *ᵥ v.ofLp) ⬝ᵥ star (Z *ᵥ v.ofLp) = _
          rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        rw [h2, hZZ]; rfl
      have hnorm_sum : ∑ t : n × m, ‖(J t).toEuclideanLin v‖ ^ 2 =
          (star v.ofLp ⬝ᵥ A x *ᵥ v.ofLp).re := by
        rw [← hJsum]
        have h3 : (star v.ofLp ⬝ᵥ (∑ t, (J t)ᴴ * J t) *ᵥ v.ofLp).re =
            ∑ t, ‖(J t).toEuclideanLin v‖ ^ 2 := by
          rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht : star v.ofLp ⬝ᵥ ((J t)ᴴ * J t) *ᵥ v.ofLp =
              inner ℂ ((J t).toEuclideanLin v) ((J t).toEuclideanLin v) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            change star v.ofLp ⬝ᵥ ((J t)ᴴ * J t) *ᵥ v.ofLp =
              (J t *ᵥ v.ofLp) ⬝ᵥ star (J t *ᵥ v.ofLp)
            rw [dotProduct_comm (J t *ᵥ v.ofLp), Matrix.star_mulVec,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          rw [ht, inner_self_eq_norm_sq_to_K]; norm_cast
        exact h3.symm
      rw [← hnorm_Z, hZv] at hnorm_sum
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg _).mp
        hnorm_sum s (Finset.mem_univ s)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs0)
    let E_m := EuclideanSpace ℂ m
    let Llin (s : n × m) : E_k →ₗ[ℂ] E_m :=
      ((LinearMap.ker Zlin).liftQ (J s).toEuclideanLin
        (fun v hv ↦ hker s v (LinearMap.mem_ker.mp hv))).comp
        ((LinearMap.quotKerEquivRange Zlin).symm.toLinearMap.comp
          (S.starProjection.toLinearMap.codRestrict S fun v ↦ S.starProjection_apply_mem v))
    let K (s : n × m) : Matrix m k ℂ := LinearMap.toMatrix
      (EuclideanSpace.basisFun k ℂ).toBasis (EuclideanSpace.basisFun m ℂ).toBasis (Llin s)
    have hK_lin (s : n × m) : (K s).toEuclideanLin = Llin s := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    have hKZ (s : n × m) : K s * Z = J s := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul 2 2 2, hK_lin s]; ext v i
      simp only [LinearMap.comp_apply, Llin]
      have hprojv :
          (S.starProjection.toLinearMap.codRestrict S fun w ↦ S.starProjection_apply_mem w)
            (Zlin v) = ⟨Zlin v, hZ_mem v⟩ :=
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (hZ_mem v))
      rw [hprojv]
      have hinv : (LinearMap.quotKerEquivRange Zlin).symm ⟨Zlin v, hZ_mem v⟩ =
          Submodule.Quotient.mk v :=
        (LinearMap.quotKerEquivRange Zlin).injective
          (by rw [LinearEquiv.apply_symm_apply]; rfl)
      simp only [LinearEquiv.coe_toLinearMap, hinv]
      rfl
    have hKP (s : n × m) : K s * P = K s := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul 2 2 2, hK_lin s, hP_proj]; ext v i
      simp only [LinearMap.comp_apply, Llin, proj, ContinuousLinearMap.coe_coe]
      have hidem : S.starProjection (S.starProjection v) = S.starProjection v :=
        Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
      have hcod :
          (S.starProjection.toLinearMap.codRestrict S fun w ↦ S.starProjection_apply_mem w)
            (S.starProjection v) =
          (S.starProjection.toLinearMap.codRestrict S fun w ↦ S.starProjection_apply_mem w) v :=
        Subtype.ext hidem
      rw [hcod]
    have hKsum : ∑ s, (K s)ᴴ * K s = P := by
      rw [← sub_eq_zero]
      apply Matrix.toEuclideanLin.injective
      rw [map_zero, ← inner_map_self_eq_zero]
      intro w_e
      suffices hinner : ⟪w_e, ((∑ s, (K s)ᴴ * K s) - P).toEuclideanLin w_e⟫_ℂ = 0 by
        rw [← inner_conj_symm, hinner, map_zero]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star w_e.ofLp ⬝ᵥ ((∑ s, (K s)ᴴ * K s) - P) *ᵥ w_e.ofLp = 0
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero]
      let w : k → ℂ := w_e.ofLp
      let w₁_e : E_k := S.starProjection w_e
      obtain ⟨v, hv⟩ : ∃ v : E_n, Zlin v = w₁_e := S.starProjection_apply_mem w_e
      have hPw : P *ᵥ w = w₁_e.ofLp := by
        change (P.toEuclideanLin w_e).ofLp = (proj w_e).ofLp
        rw [hP_proj]
      have hZ_v : Z *ᵥ v.ofLp = P *ᵥ w := by rw [hPw, ← hv]; rfl
      have hK_w (s : n × m) : K s *ᵥ w = J s *ᵥ v.ofLp := by
        calc K s *ᵥ w = (K s * P) *ᵥ w := by rw [hKP s]
          _ = K s *ᵥ (P *ᵥ w) := by rw [Matrix.mulVec_mulVec]
          _ = K s *ᵥ (Z *ᵥ v.ofLp) := by rw [hZ_v]
          _ = (K s * Z) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
          _ = J s *ᵥ v.ofLp := by rw [hKZ s]
      have hL : star w ⬝ᵥ (∑ s : n × m, (K s)ᴴ * K s) *ᵥ w =
          star v.ofLp ⬝ᵥ A x *ᵥ v.ofLp := by
        rw [Matrix.sum_mulVec, dotProduct_sum, ← hJsum, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc star w ⬝ᵥ ((K s)ᴴ * K s) *ᵥ w
            = star w ⬝ᵥ (K s)ᴴ *ᵥ (K s *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
          _ = (star w ᵥ* (K s)ᴴ) ⬝ᵥ (K s *ᵥ w) := Matrix.dotProduct_mulVec _ _ _
          _ = star (K s *ᵥ w) ⬝ᵥ (K s *ᵥ w) := by
              rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star (J s *ᵥ v.ofLp) ⬝ᵥ (J s *ᵥ v.ofLp) := by rw [hK_w s]
          _ = (star v.ofLp ᵥ* (J s)ᴴ) ⬝ᵥ (J s *ᵥ v.ofLp) := by
              rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star v.ofLp ⬝ᵥ (J s)ᴴ *ᵥ (J s *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star v.ofLp ⬝ᵥ ((J s)ᴴ * J s) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
      have hR : star w ⬝ᵥ P *ᵥ w = star v.ofLp ⬝ᵥ A x *ᵥ v.ofLp := by
        calc star w ⬝ᵥ P *ᵥ w
            = star w ⬝ᵥ (Pᴴ * P) *ᵥ w := by rw [hP_herm.eq, hP_idem]
          _ = star w ⬝ᵥ Pᴴ *ᵥ (P *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
          _ = (star w ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ w) := Matrix.dotProduct_mulVec _ _ _
          _ = star (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star (Z *ᵥ v.ofLp) ⬝ᵥ (Z *ᵥ v.ofLp) := by rw [hZ_v]
          _ = (star v.ofLp ᵥ* Zᴴ) ⬝ᵥ (Z *ᵥ v.ofLp) := by
              rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star v.ofLp ⬝ᵥ Zᴴ *ᵥ (Z *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star v.ofLp ⬝ᵥ (Zᴴ * Z) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
          _ = star v.ofLp ⬝ᵥ A x *ᵥ v.ofLp := by rw [hZZ]
      exact hL.trans hR.symm
    refine ⟨P, K, hP_pos, hP_idem, hPAhat, hAhatP, hPZ, hKP, hKsum, fun ρ ↦ ?_⟩
    rw [hJ ρ]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hKZ s]
  choose P K hP_pos hP_idem hPAhat hAhatP hPZ hKP hKsum hΦ_eq using hfactor
  have hP_le_Ahat (x : Ω) : (A_hat x - P x).PosSemidef := by
    have hidem : (A_hat x - P x) * (A_hat x - P x) = A_hat x - P x := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hN.isSharpObservable.mul_self x,
        hAhatP x, hPAhat x, hP_idem x]; abel
    have hherm : (A_hat x - P x).IsHermitian :=
      (hN.isSharpObservable.isPOVM.isHermitian x).sub (hP_pos x).isHermitian
    have hM : (A_hat x - P x) * (A_hat x - P x) = (A_hat x - P x)ᴴ * (A_hat x - P x) := by
      rw [hherm.eq]
    rw [← hidem, hM]
    exact posSemidef_conjTranspose_mul_self (A_hat x - P x)
  let R : Matrix k k ℂ := 1 - ∑ x : Ω, P x
  have hR_pos : R.PosSemidef := by
    have hsum : R = ∑ x : Ω, (A_hat x - P x) := by
      rw [Finset.sum_sub_distrib, hN.isSharpObservable.isPOVM.sum_eq_one]
    rw [hsum]; exact posSemidef_sum _ fun x _ ↦ hP_le_Ahat x
  have hK_orth {x y : Ω} (hxy : x ≠ y) (s : n × m) : K x s * A_hat y = 0 := by
    calc K x s * A_hat y = (K x s * P x) * A_hat y := by rw [hKP x s]
      _ = (K x s * (P x * A_hat x)) * A_hat y := by rw [hPAhat x]
      _ = K x s * P x * (A_hat x * A_hat y) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hN.isSharpObservable.mul_eq_zero_of_ne hxy, Matrix.mul_zero]
  have hR_Z (y : Ω) : R * (A_hat y * V) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
    have hsum : ∑ x : Ω, P x * (A_hat y * V) = A_hat y * V := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have herase : ∑ x ∈ Finset.univ.erase y, P x * (A_hat y * V) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
        calc P x * (A_hat y * V) = (P x * A_hat x) * (A_hat y * V) := by rw [hPAhat x]
          _ = P x * (A_hat x * A_hat y) * V := by simp only [Matrix.mul_assoc]
          _ = 0 := by
            rw [hN.isSharpObservable.mul_eq_zero_of_ne hxy, Matrix.mul_zero, Matrix.zero_mul]
      rw [herase, add_zero, hPZ y]
    rw [hsum, sub_self]
  let Θ : Matrix k k ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun Y ↦ (∑ x : Ω, ∑ s : n × m, K x s * Y * (K x s)ᴴ) + (R * Y).trace • η
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.trace_add,
          add_smul]; abel
      map_smul' := fun c Y ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, Matrix.trace_smul,
          smul_add, smul_smul, RingHom.id_apply, smul_eq_mul] }
  have hΘ_cp : IsCPMap Θ := by
    let Θ_main : Matrix k k ℂ →ₗ[ℂ] Matrix m m ℂ :=
      ∑ x : Ω, ∑ s : n × m, krausConjLinearMap (K x s)
    let Θ_rem : Matrix k k ℂ →ₗ[ℂ] Matrix m m ℂ :=
      { toFun := fun Y ↦ (R * Y).trace • η
        map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
        map_smul' := fun c Y ↦ by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_assoc, RingHom.id_apply] }
    have hΘ_eq : Θ = Θ_main + Θ_rem := by
      ext Y i j
      simp [Θ, Θ_main, Θ_rem, LinearMap.sum_apply, Matrix.sum_apply]
    have hmain_cp : IsCPMap Θ_main :=
      isCPMap_sum Finset.univ _ fun x _ ↦
        isCPMap_sum Finset.univ _ fun s _ ↦ isCPMap_conj (K x s)
    have hrem_cp : IsCPMap Θ_rem := by
      rw [isCPMap_iff_choiMatrix_posSemidef]
      have hchoi : choiMatrix Θ_rem = Rᵀ ⊗ₖ η := by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp only [choiMatrix_apply, Θ_rem, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
          smul_eq_mul, kroneckerMap_apply, transpose_apply]
        have htr : (R * Matrix.single a b (1 : ℂ)).trace = R b a := by
          rw [Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Fintype.sum_eq_single b (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [hi.symm]), Fintype.sum_eq_single a (fun j hj ↦ by simp [hj.symm])]
          simp
        rw [htr]
      rw [hchoi]; exact hR_pos.transpose.kronecker hη.posSemidef
    rw [hΘ_eq]; exact hmain_cp.add hrem_cp
  have hΘ_tr : ∀ Y : Matrix k k ℂ, (Θ Y).trace = Y.trace := by
    intro Y
    change ((∑ x : Ω, ∑ s : n × m, K x s * Y * (K x s)ᴴ) + (R * Y).trace • η).trace = Y.trace
    rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, hη.trace, smul_eq_mul, mul_one]
    have hsum1 : ∑ x : Ω, (∑ s : n × m, K x s * Y * (K x s)ᴴ).trace =
        ∑ x : Ω, (P x * Y).trace := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.trace_sum]
      have hterm (s : n × m) : (K x s * Y * (K x s)ᴴ).trace = ((K x s)ᴴ * K x s * Y).trace := by
        rw [Matrix.mul_assoc (K x s) Y (K x s)ᴴ, Matrix.trace_mul_comm (K x s),
          Matrix.mul_assoc Y (K x s)ᴴ (K x s)]
        exact Matrix.trace_mul_comm Y ((K x s)ᴴ * K x s)
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hKsum x]
    rw [hsum1, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.trace_add, ← Matrix.add_mul]
    have h1 : (∑ x : Ω, P x) + R = 1 := by dsimp only [R]; abel
    rw [h1, Matrix.one_mul]
  refine ⟨Θ, isQuantumChannel_iff.mpr ⟨hΘ_cp, hΘ_tr⟩, fun y ↦ ?_⟩
  ext ρ i j
  simp only [LinearMap.comp_apply, naimarkParentInstrument_apply, Θ, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hrem_zero : (R * (A_hat y * V * ρ * Vᴴ * (A_hat y)ᴴ)).trace = 0 := by
    have h0 : R * (A_hat y * V * ρ * Vᴴ * (A_hat y)ᴴ) =
        (R * (A_hat y * V)) * (ρ * Vᴴ * (A_hat y)ᴴ) := by simp only [Matrix.mul_assoc]
    rw [h0, hR_Z y, Matrix.zero_mul, Matrix.trace_zero]
  have hmain_eq : ∑ x : Ω, ∑ s : n × m,
      K x s * (A_hat y * V * ρ * Vᴴ * (A_hat y)ᴴ) * (K x s)ᴴ = Φ y ρ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have herase : ∑ x ∈ Finset.univ.erase y, ∑ s : n × m,
        K x s * (A_hat y * V * ρ * Vᴴ * (A_hat y)ᴴ) * (K x s)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : K x s * A_hat y = 0 := hK_orth (Finset.mem_erase.mp hx).1 s
      calc K x s * (A_hat y * V * ρ * Vᴴ * (A_hat y)ᴴ) * (K x s)ᴴ
          = ((K x s * A_hat y) * V * ρ * Vᴴ * (A_hat y)ᴴ) * (K x s)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
          rw [h0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul]
    rw [herase, add_zero, hΦ_eq y ρ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconj : (K y s * (A_hat y * V))ᴴ = Vᴴ * (A_hat y)ᴴ * (K y s)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj]; simp only [Matrix.mul_assoc]
  rw [hmain_eq, hrem_zero, zero_mul, add_zero]

/-- **Parent-Channel Compatibility Theorem**: a linear map `Λ` into a nonempty output matrix
algebra is compatible with an observable `A` if and only if `Λ` is a post-processing of the
Naimark parent channel `naimarkParentChannel V A_hat` of any Naimark extension `(V, A_hat)` of
`A`. -/
theorem IsNaimarkExtension.isChannelObservableCompatible_iff_channelPreorder {Ω n k m : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    IsChannelObservableCompatible Λ A ↔ ChannelPreorder Λ (naimarkParentChannel V A_hat) := by
  refine ⟨fun hcomp ↦ ?_, fun hpre ↦ ?_⟩
  · obtain ⟨Φ, hΦ, rfl⟩ := hcomp
    obtain ⟨Θ, hΘ, hfac⟩ := hN.exists_quantumChannel_comp_naimarkParentInstrument hΦ
    refine channelPreorder_iff.mpr ⟨Θ, hΘ, ?_⟩
    ext X i j
    simp only [instrumentChannel_apply, LinearMap.comp_apply, naimarkParentChannel_apply,
      naimarkParentInstrument_apply, Matrix.sum_apply, map_sum, hfac]
  · obtain ⟨Θ, hΘ, rfl⟩ := channelPreorder_iff.mp hpre
    refine ⟨composeInstrument Θ (naimarkParentInstrument V A_hat),
      hN.isCompatibleInstrument_naimarkParentInstrument.composeInstrument hΘ, ?_⟩
    rw [instrumentChannel_composeInstrument]; rfl

/-- The set `compatibleChannelsOfObservable m A` of all quantum channels with nonempty codomain
`Matrix m m ℂ` compatible with `A` equals `{Λ | IsQuantumChannel Λ ∧ ChannelPreorder Λ Λ_A}` for
any Naimark parent channel `Λ_A = naimarkParentChannel V A_hat`. -/
theorem IsNaimarkExtension.compatibleChannelsOfObservable_eq {Ω n k m : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) :
    compatibleChannelsOfObservable m A =
      {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ |
        IsQuantumChannel Λ ∧ ChannelPreorder Λ (naimarkParentChannel V A_hat)} := by
  ext Λ
  rw [mem_compatibleChannelsOfObservable_iff]
  exact and_congr_right' hN.isChannelObservableCompatible_iff_channelPreorder

/-- Any two Naimark extensions `(V₁, A_hat₁)` and `(V₂, A_hat₂)` of an observable `A` on nonempty
dilation spaces `k₁, k₂` yield concatenation-equivalent parent channels. -/
theorem channelEquiv_naimarkParentChannel {Ω n k₁ k₂ : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Nonempty k₁] [Fintype k₂] [DecidableEq k₂]
    [Nonempty k₂] {A : Ω → Matrix n n ℂ}
    {V₁ : Matrix k₁ n ℂ} {A_hat₁ : Ω → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension A V₁ A_hat₁)
    {V₂ : Matrix k₂ n ℂ} {A_hat₂ : Ω → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension A V₂ A_hat₂) :
    ChannelEquiv (naimarkParentChannel V₁ A_hat₁) (naimarkParentChannel V₂ A_hat₂) := by
  have hcompat₁ : IsChannelObservableCompatible (naimarkParentChannel V₁ A_hat₁) A :=
    ⟨naimarkParentInstrument V₁ A_hat₁, hN₁.isCompatibleInstrument_naimarkParentInstrument, rfl⟩
  have hcompat₂ : IsChannelObservableCompatible (naimarkParentChannel V₂ A_hat₂) A :=
    ⟨naimarkParentInstrument V₂ A_hat₂, hN₂.isCompatibleInstrument_naimarkParentInstrument, rfl⟩
  exact channelEquiv_iff.mpr
    ⟨hN₂.isChannelObservableCompatible_iff_channelPreorder.mp hcompat₁,
      hN₁.isChannelObservableCompatible_iff_channelPreorder.mp hcompat₂⟩

end QuantumInformation

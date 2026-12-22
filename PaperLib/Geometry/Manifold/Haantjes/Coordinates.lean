module

public import PaperLib.Geometry.Manifold.Haantjes.Algebra
public import PaperLib.Geometry.Manifold.Haantjes.Diagonal
public import PaperLib.Geometry.Manifold.Haantjes.Torsion
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Spectral Involutivity, Frobenius Block-Diagonalization, and Haantjes Coordinates

This module formalizes generalized eigen-distributions of Haantjes operators, their involutivity
and local smoothness under spectral decompositions, coordinate and block-diagonalization
predicates (Haantjes, diagonal, and Darboux–Haantjes coordinates), the Frobenius
block-diagonalization theorem, both parts of the simultaneous block-diagonalization theorem
(`th:HJ`, `eq:Va`, `eq:TVa`), and the canonical phase-space Darboux–Haantjes coordinate witness
under standard Lean axioms.

## Source correspondence

* Tempesta, P. and Tondo, G. (2021), "Haantjes algebras and diagonalization", *Journal of
  Geometry and Physics* **160**, 103968: Section 2.4, Proposition 2 (`th:HJ`), `eq:Va`, `eq:TVa`.
* Tempesta, P. and Tondo, G. (2022), *Annali di Matematica Pura ed Applicata* **201**, 57–90:
  Darboux–Haantjes coordinates for symplectic-Haantjes manifolds.

## References

* Ondřej Kubů, Piergiulio Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and
  Gravitation*, arXiv:2509.19950 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set Topology
open TauCeti (IsContMDiffDistribution IsDistributionFrameOn IsInvolutiveDistribution
  IsInvolutiveDistributionOn SmoothTwoForm)
open scoped ContDiff

namespace Haantjes

section GeneralizedEigenDistributions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Generalized eigen-distribution `ker ((K x - lam x • id) ^ ρ)` of an operator field `K`. -/
def generalizedEigenDist (K : OperatorField I M) (lam : C^∞⟮I, M; ℝ⟯) (ρ : ℕ) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker
    (((K x).toLinearMap - lam x • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ)

theorem generalizedEigenDist_def (K : OperatorField I M) (lam : C^∞⟮I, M; ℝ⟯) (ρ : ℕ) (x : M) :
    generalizedEigenDist K lam ρ x = LinearMap.ker (((K x).toLinearMap -
      lam x • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ) := by rfl

@[simp]
theorem mem_generalizedEigenDist (K : OperatorField I M) (lam : C^∞⟮I, M; ℝ⟯) (ρ : ℕ) (x : M)
    (v : TangentSpace I x) : v ∈ generalizedEigenDist K lam ρ x ↔ (((K x).toLinearMap -
      lam x • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ) v = 0 := by
  rw [generalizedEigenDist_def, LinearMap.mem_ker]

/-- Identification of `((K - scalarOperator lam) ^ ρ) x` with `((K x) - lam x • id) ^ ρ`. -/
theorem pow_sub_scalarOperator_apply_toLinearMap (K : OperatorField I M) (lam : C^∞⟮I, M; ℝ⟯)
    (ρ : ℕ) (x : M) : (((K - scalarOperator lam) ^ ρ) x).toLinearMap =
      ((K x).toLinearMap - lam x • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ := by
  induction ρ with
  | zero => rw [pow_zero, pow_zero, OperatorField.one_apply]; rfl
  | succ ρ ih =>
    rw [pow_succ, OperatorField.mul_apply, ContinuousLinearMap.toLinearMap_comp, ih, pow_succ,
      Module.End.mul_eq_comp, OperatorField.sub_apply, scalarOperator_apply]; rfl

/-- Applying `(K - scalarOperator lam) ^ ρ` to `X` vanishes at `x` iff `X x ∈ D x`. -/
theorem applyVectorField_pow_eq_zero_iff_mem_generalizedEigenDist (K : OperatorField I M)
    (lam : C^∞⟮I, M; ℝ⟯) (ρ : ℕ) (X : VectorField I M) (x : M) :
    ((K - scalarOperator lam) ^ ρ).applyVectorField X x = 0 ↔
      X x ∈ generalizedEigenDist K lam ρ x := by
  rw [OperatorField.applyVectorField_apply, mem_generalizedEigenDist]
  exact (congrArg (fun f : Module.End ℝ (TangentSpace I x) ↦ f (X x))
    (pow_sub_scalarOperator_apply_toLinearMap K lam ρ x)) ▸ Iff.rfl

/-- If `L x` commutes with `K x`, then `L x` preserves every generalized eigenspace of `K`. -/
theorem map_generalizedEigenDist_le_of_commuteAt {K L : OperatorField I M} (lam : C^∞⟮I, M; ℝ⟯)
    (ρ : ℕ) {x : M} (hcomm : Commute (L x) (K x)) :
    (generalizedEigenDist K lam ρ x).map (L x).toLinearMap ≤
      generalizedEigenDist K lam ρ x := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_generalizedEigenDist] at hv; rw [mem_generalizedEigenDist]
  have h1 : Commute (L x).toLinearMap
      ((K x).toLinearMap - lam x • LinearMap.id : Module.End ℝ (TangentSpace I x)) := by
    rw [Commute, SemiconjBy]; ext w; have hc := DFunLike.congr_fun hcomm.eq w
    change L x (K x w) = K x (L x w) at hc
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hc]
  simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hv,
    map_zero] using (LinearMap.congr_fun (h1.pow_right ρ).eq v).symm

/-- Global commuting invariance: if `L` commutes with `K`, `L x` preserves `D x` at all `x`. -/
theorem map_generalizedEigenDist_le_of_commute {K L : OperatorField I M} (lam : C^∞⟮I, M; ℝ⟯)
    (ρ : ℕ) (hcomm : Commute L K) (x : M) :
    (generalizedEigenDist K lam ρ x).map (L x).toLinearMap ≤ generalizedEigenDist K lam ρ x :=
  map_generalizedEigenDist_le_of_commuteAt lam ρ <| by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← OperatorField.mul_apply, ← OperatorField.mul_apply, hcomm.eq]

/-- Pointwise membership form of commuting invariance for generalized eigen-distributions. -/
theorem apply_mem_generalizedEigenDist_of_commute {K L : OperatorField I M} (lam : C^∞⟮I, M; ℝ⟯)
    (ρ : ℕ) (hcomm : Commute L K) {x : M} {v : TangentSpace I x}
    (hv : v ∈ generalizedEigenDist K lam ρ x) : L x v ∈ generalizedEigenDist K lam ρ x :=
  map_generalizedEigenDist_le_of_commute lam ρ hcomm x ⟨v, hv, rfl⟩

private theorem commute_sub_scalar_end {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (a b : ℝ) : Commute (T - a • LinearMap.id) (T - b • LinearMap.id) := by
  rw [Commute, SemiconjBy]; ext w; simp [Module.End.mul_eq_comp, smul_sub, smul_comm a b w]; abel

private theorem inj_sub_smul_pow_on_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) {μ ν : ℝ} (hμν : μ ≠ ν) {p q : ℕ} {v : V}
    (hp : ((T - μ • LinearMap.id : Module.End ℝ V) ^ p) v = 0)
    (hq : ((T - ν • LinearMap.id : Module.End ℝ V) ^ q) v = 0) : v = 0 := by
  have h1 : ∀ {k : ℕ} {w : V}, ((T - μ • LinearMap.id : Module.End ℝ V) ^ k) w = 0 →
      (T - ν • LinearMap.id : Module.End ℝ V) w = 0 → w = 0 := by
    intro k; induction k with
    | zero => exact fun hw _ ↦ by simpa using hw
    | succ k ih =>
      intro w hkw hnw
      have hμw : (T - μ • LinearMap.id : Module.End ℝ V) w = (ν - μ) • w := by
        have hTw : T w = ν • w := by simpa using sub_eq_zero.mp hnw
        change T w - μ • w = (ν - μ) • w; rw [hTw, sub_smul]
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, hμw, map_smul,
        smul_eq_zero] at hkw
      exact hkw.elim (fun h ↦ absurd (sub_eq_zero.mp h).symm hμν) (fun h ↦ ih h hnw)
  induction q generalizing v with
  | zero => simpa using hq
  | succ q ih =>
    have hc := LinearMap.congr_fun ((commute_sub_scalar_end T ν μ).symm.pow_left p).eq v
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, hp, map_zero] at hc
    exact h1 hp (ih hc (by simpa [pow_succ, Module.End.mul_eq_comp] using hq))

private theorem iSup_decomp_exists {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] {D : ι → Submodule ℝ V} (hTop : (⨆ i, D i) = ⊤) (v : V) :
    ∃ f : ι → V, (∀ i, f i ∈ D i) ∧ v = ∑ i, f i := by
  classical
  obtain ⟨g, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp D v).mp (hTop ▸ trivial)
  exact ⟨fun i ↦ g i, fun i ↦ (g i).property, by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [DFinsupp.notMem_support_iff.mp hi]⟩

private theorem iSupIndep_sum_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] {D : ι → Submodule ℝ V} (hIndep : iSupIndep D) {g : ι → V}
    (hg : ∀ i, g i ∈ D i) (hsum : ∑ i, g i = 0) (i : ι) : g i = 0 := by
  classical
  have heq : g i = - ∑ j ∈ Finset.univ.erase i, g j := eq_neg_of_add_eq_zero_left
    ((Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)).trans hsum)
  exact (Submodule.disjoint_def.mp (iSupIndep_def.mp hIndep i)) (g i) (hg i)
    (heq ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hg j))))

private theorem mem_sup_of_pow_mul_pow_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) {ι : Type*} [Finite ι] {lam : ι → ℝ}
    (hlam : ∀ i j, i ≠ j → lam i ≠ lam j) (ρ : ι → ℕ)
    (hIndep : iSupIndep (fun k ↦ LinearMap.ker ((T - lam k • LinearMap.id) ^ ρ k)))
    (hTop : (⨆ k, LinearMap.ker ((T - lam k • LinearMap.id) ^ ρ k)) = ⊤) {i j : ι} {p q : ℕ}
    {w : V} (hw : ((((T - lam i • LinearMap.id : Module.End ℝ V) ^ p) *
      ((T - lam j • LinearMap.id : Module.End ℝ V) ^ q))) w = 0) :
    w ∈ LinearMap.ker ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) ⊔
      LinearMap.ker ((T - lam j • LinearMap.id : Module.End ℝ V) ^ ρ j) := by
  classical
  let _ := Fintype.ofFinite ι
  let D := fun k ↦ LinearMap.ker ((T - lam k • LinearMap.id : Module.End ℝ V) ^ ρ k)
  have hca : ∀ (k : ι) (a : ℝ) (r : ℕ) {z : V}, z ∈ D k →
      ((T - a • LinearMap.id : Module.End ℝ V) ^ r) z ∈ D k := fun k a r z hz ↦ by
    have hc := LinearMap.congr_fun
      (((commute_sub_scalar_end T a (lam k)).pow_left r).pow_right (ρ k)).symm.eq z
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hc
    rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.mp hz, map_zero]
  obtain ⟨f, hf, rfl⟩ := iSup_decomp_exists hTop w
  have hP0 := iSupIndep_sum_eq_zero hIndep (fun k ↦ hca k (lam i) p (hca k (lam j) q (hf k)))
    (by simp only [← mul_apply_eq_comp, ← map_sum]; exact hw)
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; exact Submodule.mem_sup_left (hf k)
  · by_cases hkj : k = j
    · subst hkj; exact Submodule.mem_sup_right (hf k)
    · rw [inj_sub_smul_pow_on_ker T (hlam j k (Ne.symm hkj))
        (inj_sub_smul_pow_on_ker T (hlam i k (Ne.symm hki)) (hP0 k) (hca k (lam j) q (hf k)))
        (hf k)]; exact Submodule.zero_mem _

private theorem iSup_eq_of_le_of_iSupIndep {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Finite ι] {A B : ι → Submodule ℝ V} (hle : ∀ i, A i ≤ B i)
    (hTop : (⨆ i, A i) = ⊤) (hIndep : iSupIndep B) (i : ι) : A i = B i := by
  classical
  let _ := Fintype.ofFinite ι; refine le_antisymm (hle i) fun x hx ↦ ?_
  obtain ⟨f, hf, hxf⟩ := iSup_decomp_exists hTop x
  have heq : x - f i = ∑ k ∈ Finset.univ.erase i, f k := by
    rw [hxf, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), add_sub_cancel_left]
  have hne : x - f i ∈ ⨆ (k) (_ : k ≠ i), B k := heq ▸ Submodule.sum_mem _ fun k hk ↦
    Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hk).1
      (hle k (hf k)))
  rw [sub_eq_zero.mp ((Submodule.disjoint_def.mp (iSupIndep_def.mp hIndep i)) _
    ((B i).sub_mem hx (hle i (hf i))) hne)]; exact hf i

private theorem eq_zero_of_forall_mem_iSup_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Finite ι] {D : ι → Submodule ℝ V} (hIndep : iSupIndep D)
    (hTop : (⨆ i, D i) = ⊤) {v : V} (hv : ∀ i, v ∈ ⨆ (j) (_ : j ≠ i), D j) : v = 0 := by
  classical
  let _ := Fintype.ofFinite ι; obtain ⟨f, hf, rfl⟩ := iSup_decomp_exists hTop v
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have heq : f i = (∑ j, f j) - ∑ j ∈ Finset.univ.erase i, f j := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), add_sub_cancel_right]
  have hfi : f i ∈ ⨆ (j) (_ : j ≠ i), D j := heq ▸ Submodule.sub_mem _ (hv i)
    (Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hf j)))
  exact (Submodule.disjoint_def.mp (iSupIndep_def.mp hIndep i)) (f i) (hf i) hfi

end GeneralizedEigenDistributions

section SpectralInvolutivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Restrict a tangent distribution on `M` to an open subset `U : TopologicalSpace.Opens M`. -/
def restrictDist (U : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) : Submodule ℝ (TangentSpace I x) :=
  (D x.val).comap (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem restrictDist_def (U : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) : restrictDist U D x =
      (D x.val).comap (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap := by rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem mem_restrictDist (U : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) (v : TangentSpace I x) :
    v ∈ restrictDist U D x ↔ TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v ∈ D x.val := by
  rw [restrictDist_def, Submodule.mem_comap]; rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem restrictDist_iSup {ι : Sort*} (U : TopologicalSpace.Opens M)
    (D : ι → Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) :
    restrictDist U (fun y ↦ ⨆ i, D i y) x = ⨆ i, restrictDist U (D i) x := by
  ext v; let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
  have h1 : ∀ S : Submodule ℝ (TangentSpace I x.val),
      S.comap e.toLinearMap = S.map e.symm.toLinearMap := fun S ↦ by ext w; simp
  change v ∈ (⨆ i, D i x.val).comap e.toLinearMap ↔ v ∈ ⨆ i, (D i x.val).comap e.toLinearMap
  simp_rw [h1, Submodule.map_iSup]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem map_tangentSpaceOpenEquiv_restrictDist (U : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) :
    (restrictDist U D x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap =
      D x.val := (restrictDist_def U D x).symm ▸ Submodule.map_comap_eq_of_surjective
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).surjective (D x.val)

omit [FiniteDimensional ℝ E] in
private theorem apply_pow_eq_zero_of_mem {K : OperatorField I M} {lam : C^∞⟮I, M; ℝ⟯}
    {ρ : ℕ} {x : M} {v : TangentSpace I x} (hv : v ∈ generalizedEigenDist K lam ρ x) :
    ((K - scalarOperator lam) ^ ρ) x v = 0 :=
  (congrArg (fun g : Module.End ℝ (TangentSpace I x) ↦ g v)
    (pow_sub_scalarOperator_apply_toLinearMap K lam ρ x)) ▸
      (mem_generalizedEigenDist K lam ρ x v).mp hv

omit [FiniteDimensional ℝ E] in
private theorem mem_of_commute_apply {K f : OperatorField I M} {lam : C^∞⟮I, M; ℝ⟯} {ρ : ℕ}
    (hcomm : Commute f ((K - scalarOperator lam) ^ ρ)) {x : M} {v : TangentSpace I x}
    (hv : v ∈ generalizedEigenDist K lam ρ x) : f x v ∈ generalizedEigenDist K lam ρ x := by
  have hc := congrArg (fun T : OperatorField I M ↦ T x v) hcomm.eq
  simp only [OperatorField.mul_apply, ContinuousLinearMap.comp_apply,
    apply_pow_eq_zero_of_mem hv, map_zero] at hc
  exact (mem_generalizedEigenDist K lam ρ x _).mpr <|
    (congrArg (fun g : Module.End ℝ (TangentSpace I x) ↦ g (f x v))
      (pow_sub_scalarOperator_apply_toLinearMap K lam ρ x)).symm.trans hc.symm

private theorem clm_isInvertible_of_injective {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (T : V →L[ℝ] W) (hT : Function.Injective T)
    (hfin : Module.finrank ℝ V = Module.finrank ℝ W) : T.IsInvertible := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap hT hfin).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x ↦
      LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq T.toLinearMap hT hfin) x⟩

omit [FiniteDimensional ℝ E] in
private theorem eventually_linearIndependent_of_at {α : Type*} [Finite α]
    (X : α → VectorField I M) {x₀ : M} (hli : LinearIndependent ℝ (fun p ↦ X p x₀)) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∀ y ∈ W, LinearIndependent ℝ (fun p ↦ X p y) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let Y : M → α → E := fun y p ↦ (e ⟨y, X p y⟩).2
  have hY : ContinuousOn Y e.baseSet := continuousOn_pi.mpr fun p ↦
    continuous_snd.comp_continuousOn (e.continuousOn.comp
      (X p).contMDiff.continuous.continuousOn fun y hy ↦ e.mem_source.mpr hy)
  have hY0 : LinearIndependent ℝ (Y x₀) := by
    have heq : Y x₀ = (e.continuousLinearEquivAt ℝ x₀ hxe) ∘ (fun p ↦ X p x₀) :=
      funext fun p ↦ (congrFun (e.continuousLinearEquivAt_apply ℝ x₀ hxe) (X p x₀)).symm
    exact heq ▸ hli.map' (e.continuousLinearEquivAt ℝ x₀ hxe).toLinearMap (LinearEquiv.ker _)
  refine ⟨e.baseSet ∩ Y ⁻¹' {f | LinearIndependent ℝ f},
    hY.isOpen_inter_preimage e.open_baseSet isOpen_setOfPred_linearIndependent,
    ⟨hxe, hY0⟩, fun y hy ↦ ?_⟩
  exact LinearIndependent.of_comp (e.continuousLinearEquivAt ℝ y hy.1).toLinearMap <| by
    have h : (e.continuousLinearEquivAt ℝ y hy.1) ∘ (fun p ↦ X p y) = Y y :=
      funext fun p ↦ congrFun (e.continuousLinearEquivAt_apply ℝ y hy.1) (X p y)
    exact h ▸ hy.2

private theorem exists_spectralProjOp [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ P_op : ι → OperatorField I M,
      (∀ i, ∀ y ∈ U, ∀ v : TangentSpace I y,
        P_op i y v ∈ generalizedEigenDist K (lam i) (ρ i) y) ∧
      (∀ i, ∀ v ∈ generalizedEigenDist K (lam i) (ρ i) x₀, P_op i x₀ v = v) := by
  classical
  let _ := Fintype.ofFinite ι; let D := fun i x ↦ generalizedEigenDist K (lam i) (ρ i) x
  let f : ι → OperatorField I M := fun i ↦ (K - scalarOperator (lam i)) ^ ρ i
  have hf_comm : ∀ i j, Commute (f i) (f j) := fun i j ↦
    ((((Commute.refl K).sub_right (commute_scalarOperator (lam j) K).symm).sub_left
      (commute_scalarOperator (lam i) _)).pow_left _).pow_right _
  have hP_comm : ∀ (s : Finset ι) (k : ι),
      Commute (s.noncommProd f fun a _ b _ _ ↦ hf_comm a b) (f k) := fun s k ↦
    Finset.noncommProd_induction s f _ (fun T ↦ Commute T (f k))
      (fun _ _ h1 h2 ↦ h1.mul_left h2) (Commute.one_left _) (fun j _ ↦ hf_comm j k)
  have hA_kill : ∀ (s : Finset ι) (hcs : (s : Set ι).Pairwise (Function.onFun Commute f))
      {k : ι}, k ∈ s → ∀ x, ∀ {v : TangentSpace I x}, v ∈ D k x →
      (s.noncommProd f hcs) x v = 0 := by
    intro s hcs k hk x v hv; induction s using Finset.induction_on with
    | empty => exact absurd hk (Finset.notMem_empty k)
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a f hcs ha, OperatorField.mul_apply,
        ContinuousLinearMap.comp_apply]
      rcases Finset.mem_insert.mp hk with rfl | hks
      · have hc0 := congrArg (fun T : OperatorField I M ↦ T x v) (hP_comm s k).symm.eq
        simp only [OperatorField.mul_apply, ContinuousLinearMap.comp_apply] at hc0
        rw [hc0, apply_pow_eq_zero_of_mem hv, map_zero]
      · rw [ih (hcs.mono (Finset.subset_insert a s)) hks, map_zero]
  have hA_inj : ∀ (y) (_ : y ∈ U) {k : ι} (s : Finset ι)
      (hcs : (s : Set ι).Pairwise (Function.onFun Commute f)),
      (∀ j ∈ s, j ≠ k) → ∀ z ∈ D k y, (s.noncommProd f hcs) y z = 0 → z = 0 := by
    intro y hy k s hcs hne z hz hsz; induction s using Finset.induction_on generalizing z with
    | empty => simpa [Finset.noncommProd_empty, OperatorField.one_apply] using hsz
    | insert a s ha ihs =>
      rw [Finset.noncommProd_insert_of_notMem s a f hcs ha, OperatorField.mul_apply,
        ContinuousLinearMap.comp_apply] at hsz
      have hpa : (((K y).toLinearMap - lam a y • LinearMap.id :
          Module.End ℝ (TangentSpace I y)) ^ ρ a)
          ((s.noncommProd f (hcs.mono (Finset.subset_insert a s))) y z) = 0 :=
        (congrArg (fun T : Module.End ℝ (TangentSpace I y) ↦ T _)
          (pow_sub_scalarOperator_apply_toLinearMap K (lam a) (ρ a) y)).symm.trans hsz
      exact ihs (hcs.mono (Finset.subset_insert a s))
        (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj)) z hz (inj_sub_smul_pow_on_ker
          (K y).toLinearMap (hDistinct a k (hne a (Finset.mem_insert_self a s)) y hy) hpa
          ((mem_generalizedEigenDist K (lam k) (ρ k) y _).mp (mem_of_commute_apply
            (hP_comm s k) hz)))
  let A : ι → OperatorField I M := fun i ↦
    (Finset.univ.erase i).noncommProd f fun a _ b _ _ ↦ hf_comm a b
  let S : ι → OperatorField I M := fun i ↦ A i + f i
  have hS_inj : ∀ i, ∀ y ∈ U, Function.Injective (S i y) := by
    intro i y hy u v huv; rw [← sub_eq_zero]
    obtain ⟨g, hg, hwg⟩ := iSup_decomp_exists (hTop y hy) (u - v)
    have hSk0 := iSupIndep_sum_eq_zero (hIndep y hy) (fun k ↦ by
      change A i y (g k) + f i y (g k) ∈ D k y
      exact (D k y).add_mem (mem_of_commute_apply (hP_comm _ k) (hg k))
        (mem_of_commute_apply (hf_comm i k) (hg k))) (by
      change ∑ k, (S i y) (g k) = 0; rw [← map_sum, ← hwg, map_sub, huv, sub_self])
    rw [hwg]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hSk0 k; change A i y (g k) + f i y (g k) = 0 at hk
    by_cases hki : k = i
    · subst hki; rw [apply_pow_eq_zero_of_mem (hg k), add_zero] at hk
      exact hA_inj y hy _ _ (fun j hj ↦ (Finset.mem_erase.mp hj).1) _ (hg k) hk
    · have hAk0 : A i y (g k) = 0 := hA_kill (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) y (hg k)
      rw [hAk0, zero_add] at hk
      exact inj_sub_smul_pow_on_ker (K y).toLinearMap (hDistinct i k (Ne.symm hki) y hy)
        ((congrArg (fun T : Module.End ℝ (TangentSpace I y) ↦ T (g k))
          (pow_sub_scalarOperator_apply_toLinearMap K (lam i) (ρ i) y)).symm.trans hk)
        ((mem_generalizedEigenDist K (lam k) (ρ k) y (g k)).mp (hg k))
  have hS_inv : ∀ i, ∀ y ∈ U, (S i y).IsInvertible := fun i y hy ↦
    clm_isInvertible_of_injective (V := E) (W := E) (S i y) (hS_inj i y hy) rfl
  let Q : ι → Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun i y ↦
    (S i y).inverse.comp (A i y)
  have hQ_smooth : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (Q i y)) U := fun i y hy ↦
    ((ContMDiffAt.clm_bundle_inverse ((S i).toSection.contMDiff y)
      (hS_inv i y hy)).clm_bundle_comp ((A i).toSection.contMDiff y)).contMDiffWithinAt
  obtain ⟨ρ₀, -, hρ₀⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU.mem_nhds hx₀)
  refine ⟨fun i ↦ ⟨⟨(ρ₀ : M → ℝ) • Q i,
      ρ₀.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ₀ (hQ_smooth i)⟩⟩,
    fun i y hy v ↦ (D i y).smul_mem _ ?_, fun i v hv ↦ ?_⟩
  · obtain ⟨g, hg, hvg⟩ := iSup_decomp_exists (hTop y hy) v
    have hA_eq : A i y v = S i y (g i) := by
      rw [hvg, map_sum, Finset.sum_eq_single i]
      · change A i y (g i) = A i y (g i) + f i y (g i)
        rw [apply_pow_eq_zero_of_mem (hg i), add_zero]
      · intro k _ hki; exact hA_kill (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) y (hg k)
      · intro h; exact absurd (Finset.mem_univ i) h
    change (S i y).inverse (A i y v) ∈ D i y
    rw [hA_eq, (hS_inv i y hy).inverse_apply_self (g i)]; exact hg i
  · change (ρ₀ : M → ℝ) x₀ • ((S i x₀).inverse (A i x₀ v)) = v
    rw [ρ₀.eventuallyEq_one.self_of_nhds, Pi.one_apply, one_smul]
    have hSA : S i x₀ v = A i x₀ v := by
      change A i x₀ v + f i x₀ v = _; rw [apply_pow_eq_zero_of_mem hv, add_zero]
    rw [← hSA]; exact (hS_inv i x₀ hx₀).inverse_apply_self v

private theorem exists_spectralFrame_nhds [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (W : Set M) (_ : IsOpen W) (_ : x₀ ∈ W) (_ : W ⊆ U) (r : ι → ℕ)
      (X : (i : ι) → Fin (r i) → VectorField I M),
      (∀ i k, ∀ y ∈ U, X i k y ∈ generalizedEigenDist K (lam i) (ρ i) y) ∧
      ∀ (J : Set ι) (y : M), y ∈ W →
        LinearIndependent ℝ (fun p : (i : {i : ι // i ∈ J}) × Fin (r i.val) ↦ X p.1.val p.2 y) ∧
        Submodule.span ℝ (Set.range (fun p : (i : {i : ι // i ∈ J}) × Fin (r i.val) ↦
          X p.1.val p.2 y)) = ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) y := by
  classical
  let _ := Fintype.ofFinite ι; let D := fun i x ↦ generalizedEigenDist K (lam i) (ρ i) x
  obtain ⟨P_op, hP_mem, hP_x0⟩ := exists_spectralProjOp hU hDistinct ρ hIndep hTop hx₀
  let r : ι → ℕ := fun i ↦ Module.finrank ℝ (D i x₀)
  let b : (i : ι) → Module.Basis (Fin (r i)) ℝ (D i x₀) := fun i ↦ Module.finBasis ℝ (D i x₀)
  choose s hs_diff hsx₀ using fun i (k : Fin (r i)) ↦
    FiberBundle.exists_contMDiff_section_eq I E ∞ (b i k : TangentSpace I x₀)
  let X : (i : ι) → Fin (r i) → VectorField I M := fun i k ↦
    (P_op i).applyVectorField ⟨s i k, hs_diff i k⟩
  have hX_mem : ∀ i k, ∀ y ∈ U, X i k y ∈ D i y := fun i k y hy ↦ by
    rw [OperatorField.applyVectorField_apply]; exact hP_mem i y hy (s i k y)
  have hX_x0 : ∀ i k, X i k x₀ = (b i k : TangentSpace I x₀) := fun i k ↦ by
    rw [OperatorField.applyVectorField_apply]; dsimp; rw [hsx₀ i k]
    exact hP_x0 i _ (b i k).property
  let idx := Σ i : ι, Fin (r i)
  have hli0 : LinearIndependent ℝ (fun p : idx ↦ X p.1 p.2 x₀) := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have hsum_i : ∑ i : ι, (∑ k : Fin (r i), c ⟨i, k⟩ • (b i k : TangentSpace I x₀)) = 0 := by
      rw [← Fintype.sum_sigma (f := fun q : idx ↦ c q • (b q.1 q.2 : TangentSpace I x₀))]
      exact Eq.trans (Finset.sum_congr rfl fun q _ ↦ by rw [hX_x0 q.1 q.2]) hc
    have hi0 := iSupIndep_sum_eq_zero (hIndep x₀ hx₀)
      (fun i ↦ Submodule.sum_mem _ fun k _ ↦ (D i x₀).smul_mem _ (b i k).property) hsum_i p.1
    exact (Fintype.linearIndependent_iff.mp (b p.1).linearIndependent) _
      (Subtype.ext <| by simpa using hi0) p.2
  obtain ⟨W₀, hW₀_open, hx₀W₀, hW₀_li⟩ :=
    eventually_linearIndependent_of_at (fun p : idx ↦ X p.1 p.2) hli0
  refine ⟨W₀ ∩ U, hW₀_open.inter hU, ⟨hx₀W₀, hx₀⟩, Set.inter_subset_right, r, X, hX_mem,
    fun J y hy ↦ ?_⟩
  have hlin_all := hW₀_li y hy.1
  have hlin_J : LinearIndependent ℝ
      (fun p : (i : {i : ι // i ∈ J}) × Fin (r i.val) ↦ X p.1.val p.2 y) :=
    hlin_all.comp (fun (p : (i : {i : ι // i ∈ J}) × Fin (r i.val)) ↦ ⟨p.1.val, p.2⟩) <| by
      rintro ⟨⟨i₁, _⟩, k₁⟩ ⟨⟨i₂, _⟩, k₂⟩ heq; dsimp only at heq
      injection heq with h1 h2; subst h1; congr 1; exact eq_of_heq h2
  refine ⟨hlin_J, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨⟨⟨i, hi⟩, k⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hX_mem i k y hy.2))
  · have hdim_eq : ∀ z ∈ U, ∑ i, Module.finrank ℝ (D i z) = Module.finrank ℝ E := fun z hz ↦
      (TauCeti.finrank_eq_sum_finrank_of_isInternal
        ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (D · z)).mpr
          ⟨hIndep z hz, hTop z hz⟩)).symm
    have hr_eq : ∀ i, Module.finrank ℝ (D i y) = r i := by
      have hle : ∀ i, r i ≤ Module.finrank ℝ (D i y) := fun i ↦ by
        have hli : LinearIndependent ℝ (fun k : Fin (r i) ↦
            (⟨X i k y, hX_mem i k y hy.2⟩ : D i y)) :=
          LinearIndependent.of_comp (D i y).subtype (hlin_all.comp (fun k : Fin (r i) ↦ ⟨i, k⟩)
            fun k₁ k₂ h ↦ eq_of_heq (Sigma.mk.inj h).2)
        simpa using hli.fintype_card_le_finrank
      have hsum_eq : ∑ i, Module.finrank ℝ (D i y) = ∑ i, r i :=
        (hdim_eq y hy.2).trans (hdim_eq x₀ hx₀).symm
      intro i; exact Nat.le_antisymm (le_of_not_gt fun hgt ↦ by
        have hlt := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hgt⟩
        omega) (hle i)
    rw [finrank_span_eq_card hlin_J, Fintype.card_sigma]
    have hDJ : iSupIndep (fun i : {i : ι // i ∈ J} ↦ D i.val y) :=
      (hIndep y hy.2).comp (Subtype.coe_injective : Function.Injective Subtype.val)
    have hsub : (⨆ i ∈ J, D i y) = ⨆ i : {i : ι // i ∈ J}, D i.val y := by simp [iSup_subtype]
    rw [hsub, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hDJ]
    exact Finset.sum_congr rfl fun i _ ↦ (Fintype.card_fin _).trans (hr_eq i.val).symm

/-- Every partial direct sum `⨆ i ∈ J, D i x` of a Haantjes operator `K` on `U` is involutive. -/
theorem isInvolutiveDistributionOn_iSup_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U)
    {ι : Type*} [Finite ι] {lam : ι → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x) (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (J : Set ι) :
    IsInvolutiveDistributionOn I (fun x ↦ ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) x) U := by
  classical
  let _ := Fintype.ofFinite ι
  let D := fun i x ↦ generalizedEigenDist K (lam i) (ρ i) x; let DJ := fun x ↦ ⨆ i ∈ J, D i x
  rw [TauCeti.isInvolutiveDistributionOn_iff]; intro O hO hOU V W hV hW hVD hWD x hxO
  have hxU : x ∈ U := hOU hxO
  obtain ⟨W₀, hW₀, hxW₀, _, r, X, hX_mem, hFrame⟩ :=
    exists_spectralFrame_nhds hU hDistinct ρ hIndep hTop hxU
  let idx := (i : {i : ι // i ∈ J}) × Fin (r i.val)
  let XJ : idx → Π y : M, TangentSpace I y := fun p y ↦ X p.1.val p.2 y
  have hXJ_frame : IsDistributionFrameOn I ∞ DJ XJ W₀ :=
    ⟨fun p ↦ (X p.1.val p.2).contMDiff.contMDiffOn, fun hy ↦ (hFrame J _ hy).1,
      fun hy ↦ (hFrame J _ hy).2⟩
  obtain ⟨a, ha_diff, ha_eq⟩ := hXJ_frame.exists_mdifferentiableAt_coeff (by simp)
    (hW₀.mem_nhds hxW₀) (hV.mdifferentiableAt (hO.mem_nhds hxO))
    (Filter.Eventually.mono (hO.mem_nhds hxO) hVD)
  obtain ⟨b, hb_diff, hb_eq⟩ := hXJ_frame.exists_mdifferentiableAt_coeff (by simp)
    (hW₀.mem_nhds hxW₀) (hW.mdifferentiableAt (hO.mem_nhds hxO))
    (Filter.Eventually.mono (hO.mem_nhds hxO) hWD)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsum_mem : _root_.VectorField.mlieBracket I (∑ p : idx, a p • XJ p)
      (∑ q : idx, b q • XJ q) x ∈ DJ x := by
    refine TauCeti.mlieBracket_sum_smul_mem
      (fun p _ ↦ (X p.1.val p.2).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (fun p _ ↦ Submodule.mem_iSup_of_mem p.1.val
        (Submodule.mem_iSup_of_mem p.1.property (hX_mem p.1.val p.2 x hxU)))
      (fun p _ q _ ↦ ?_) (fun p _ ↦ ha_diff p) (fun q _ ↦ hb_diff q)
    have hbr := pow_bracket_eq_zero_of_isHaantjesOperatorOn hU hK (lam p.1.val) (lam q.1.val)
      (p := ρ p.1.val) (q := ρ q.1.val)
      (fun y hy ↦ (applyVectorField_pow_eq_zero_iff_mem_generalizedEigenDist K _ _ _ _).mpr
        (hX_mem p.1.val p.2 y hy))
      (fun y hy ↦ (applyVectorField_pow_eq_zero_iff_mem_generalizedEigenDist K _ _ _ _).mpr
        (hX_mem q.1.val q.2 y hy)) x hxU
    rw [OperatorField.applyVectorField_apply, OperatorField.mul_apply,
      ContinuousLinearMap.comp_apply] at hbr
    have hbr' : ((((K x).toLinearMap - lam p.1.val x • LinearMap.id :
          Module.End ℝ (TangentSpace I x)) ^ (2 * ρ p.1.val)) * (((K x).toLinearMap -
          lam q.1.val x • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ (2 * ρ q.1.val)))
        (lieBracket (X p.1.val p.2) (X q.1.val q.2) x) = 0 :=
      (congrArg (fun T : Module.End ℝ (TangentSpace I x) ↦
        T (lieBracket (X p.1.val p.2) (X q.1.val q.2) x)) (congrArg₂ (· * ·)
          (pow_sub_scalarOperator_apply_toLinearMap K (lam p.1.val) (2 * ρ p.1.val) x)
          (pow_sub_scalarOperator_apply_toLinearMap K (lam q.1.val) (2 * ρ q.1.val) x))).symm.trans
        hbr
    have hmem := mem_sup_of_pow_mul_pow_apply_eq_zero (K x).toLinearMap
      (fun i j hij ↦ hDistinct i j hij x hxU) ρ (hIndep x hxU) (hTop x hxU) hbr'
    rw [lieBracket_apply] at hmem
    have hle : D p.1.val x ⊔ D q.1.val x ≤ DJ x := sup_le
      (le_iSup_of_le p.1.val (le_iSup (fun _ : p.1.val ∈ J ↦ D p.1.val x) p.1.property))
      (le_iSup_of_le q.1.val (le_iSup (fun _ : q.1.val ∈ J ↦ D q.1.val x) q.1.property))
    exact hle hmem
  have ha' : V =ᶠ[𝓝 x] ∑ p : idx, a p • XJ p := ha_eq.mono fun y hy ↦
    hy.trans (congrFun (Finset.sum_fn Finset.univ (fun p ↦ a p • XJ p)) y).symm
  have hb' : W =ᶠ[𝓝 x] ∑ q : idx, b q • XJ q := hb_eq.mono fun y hy ↦
    hy.trans (congrFun (Finset.sum_fn Finset.univ (fun q ↦ b q • XJ q)) y).symm
  exact (Filter.EventuallyEq.mlieBracket_vectorField_eq ha' hb').symm ▸ hsum_mem

/-- Each generalized eigen-distribution of a Haantjes operator on `U` is involutive on `U`. -/
theorem isInvolutiveDistributionOn_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U)
    {ι : Type*} [Finite ι] {lam : ι → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x) (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (i : ι) :
    IsInvolutiveDistributionOn I (generalizedEigenDist K (lam i) (ρ i)) U := by
  simpa using isInvolutiveDistributionOn_iSup_generalizedEigenDist hU hK hDistinct ρ hIndep hTop
    ({i} : Set ι)

/-- Each complementary direct sum `⨆ j ≠ i, D j` of a Haantjes operator is involutive on `U`. -/
theorem isInvolutiveDistributionOn_iSup_ne_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U)
    {ι : Type*} [Finite ι] {lam : ι → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x) (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (i : ι) :
    IsInvolutiveDistributionOn I
      (fun x ↦ ⨆ (j) (_ : j ≠ i), generalizedEigenDist K (lam j) (ρ j) x) U := by
  simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using
    isInvolutiveDistributionOn_iSup_generalizedEigenDist hU hK hDistinct ρ hIndep hTop
      ({i}ᶜ : Set ι)

omit [FiniteDimensional ℝ E] in
/-- Any intersection of involutive distributions on `U` is involutive on `U`. -/
theorem isInvolutiveDistributionOn_iInf {α : Type*}
    {D : α → Π x : M, Submodule ℝ (TangentSpace I x)} {U : Set M}
    (hD : ∀ a, IsInvolutiveDistributionOn I (D a) U) :
    IsInvolutiveDistributionOn I (fun x ↦ ⨅ a, D a x) U := by
  rw [TauCeti.isInvolutiveDistributionOn_iff]; intro O hO hOU V W hV hW hVD hWD x hxO
  rw [Submodule.mem_iInf]; intro a
  exact (hD a).mlieBracket_mem hO hOU hV hW (fun y hy ↦ (Submodule.mem_iInf _).mp (hVD y hy) a)
    (fun y hy ↦ (Submodule.mem_iInf _).mp (hWD y hy) a) hxO

/-- `restrictDist U D` is involutive on `U` iff `D` is involutive on `(U : Set M)`. -/
theorem isInvolutiveDistribution_restrictDist_iff
    {U : TopologicalSpace.Opens M} (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    IsInvolutiveDistribution I (restrictDist U D) ↔ IsInvolutiveDistributionOn I D (U : Set M) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hEq : restrictDist (I := I) U D = fun x : U ↦
      Submodule.comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap (D x.val) := by
    funext x
    rw [restrictDist_def, TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  rw [hEq]
  exact TauCeti.isInvolutiveDistribution_comap_mfderiv_subtypeVal_iff U

/-- Restriction of a partial sum of generalized eigen-distributions to `U` is involutive. -/
theorem isInvolutiveDistribution_restrictDist_iSup_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} (U : TopologicalSpace.Opens M)
    (hK : IsHaantjesOperatorOn K (U : Set M)) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (J : Set ι) :
    IsInvolutiveDistribution I
      (restrictDist U (fun x ↦ ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) x)) :=
  (isInvolutiveDistribution_restrictDist_iff _).mpr
    (isInvolutiveDistributionOn_iSup_generalizedEigenDist U.isOpen hK hDistinct ρ hIndep hTop J)

/-- Restriction of a generalized eigen-distribution to the open submanifold `U` is involutive. -/
theorem isInvolutiveDistribution_restrictDist_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} (U : TopologicalSpace.Opens M)
    (hK : IsHaantjesOperatorOn K (U : Set M)) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (i : ι) :
    IsInvolutiveDistribution I (restrictDist U (generalizedEigenDist K (lam i) (ρ i))) :=
  (isInvolutiveDistribution_restrictDist_iff _).mpr
    (isInvolutiveDistributionOn_generalizedEigenDist U.isOpen hK hDistinct ρ hIndep hTop i)

/-- Restriction of a complementary generalized eigen-distribution sum to `U` is involutive. -/
theorem isInvolutiveDistribution_restrictDist_iSup_ne_generalizedEigenDist [T2Space M]
    {K : OperatorField I M} (U : TopologicalSpace.Opens M)
    (hK : IsHaantjesOperatorOn K (U : Set M)) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) (i : ι) :
    IsInvolutiveDistribution I (restrictDist U
      (fun x ↦ ⨆ (j) (_ : j ≠ i), generalizedEigenDist K (lam j) (ρ j) x)) :=
  (isInvolutiveDistribution_restrictDist_iff _).mpr
    (isInvolutiveDistributionOn_iSup_ne_generalizedEigenDist
      U.isOpen hK hDistinct ρ hIndep hTop i)

/-- Around any `x₀ ∈ U`, the spectral decomposition of a Haantjes operator `K` restricts to an
open `W ⊆ U` on which every partial direct sum is smooth and involutive. -/
theorem exists_open_restrictDist_spectral_smooth_involutive [T2Space M]
    {K : OperatorField I M} {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U)
    {ι : Type*} [Finite ι] {lam : ι → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x) (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K (lam i) (ρ i) x) = ⊤) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ W : TopologicalSpace.Opens M, x₀ ∈ W ∧ (W : Set M) ⊆ U ∧
      (∀ x : W, iSupIndep (fun i ↦ restrictDist W (generalizedEigenDist K (lam i) (ρ i)) x)) ∧
      (∀ x : W, (⨆ i, restrictDist W (generalizedEigenDist K (lam i) (ρ i)) x) = ⊤) ∧
      ∀ J : Set ι, (∃ k : ℕ, IsContMDiffDistribution I ∞ k
          (restrictDist W (fun x ↦ ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) x))) ∧
        IsInvolutiveDistribution I
          (restrictDist W (fun x ↦ ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) x)) := by
  classical
  let _ := Fintype.ofFinite ι; let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W₀, hW₀, hxW₀, hW₀U, r, X, _, hFrame⟩ :=
    exists_spectralFrame_nhds hU hDistinct ρ hIndep hTop hx₀
  let W : TopologicalSpace.Opens M := ⟨W₀, hW₀⟩
  refine ⟨W, hxW₀, hW₀U, fun x ↦ ?_, fun x ↦ ?_, fun J ↦ ?_⟩
  · rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro v hv1 hv2
    rw [mem_restrictDist] at hv1
    have h1 := mem_restrictDist W (fun y ↦ ⨆ (j) (_ : j ≠ i),
      generalizedEigenDist K (lam j) (ρ j) y) x v
    simp_rw [restrictDist_iSup] at h1
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
      (((Submodule.disjoint_def.mp ((iSupIndep_def.mp (hIndep x.val (hW₀U x.property))) i)) _
        hv1 (h1.mp hv2)).trans (map_zero _).symm)
  · rw [← restrictDist_iSup, restrictDist_def, hTop x.val (hW₀U x.property)]; ext v; simp
  · refine ⟨⟨Fintype.card ((i : {i : ι // i ∈ J}) × Fin (r i.val)), ?_⟩,
      isInvolutiveDistribution_restrictDist_iSup_generalizedEigenDist W
        ((isHaantjesOperatorOn_iff _ _).mpr fun X Y x hx ↦
          (isHaantjesOperatorOn_iff _ _).mp hK X Y x (hW₀U hx))
        (fun i j hij x hx ↦ hDistinct i j hij x (hW₀U hx))
        ρ (fun x hx ↦ hIndep x (hW₀U hx)) (fun x hx ↦ hTop x (hW₀U hx)) J⟩
    let DJ := fun y ↦ ⨆ i ∈ J, generalizedEigenDist K (lam i) (ρ i) y
    let eqv := (Fintype.equivFin ((i : {i : ι // i ∈ J}) × Fin (r i.val))).symm
    have hXJ_frame : IsDistributionFrameOn I ∞ DJ (fun n y ↦ X (eqv n).1.val (eqv n).2 y) W₀ :=
      ⟨fun n ↦ (X (eqv n).1.val (eqv n).2).contMDiff.contMDiffOn,
        fun hy ↦ (hFrame J _ hy).1.comp eqv eqv.injective, fun {y} hy ↦ by
        change Submodule.span ℝ (Set.range ((fun p ↦ X p.1.val p.2 y) ∘ eqv)) = DJ y
        rw [Set.range_comp, eqv.range_eq_univ, Set.image_univ]; exact (hFrame J y hy).2⟩
    have hne : Nonempty W := ⟨⟨x₀, hxW₀⟩⟩
    let Φ := PartialDiffeomorph.subtypeVal I ∞ W hne
    have hΦcoe : (Φ : W → M) = Subtype.val := PartialDiffeomorph.coe_subtypeVal W hne
    have hsrc : Φ.source = Set.univ := PartialDiffeomorph.subtypeVal_source W hne
    have htgt : Φ.target = W₀ := PartialDiffeomorph.subtypeVal_target W hne
    have hfr := hXJ_frame.comap_mfderivWithin Φ (by simp)
    have hdom : Φ.source ∩ Φ ⁻¹' W₀ = Set.univ := by
      rw [hsrc, Set.univ_inter, Set.eq_univ_iff_forall]
      intro y; have hy' : Φ y ∈ Φ.target := Φ.map_source (hsrc ▸ Set.mem_univ y)
      rwa [htgt] at hy'
    rw [hdom] at hfr
    refine IsDistributionFrameOn.isContMDiffDistribution
      ⟨hfr.contMDiffOn, fun hy ↦ hfr.linearIndependent hy, fun {x} hx ↦ ?_⟩
    have hmf : mfderivWithin I I Φ Φ.source x =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap := by
      rw [hsrc, mfderivWithin_univ, hΦcoe, TauCeti.Manifold.mfderiv_subtype_val]
    have heq := hfr.span_eq hx
    rw [hmf, congrFun hΦcoe x] at heq
    exact heq

end SpectralInvolutivity

section Coordinates

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An operator field `K` is block-diagonal in `chart` wrt `V` if `mvfderiv I chart x`
intertwines `K x` into each `V a` for all `x ∈ chart.source`. -/
def IsBlockDiagonalInChart {ι : Type*} (K : OperatorField I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) : Prop :=
  ∀ x ∈ chart.source, ∀ a : ι, ∀ v : TangentSpace I x,
    mvfderiv I chart x v ∈ V a → mvfderiv I chart x (K x v) ∈ V a

theorem isBlockDiagonalInChart_def {ι : Type*} (K : OperatorField I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) :
    IsBlockDiagonalInChart K chart V ↔ ∀ x ∈ chart.source, ∀ a : ι, ∀ v : TangentSpace I x,
      mvfderiv I chart x v ∈ V a → mvfderiv I chart x (K x v) ∈ V a := by rfl

theorem isBlockDiagonalInChart_iff {ι : Type*} (K : OperatorField I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) :
    IsBlockDiagonalInChart K chart V ↔ ∀ x ∈ chart.source, ∀ a : ι,
      ((V a).comap (mvfderiv I chart x).toLinearMap).map (K x).toLinearMap ≤
        (V a).comap (mvfderiv I chart x).toLinearMap :=
  ⟨fun h x hx a _ ⟨w, hw, hweq⟩ ↦ hweq ▸ h x hx a w hw,
    fun h x hx a _ hv ↦ h x hx a (Submodule.mem_map_of_mem hv)⟩

theorem isBlockDiagonalInChart_zero {ι : Type*} (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (V : ι → Submodule ℝ F) : IsBlockDiagonalInChart (0 : OperatorField I M) chart V :=
  fun _ _ a _ _ ↦ by rw [OperatorField.zero_apply, zero_apply, map_zero]; exact (V a).zero_mem

theorem isBlockDiagonalInChart_one {ι : Type*} (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (V : ι → Submodule ℝ F) : IsBlockDiagonalInChart (1 : OperatorField I M) chart V :=
  fun _ _ _ _ hv ↦ by rwa [OperatorField.one_apply, ContinuousLinearMap.id_apply]

theorem IsBlockDiagonalInChart.add {ι : Type*} {K₁ K₂ : OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (h₁ : IsBlockDiagonalInChart K₁ chart V) (h₂ : IsBlockDiagonalInChart K₂ chart V) :
    IsBlockDiagonalInChart (K₁ + K₂) chart V := fun x hx a v hv ↦ by
  rw [OperatorField.add_apply, add_apply, map_add]
  exact (V a).add_mem (h₁ x hx a v hv) (h₂ x hx a v hv)

theorem IsBlockDiagonalInChart.neg {ι : Type*} {K : OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (hK : IsBlockDiagonalInChart K chart V) : IsBlockDiagonalInChart (-K) chart V :=
  fun x hx a v hv ↦ by
    rw [OperatorField.neg_apply, neg_apply, map_neg]; exact (V a).neg_mem (hK x hx a v hv)

theorem IsBlockDiagonalInChart.sub {ι : Type*} {K₁ K₂ : OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (h₁ : IsBlockDiagonalInChart K₁ chart V) (h₂ : IsBlockDiagonalInChart K₂ chart V) :
    IsBlockDiagonalInChart (K₁ - K₂) chart V := sub_eq_add_neg K₁ K₂ ▸ h₁.add h₂.neg

theorem IsBlockDiagonalInChart.mul {ι : Type*} {K₁ K₂ : OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (h₁ : IsBlockDiagonalInChart K₁ chart V) (h₂ : IsBlockDiagonalInChart K₂ chart V) :
    IsBlockDiagonalInChart (K₁ * K₂) chart V := fun x hx a v hv ↦ by
  rw [OperatorField.mul_apply, ContinuousLinearMap.comp_apply]; exact h₁ x hx a _ (h₂ x hx a v hv)

theorem IsBlockDiagonalInChart.smul {ι : Type*} (c : ℝ) {K : OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (hK : IsBlockDiagonalInChart K chart V) : IsBlockDiagonalInChart (c • K) chart V :=
  fun x hx a v hv ↦ by
    rw [OperatorField.smul_apply, smul_apply, map_smul]; exact (V a).smul_mem c (hK x hx a v hv)

theorem IsBlockDiagonalInChart.smul_contMDiffMap {ι : Type*} (f : C^∞⟮I, M; ℝ⟯)
    {K : OperatorField I M} {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    {V : ι → Submodule ℝ F} (hK : IsBlockDiagonalInChart K chart V) :
    IsBlockDiagonalInChart (f • K) chart V := fun x hx a v hv ↦ by
  rw [OperatorField.smul_contMDiffMap_apply, smul_apply, map_smul]
  exact (V a).smul_mem (f x) (hK x hx a v hv)

theorem isBlockDiagonalInChart_scalarOperator {ι : Type*} (f : C^∞⟮I, M; ℝ⟯)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) :
    IsBlockDiagonalInChart (scalarOperator f) chart V := by
  rw [scalarOperator_def]; exact (isBlockDiagonalInChart_one chart V).smul_contMDiffMap f

theorem isBlockDiagonalInChart_sum {ι α : Type*} {s : Finset α} {K : α → OperatorField I M}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (hK : ∀ i ∈ s, IsBlockDiagonalInChart (K i) chart V) :
    IsBlockDiagonalInChart (∑ i ∈ s, K i) chart V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBlockDiagonalInChart_zero chart V
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact (hK i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))

/-- Haantjes coordinates for `ℋ` adapted to a direct-sum decomposition `V` of `F`. -/
def IsHaantjesCoordinates [CompleteSpace E] {ι : Type*} (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) : Prop :=
  (iSupIndep V ∧ (⨆ a, V a) = ⊤) ∧ ∀ K ∈ ℋ, IsBlockDiagonalInChart K chart V

theorem isHaantjesCoordinates_def [CompleteSpace E] {ι : Type*} (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (V : ι → Submodule ℝ F) :
    IsHaantjesCoordinates ℋ chart V ↔
      (iSupIndep V ∧ (⨆ a, V a) = ⊤) ∧ ∀ K ∈ ℋ, IsBlockDiagonalInChart K chart V := by rfl

theorem IsHaantjesCoordinates.of_isGeneratedByBasis [CompleteSpace E] {ι α : Type*} [Finite α]
    {ℋ : HaantjesAlgebra I M} {K : α → OperatorField I M} (hgen : ℋ.IsGeneratedByBasis K)
    {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {V : ι → Submodule ℝ F}
    (hIndep : iSupIndep V) (hTop : (⨆ a, V a) = ⊤)
    (hK : ∀ j : α, IsBlockDiagonalInChart (K j) chart V) : IsHaantjesCoordinates ℋ chart V := by
  classical
  let _ := Fintype.ofFinite α; refine ⟨⟨hIndep, hTop⟩, fun L hL ↦ ?_⟩
  rcases hgen.exists_unique_sum hL with ⟨c, rfl, -⟩
  exact isBlockDiagonalInChart_sum fun j _ ↦ (hK j).smul_contMDiffMap (c j)

/-- Diagonal coordinates for `ℋ` with respect to a basis `b` of `F`. -/
def IsDiagonalCoordinates [CompleteSpace E] {ι : Type*} (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (b : Module.Basis ι ℝ F) : Prop :=
  ∀ K ∈ ℋ, IsBlockDiagonalInChart K chart (fun a ↦ Submodule.span ℝ {b a})

theorem isDiagonalCoordinates_def [CompleteSpace E] {ι : Type*} (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (b : Module.Basis ι ℝ F) :
    IsDiagonalCoordinates ℋ chart b ↔
      ∀ K ∈ ℋ, IsBlockDiagonalInChart K chart (fun a ↦ Submodule.span ℝ {b a}) := by rfl

theorem IsDiagonalCoordinates.isHaantjesCoordinates [CompleteSpace E] {ι : Type*}
    {ℋ : HaantjesAlgebra I M} {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    {b : Module.Basis ι ℝ F} (h : IsDiagonalCoordinates ℋ chart b) :
    IsHaantjesCoordinates ℋ chart (fun a ↦ Submodule.span ℝ {b a}) := by
  refine ⟨⟨b.linearIndependent.iSupIndep_span_singleton, eq_top_iff.mpr fun v _ ↦ ?_⟩, h⟩
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem a (Submodule.subset_span rfl))

/-- Darboux–Haantjes coordinates: simultaneously Darboux for `σ` and Haantjes for `ℋ` wrt `V`. -/
def IsDarbouxHaantjesCoordinates [CompleteSpace E] {ι : Type*} [FiniteDimensional ℝ F]
    (σ : SmoothTwoForm I M) (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (ω₀ : TauCeti.SymplecticForm F)
    (V : ι → Submodule ℝ F) : Prop :=
  IsHaantjesCoordinates ℋ chart V ∧
    TauCeti.SmoothForm.mpullback
        (fun x : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) ↦ chart x.val)
        (chart.contMDiffOn_toFun.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
        ω₀.constSmooth =
      TauCeti.SmoothForm.mpullback
        (Subtype.val : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) → M)
        contMDiff_subtypeVal σ

theorem isDarbouxHaantjesCoordinates_def [CompleteSpace E] {ι : Type*} [FiniteDimensional ℝ F]
    (σ : SmoothTwoForm I M) (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (ω₀ : TauCeti.SymplecticForm F)
    (V : ι → Submodule ℝ F) :
    IsDarbouxHaantjesCoordinates σ ℋ chart ω₀ V ↔ IsHaantjesCoordinates ℋ chart V ∧
      TauCeti.SmoothForm.mpullback
          (fun x : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) ↦ chart x.val)
          (chart.contMDiffOn_toFun.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
          ω₀.constSmooth =
        TauCeti.SmoothForm.mpullback
          (Subtype.val : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) → M)
          contMDiff_subtypeVal σ := by rfl

theorem isDarbouxHaantjesCoordinates_iff [CompleteSpace E] {ι : Type*} [FiniteDimensional ℝ F]
    (σ : SmoothTwoForm I M) (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (ω₀ : TauCeti.SymplecticForm F)
    (V : ι → Submodule ℝ F) :
    IsDarbouxHaantjesCoordinates σ ℋ chart ω₀ V ↔ IsHaantjesCoordinates ℋ chart V ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        σ.eval₂ x v w = ω₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  rw [isDarbouxHaantjesCoordinates_def,
    TauCeti.SmoothTwoForm.mpullback_constSmooth_eq_mpullback_subtype_val_iff]

end Coordinates

section FrobeniusBlockDiagonalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem isInteriorPoint_openSubtype {U : TopologicalSpace.Opens M} {x₀ : M}
    (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) : I.IsInteriorPoint (⟨x₀, hx₀⟩ : U) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E; let x₀U : U := ⟨x₀, hx₀⟩
  let hi := TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U) x₀U
  let φ := hi.localInverse
  have hφx : φ x₀ = x₀U := hi.localInverse_left_inv hi.localInverse_mem_target
  have hsurj : Function.Surjective (mfderiv I I φ x₀) := fun w ↦ by
    have hsymm : φ.symm x₀U = x₀ := by
      have h1 : φ.symm (φ x₀) = x₀ := φ.left_inv hi.localInverse_mem_source; rwa [hφx] at h1
    refine ⟨mfderiv I I φ.symm x₀U w, ?_⟩
    have h2 := φ.mfderiv_apply_mfderiv_symm_apply (by simp) hi.localInverse_mem_target w
    rwa [hsymm] at h2
  change I.IsInteriorPoint x₀U; rw [← hφx]
  exact (φ.mdifferentiableAt (by simp)
    hi.localInverse_mem_source).isInteriorPoint_of_surjective_mfderiv hsurj hIx₀

/-- **Frobenius Block-Diagonalization Theorem.** Around `x₀ ∈ U`, given an independent spanning
family `D : Fin v → ...` whose complementary sums `⨆ b ≠ a, D b` are smooth and involutive,
there exists a chart flattening each `D a` onto `V a ≤ E` and block-diagonalizing every
operator field preserving each `D a`. -/
theorem exists_chart_blockDiagonal_of_iSupIndep_involutive
    {U : TopologicalSpace.Opens M} {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀)
    {v : ℕ} (D : Fin v → Π x : U, Submodule ℝ (TangentSpace I x))
    (hIndep : ∀ x : U, iSupIndep (fun a ↦ D a x)) (hTop : ∀ x : U, (⨆ a, D a x) = ⊤)
    (hSmooth : ∀ a : Fin v, ∃ k : ℕ,
      IsContMDiffDistribution I ∞ k (fun x : U ↦ ⨆ (b) (_ : b ≠ a), D b x))
    (hInv : ∀ a : Fin v, IsInvolutiveDistribution I (fun x : U ↦ ⨆ (b) (_ : b ≠ a), D b x)) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (V : Fin v → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ (U : Set M) ∧ iSupIndep V ∧ (⨆ a, V a) = ⊤ ∧
      (∀ (x : U), (x : M) ∈ chart.source → ∀ a : Fin v,
        ((D a x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap).map
          (mvfderiv I chart x.val).toLinearMap = V a) ∧
      ∀ K : OperatorField I M,
        (∀ (x : U) (a : Fin v) (w : TangentSpace I x), w ∈ D a x →
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
            (K x.val (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w)) ∈ D a x) →
        IsBlockDiagonalInChart K chart V := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp); let x₀U : U := ⟨x₀, hx₀⟩
  let Ea : Fin v → Π x : U, Submodule ℝ (TangentSpace I x) := fun a x ↦ ⨆ (b) (_ : b ≠ a), D b x
  choose k hk using hSmooth
  choose e W he hxe _ hflat using fun a ↦ (hInv a).exists_flatChart (m := ⊤) (by simp) (n := ∞)
    (by simp) (hk a) (isInteriorPoint_openSubtype hx₀ hIx₀)
  have he' : ∀ a, e a ∈ IsManifold.maximalAtlas I ∞ U := fun a ↦ he a
  let de : (a : Fin v) → (y : U) → TangentSpace I y →L[ℝ] E := fun a y ↦ mvfderiv I (I ∘ e a) y
  have hflat' : ∀ (a : Fin v) (y : U), y ∈ (e a).source →
      Submodule.map (de a y).toLinearMap (Ea a y) = W a := fun a y hy ↦ by
    rw [Submodule.map_mvfderiv, hflat a y hy]
    ext z
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  choose T hT using fun a ↦ (W a).exists_isCompl
  let p : (a : Fin v) → E →L[ℝ] ↥(T a) := fun a ↦
    (LinearMap.linearProjOfIsCompl (W a) (T a).subtype Subtype.val_injective
      ((Submodule.range_subtype (T a)).symm ▸ (hT a).symm)).toContinuousLinearMap
  have hker_p : ∀ a, LinearMap.ker (p a).toLinearMap = W a := fun a ↦
    LinearMap.ker_linearProjOfIsCompl _ _ _ _
  have hcompl_DE : ∀ (x : U) (a : Fin v), IsCompl (D a x) (Ea a x) := fun x a ↦ by
    refine ⟨iSupIndep_def.mp (hIndep x) a, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    rw [← hTop x]; refine iSup_le fun b ↦ ?_
    by_cases hba : b = a
    · subst hba; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le b (le_iSup (fun _ : b ≠ a ↦ D b x) hba))
  have hfin_T : ∀ a : Fin v, Module.finrank ℝ ↥(T a) = Module.finrank ℝ ↥(D a x₀U) := by
    intro a; have h1 := Submodule.finrank_add_eq_of_isCompl (hcompl_DE x₀U a)
    have h2 := Submodule.finrank_add_eq_of_isCompl (hT a)
    have hinv_e := (TauCeti.injective_mvfderiv_iff).mpr (isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) (he' a))
      (hxe a)).injective
    have h3 : Module.finrank ℝ ↥(W a) = Module.finrank ℝ ↥(Ea a x₀U) :=
      hflat' a x₀U (hxe a) ▸ (Submodule.equivMapOfInjective (de a x₀U).toLinearMap
        hinv_e (Ea a x₀U)).finrank_eq.symm
    change Module.finrank ℝ ↥(D a x₀U) + Module.finrank ℝ ↥(Ea a x₀U) = Module.finrank ℝ E at h1
    omega
  have hfin : Module.finrank ℝ (Π a : Fin v, ↥(T a)) = Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype]
    have hdim := TauCeti.finrank_eq_sum_finrank_of_isInternal
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (D · x₀U)).mpr
        ⟨hIndep x₀U, hTop x₀U⟩)
    exact (Finset.sum_congr rfl fun a _ ↦ hfin_T a).trans hdim.symm
  let B : (Π a : Fin v, ↥(T a)) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hfin
  let L : (a : Fin v) → E →L[ℝ] E := fun a ↦
    B.toContinuousLinearMap.comp ((ContinuousLinearMap.single ℝ (fun b ↦ ↥(T b)) a).comp (p a))
  let f : U → E := fun y ↦ ∑ a : Fin v, L a (I (e a y))
  let S : Set U := ⋂ a : Fin v, (e a).source
  have hS_open : IsOpen S := isOpen_iInter_of_finite fun a ↦ (e a).open_source
  have hx₀S : x₀U ∈ S := Set.mem_iInter.mpr hxe
  have hfS : ContMDiffOn I 𝓘(ℝ, E) ∞ f S := contMDiffOn_finsetSum fun a _ ↦
    ((L a).contMDiffOn (s := Set.univ)).comp (((e a).contMDiffOn_extend (he' a)).mono
      (Set.iInter_subset (fun b ↦ (e b).source) a)) (Set.mapsTo_univ _ _)
  have hmf : ∀ y ∈ S, ∀ w : TangentSpace I y,
      mvfderiv I f y w = ∑ a : Fin v, L a (de a y w) := fun y hy w ↦ by
    have hde : ∀ a, MDiffAt (I ∘ e a) y := fun a ↦
      (((e a).contMDiffOn_extend (he' a)).contMDiffAt
        ((e a).open_source.mem_nhds (Set.mem_iInter.mp hy a))).mdifferentiableAt (by simp)
    have hd : ∀ a ∈ (Finset.univ : Finset (Fin v)), MDiffAt (fun z ↦ L a (I (e a z))) y :=
      fun a _ ↦ ((L a).differentiableAt.mdifferentiableAt).comp y (hde a)
    change mvfderiv I (fun z ↦ ∑ a ∈ Finset.univ, L a (I (e a z))) y w = _
    rw [TauCeti.mvfderiv_fun_sum hd, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (L a).mvfderiv_comp_apply (hde a) w
  have hcoord : ∀ y ∈ S, ∀ b : Fin v, ∀ w : TangentSpace I y,
      B.symm (mvfderiv I f y w) b = p b (de b y w) := fun y hy b w ↦ by
    have hterm : ∀ a : Fin v, B.symm (L a (de a y w)) = Pi.single a (p a (de a y w)) := fun a ↦ by
      change B.symm (B (ContinuousLinearMap.single ℝ (fun c ↦ ↥(T c)) a (p a (de a y w)))) = _
      rw [B.symm_apply_apply]; rfl
    rw [hmf y hy w, map_sum]; simp_rw [hterm]
    rw [Finset.sum_apply, Finset.sum_eq_single b
      (fun a _ hab ↦ Pi.single_eq_of_ne (Ne.symm hab) _)
      (fun h ↦ absurd (Finset.mem_univ b) h), Pi.single_eq_same]
  have hinj_on_S : ∀ y ∈ S, Function.Injective (mvfderiv I f y) := by
    intro y hy u v huv; rw [← sub_eq_zero]
    have h0 : mvfderiv I f y (u - v) = 0 := by rw [map_sub, huv, sub_self]
    refine eq_zero_of_forall_mem_iSup_ne (hIndep y) (hTop y) fun a ↦ ?_
    have hpa0 : de a y (u - v) ∈ W a := by
      rw [← hker_p a, LinearMap.mem_ker]; change p a _ = 0
      rw [← hcoord y hy a (u - v), h0, map_zero]; rfl
    rw [← hflat' a y (Set.mem_iInter.mp hy a)] at hpa0; rcases hpa0 with ⟨z, hz, hzeq⟩
    have hinv_e := (TauCeti.injective_mvfderiv_iff).mpr (isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) (he' a))
      (Set.mem_iInter.mp hy a)).injective
    exact (hinv_e hzeq) ▸ hz
  let V₀ : Fin v → Submodule ℝ (Π a : Fin v, ↥(T a)) := fun b ↦
    { carrier := {u | ∀ a ≠ b, u a = 0}, zero_mem' := fun _ _ ↦ rfl,
      add_mem' := fun hx hy a hab ↦ by simp [hx a hab, hy a hab],
      smul_mem' := fun c _ hx a hab ↦ by simp [hx a hab] }
  let V : Fin v → Submodule ℝ E := fun b ↦ (V₀ b).map B.toLinearMap
  have hV₀_indep : iSupIndep V₀ := by
    rw [iSupIndep_def]; intro b; rw [Submodule.disjoint_def]; intro u hu1 hu2
    funext a; apply Subtype.ext; by_cases hab : a = b
    · subst hab; exact congrArg Subtype.val
        ((iSup₂_le fun c hca _ hwc ↦ hwc a hca.symm :
          (⨆ (c) (_ : c ≠ a), V₀ c) ≤ LinearMap.ker (LinearMap.proj a)) hu2)
    · exact congrArg Subtype.val (hu1 a hab)
  have hV₀_top : (⨆ b, V₀ b) = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    have hu : u = ∑ b : Fin v, Pi.single b (u b) := by
      ext a; rw [Finset.sum_apply, Finset.sum_eq_single a
        (fun b _ hba ↦ by simp [Pi.single_eq_of_ne (Ne.symm hba)])
        (fun h ↦ absurd (Finset.mem_univ a) h), Pi.single_eq_same]
    exact hu ▸ Submodule.sum_mem _ fun b _ ↦ Submodule.mem_iSup_of_mem b fun a hab ↦ by
      simp [Pi.single_eq_of_ne hab]
  have hV_indep : iSupIndep V := LinearMap.iSupIndep_map B.toLinearMap B.injective hV₀_indep
  have hV_top : (⨆ b, V b) = ⊤ := (Submodule.map_iSup _ _).symm.trans
    (hV₀_top ▸ (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr B.surjective))
  have hmap_S : ∀ y ∈ S, ∀ b : Fin v, (D b y).map (mvfderiv I f y).toLinearMap = V b :=
    fun y hy ↦ iSup_eq_of_le_of_iSupIndep (fun b _ ⟨w, hw, hweq⟩ ↦
      ⟨B.symm (mvfderiv I f y w), fun a hab ↦ by
        rw [hcoord y hy a w]; change (p a).toLinearMap (de a y w) = 0
        rw [← LinearMap.mem_ker, hker_p a]
        exact (hflat' a y (Set.mem_iInter.mp hy a)) ▸
          ⟨w, Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hab.symm hw), rfl⟩,
        hweq ▸ B.apply_symm_apply _⟩)
      (by rw [← Submodule.map_iSup, hTop y, Submodule.map_top]
          exact LinearMap.range_eq_top.mpr ((clm_isInvertible_of_injective (V := E) (W := E) _
            (hinj_on_S y hy) rfl).surjective)) hV_indep
  have hloc := TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hfS hS_open hx₀S
    (isInteriorPoint_openSubtype hx₀ hIx₀) (by simp)
    ((TauCeti.injective_mvfderiv_iff).mp (hinj_on_S x₀U hx₀S)) rfl
  let Φ₀ : PartialDiffeomorph I 𝓘(ℝ, E) U E ∞ := hloc.localInverse.symm.restrOpen S hS_open
  have hx₀Φ₀ : x₀U ∈ Φ₀.source :=
    (hloc.localInverse.symm.restrOpen_source hS_open) ▸ ⟨hloc.localInverse_mem_target, hx₀S⟩
  have hΦ₀_eq : ∀ y ∈ Φ₀.source, Φ₀ y = f y := fun y hy ↦ by
    have hy' : y ∈ hloc.localInverse.symm.source ∩ S :=
      (hloc.localInverse.symm.restrOpen_source hS_open) ▸ hy
    rw [PartialDiffeomorph.coe_restrOpen]
    simpa [hloc.localInverse.right_inv hy'.1] using
      (hloc.localInverse_right_inv (hloc.localInverse.symm.map_source hy'.1)).symm
  obtain ⟨chart, hsrc, -, hcoe, -⟩ :=
    PartialDiffeomorph.exists_ambient_of_opens Φ₀ ⟨x₀U⟩
  have hx₀c : x₀ ∈ chart.source := hsrc ▸ ⟨x₀U, hx₀Φ₀, rfl⟩
  have hsub : chart.source ⊆ (U : Set M) := by
    rintro _ hx; rcases hsrc ▸ hx with ⟨y, _, rfl⟩; exact y.property
  have hchart_map : ∀ (x : U), (x : M) ∈ chart.source → ∀ a : Fin v,
      ((D a x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap).map
        (mvfderiv I chart x.val).toLinearMap = V a := fun x hxc a ↦ by
    have hxΦ : x ∈ Φ₀.source := by
      rcases hsrc ▸ hxc with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    have hEq_nhds : Φ₀ =ᶠ[𝓝 x] chart ∘ Subtype.val :=
      Filter.Eventually.of_forall fun z ↦ (hcoe z).symm
    have hEq_fc : (chart ∘ Subtype.val : U → E) =ᶠ[𝓝 x] f :=
      hEq_nhds.symm.trans (Filter.Eventually.mono (Φ₀.open_source.mem_nhds hxΦ) hΦ₀_eq)
    have hcd := (chart.contMDiffOn_toFun.contMDiffAt
      (chart.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt I I (Subtype.val : U → M) x :=
      (contMDiff_subtypeVal (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)
    have hlin : (mvfderiv I chart x.val).toLinearMap.comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap =
        (mvfderiv I f x).toLinearMap := by
      ext1 w; have hm1 := DFunLike.congr_fun hEq_fc.mvfderiv_eq w
      rwa [mvfderiv_comp x hcd hsd, ContinuousLinearMap.comp_apply,
        TauCeti.Manifold.mfderiv_subtype_val] at hm1
    rw [← Submodule.map_comp, hlin]
    exact hmap_S x ((hloc.localInverse.symm.restrOpen_source hS_open ▸ hxΦ).2) a
  refine ⟨chart, V, hx₀c, hsub, hV_indep, hV_top, hchart_map, fun K hK x hxc a v hv ↦ ?_⟩
  let xU : U := ⟨x, hsub hxc⟩; have had := hchart_map xU hxc a; rw [← had] at hv
  rcases hv with ⟨w, hw, hweq⟩
  have hvw : v = w := ((TauCeti.injective_mvfderiv_iff).mpr
    ((chart.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ hxc).isInvertible_mfderiv
      (by simp)).injective) hweq.symm
  subst hvw; rcases hw with ⟨u, hu, rfl⟩; rw [← had]
  exact ⟨K x (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU u),
    ⟨(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU).symm
      (K x (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU u)),
      hK xU a u hu, ContinuousLinearEquiv.apply_symm_apply _ _⟩, rfl⟩

end FrobeniusBlockDiagonalization

section HaantjesCoordinatesTheorem

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem restrictDist_iSup_ne_equiv {β : Type*} [Fintype β]
    (U : TopologicalSpace.Opens M) (D : β → Π x : M, Submodule ℝ (TangentSpace I x))
    (eqv : Fin (Fintype.card β) ≃ β) (a : Fin (Fintype.card β)) :
    (fun x : U ↦ ⨆ (b) (_ : b ≠ a), restrictDist U (D (eqv b)) x) =
      fun x : U ↦ ⨆ (c) (_ : c ≠ eqv a), restrictDist U (D c) x := by
  ext x v; constructor <;> intro hv
  · have hle : (⨆ (b) (_ : b ≠ a), restrictDist U (D (eqv b)) x) ≤
        ⨆ (c) (_ : c ≠ eqv a), restrictDist U (D c) x :=
      iSup₂_le fun b hba ↦ le_iSup_of_le (eqv b)
        (le_iSup (fun _ : eqv b ≠ eqv a ↦ restrictDist U (D (eqv b)) x)
          fun h ↦ hba (eqv.injective h))
    exact hle hv
  · have hle : (⨆ (c) (_ : c ≠ eqv a), restrictDist U (D c) x) ≤
        ⨆ (b) (_ : b ≠ a), restrictDist U (D (eqv b)) x :=
      iSup₂_le fun c hca ↦ le_iSup_of_le (eqv.symm c)
        (by rw [Equiv.apply_symm_apply]; exact le_iSup (fun _ : eqv.symm c ≠ a ↦
          restrictDist U (D c) x) fun h ↦ hca (eqv.symm_apply_eq.mp h))
    exact hle hv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem iSupIndep_restrictDist_equiv {β : Type*} [Fintype β]
    (U : TopologicalSpace.Opens M) (D : β → Π x : M, Submodule ℝ (TangentSpace I x))
    (eqv : Fin (Fintype.card β) ≃ β) {x : U} (hInd : iSupIndep (fun b ↦ D b x.val)) :
    iSupIndep (fun a : Fin (Fintype.card β) ↦ restrictDist U (D (eqv a)) x) := by
  rw [iSupIndep_def]; intro a; rw [Submodule.disjoint_def]; intro v hv1 hv2
  rw [mem_restrictDist] at hv1
  have hle : (⨆ (b) (_ : b ≠ a), D (eqv b) x.val) ≤ ⨆ (c) (_ : c ≠ eqv a), D c x.val :=
    iSup₂_le fun b hba ↦ le_iSup_of_le (eqv b)
      (le_iSup (fun _ : eqv b ≠ eqv a ↦ D (eqv b) x.val) fun h ↦ hba (eqv.injective h))
  have h2 : v ∈ restrictDist U (fun y ↦ ⨆ (b) (_ : b ≠ a), D (eqv b) y) x := by
    simp_rw [restrictDist_iSup]; exact hv2
  have hv2' : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v ∈
      ⨆ (c) (_ : c ≠ eqv a), D c x.val := hle ((mem_restrictDist U _ x v).mp h2)
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
    (((Submodule.disjoint_def.mp (iSupIndep_def.mp hInd (eqv a))) _ hv1 hv2').trans
      (map_zero _).symm)

private theorem exists_chart_blockDiagonal_of_finite_involutive
    {U : TopologicalSpace.Opens M} {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀)
    {β : Type*} [Finite β] (D : β → Π x : M, Submodule ℝ (TangentSpace I x))
    (hIndep : ∀ x ∈ U, iSupIndep (fun b ↦ D b x)) (hTop : ∀ x ∈ U, (⨆ b, D b x) = ⊤)
    (hSmooth : ∀ b : β, ∃ k : ℕ, IsContMDiffDistribution I ∞ k
      (fun x : U ↦ ⨆ (c) (_ : c ≠ b), restrictDist U (D c) x))
    (hInv : ∀ b : β, IsInvolutiveDistribution I
      (fun x : U ↦ ⨆ (c) (_ : c ≠ b), restrictDist U (D c) x)) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (W : β → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ (U : Set M) ∧ iSupIndep W ∧ (⨆ b, W b) = ⊤ ∧
      (∀ x ∈ chart.source, ∀ b : β,
        (D b x).map (mvfderiv I chart x).toLinearMap = W b) ∧
      ∀ K : OperatorField I M, (∀ x ∈ U, ∀ b : β, ∀ w ∈ D b x, K x w ∈ D b x) →
        IsBlockDiagonalInChart K chart W := by
  classical
  let _ := Fintype.ofFinite β; let eqv := (Fintype.equivFin β).symm
  let D' : Fin (Fintype.card β) → Π x : U, Submodule ℝ (TangentSpace I x) :=
    fun b x ↦ restrictDist U (D (eqv b)) x
  have hCompl_eq := fun a ↦ restrictDist_iSup_ne_equiv U D eqv a
  have hTop_U : ∀ x : U, (⨆ b, D' b x) = ⊤ := fun x ↦ by
    have hDt : (⨆ c, D c x.val) = ⊤ := hTop x.val x.property
    rw [eqv.iSup_comp (g := fun c ↦ restrictDist U (D c) x), ← restrictDist_iSup,
      restrictDist_def, hDt]; ext v; simp
  obtain ⟨chart, W', hx₀c, hcU, hW'_indep, hW'_top, hchart_map, hBD⟩ :=
    exists_chart_blockDiagonal_of_iSupIndep_involutive hx₀ hIx₀ D'
      (fun x ↦ iSupIndep_restrictDist_equiv U D eqv (hIndep x.val x.property)) hTop_U
      (fun a ↦ hCompl_eq a ▸ hSmooth (eqv a)) (fun a ↦ hCompl_eq a ▸ hInv (eqv a))
  refine ⟨chart, fun b ↦ W' (eqv.symm b), hx₀c, hcU, hW'_indep.comp eqv.symm.injective,
    (eqv.symm.iSup_comp).trans hW'_top, fun x hxc b ↦ ?_, fun K hK x hxc b v hv ↦ ?_⟩
  · let xU : U := ⟨x, hcU hxc⟩; have hm := hchart_map xU hxc (eqv.symm b)
    have hres : (D' (eqv.symm b) xU).map
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU).toLinearMap = D b x := by
      simp only [D', Equiv.apply_symm_apply]; exact map_tangentSpaceOpenEquiv_restrictDist U _ xU
    rwa [hres] at hm
  · refine hBD K (fun xU c w hw ↦ ?_) x hxc (eqv.symm b) v hv
    rw [mem_restrictDist, ContinuousLinearEquiv.apply_symm_apply]
    exact hK xU.val xU.property (eqv c) _ ((mem_restrictDist U _ xU w).mp hw)

/-- **Simultaneous Block-Diagonalization (First Form).** Given pairwise commuting `𝒦` where
`𝒦 a₀` is Haantjes on open `U` with spectral decomposition, around every interior `x₀ ∈ U`
there is a local chart flattening those generalized eigenspaces and block-diagonalizing all
`𝒦 a`. -/
theorem exists_haantjesChart_of_commute [T2Space M]
    {α : Type*} {𝒦 : α → OperatorField I M} (a₀ : α)
    (hComm : ∀ a b, Commute (𝒦 a) (𝒦 b)) {U : Set M} (hU : IsOpen U)
    (hK₀ : IsHaantjesOperatorOn (𝒦 a₀) U) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x) = ⊤)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (V : ι → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ iSupIndep V ∧ (⨆ i, V i) = ⊤ ∧
      (∀ x ∈ chart.source, ∀ i : ι,
        (generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x).map
          (mvfderiv I chart x).toLinearMap = V i) ∧
      ∀ a : α, IsBlockDiagonalInChart (𝒦 a) chart V := by
  let D := fun i x ↦ generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x
  obtain ⟨W, hx₀W, hWU, _, _, hJ⟩ :=
    exists_open_restrictDist_spectral_smooth_involutive hU hK₀ hDistinct ρ hIndep hTop hx₀
  have hCompl : ∀ i : ι, (fun x : W ↦ ⨆ (j) (_ : j ≠ i), restrictDist W (D j) x) =
      restrictDist W (fun y ↦ ⨆ j ∈ ({i}ᶜ : Set ι), D j y) := fun i ↦ by
    ext x v; simp [restrictDist_iSup, Set.mem_compl_iff, Set.mem_singleton_iff]
  obtain ⟨chart, V, hx₀c, hcW, hInd, hT, hmap, hBD⟩ :=
    exists_chart_blockDiagonal_of_finite_involutive hx₀W hIx₀ D
      (fun x hx ↦ hIndep x (hWU hx)) (fun x hx ↦ hTop x (hWU hx))
      (fun i ↦ hCompl i ▸ (hJ ({i}ᶜ : Set ι)).1) (fun i ↦ hCompl i ▸ (hJ ({i}ᶜ : Set ι)).2)
  exact ⟨chart, V, hx₀c, hcW.trans hWU, hInd, hT, hmap, fun a ↦ hBD (𝒦 a) fun x _ i w hw ↦
    apply_mem_generalizedEigenDist_of_commute (lam i) (ρ i) (hComm a a₀) hw⟩

/-- Abelian Haantjes algebra corollary: a local Haantjes coordinate chart adapted to `K₀`. -/
theorem exists_haantjesCoordinates_of_isAbelian [T2Space M]
    {U : Set M} (hU : IsOpen U) {ℋ : HaantjesAlgebra I M} (hAb : ℋ.IsAbelian)
    {K₀ : OperatorField I M} (hK₀ : K₀ ∈ ℋ) {ι : Type*} [Finite ι]
    {lam : ι → C^∞⟮I, M; ℝ⟯} (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x)
    (ρ : ι → ℕ) (hIndep : ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist K₀ (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U, (⨆ i, generalizedEigenDist K₀ (lam i) (ρ i) x) = ⊤)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (V : ι → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ IsHaantjesCoordinates ℋ chart V ∧
      ∀ x ∈ chart.source, ∀ i : ι,
        (generalizedEigenDist K₀ (lam i) (ρ i) x).map
          (mvfderiv I chart x).toLinearMap = V i := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let 𝒦 : ↥ℋ → OperatorField I M := Subtype.val
  have hK₀' : IsHaantjesOperatorOn (𝒦 ⟨K₀, hK₀⟩) U :=
    (isHaantjesOperatorOn_iff K₀ U).mpr fun X Y x _ ↦ by
      rw [(isHaantjesOperator_iff K₀).mp (ℋ.isHaantjesOperator hK₀) X Y]; rfl
  obtain ⟨chart, V, hx₀c, hcU, hInd, hT, hmap, hBD⟩ := exists_haantjesChart_of_commute
    (⟨K₀, hK₀⟩ : ↥ℋ) (fun K₁ K₂ ↦ ℋ.isAbelian_iff.mp hAb K₁.val K₁.property K₂.val K₂.property)
    hU hK₀' hDistinct ρ hIndep hTop hx₀ hIx₀
  exact ⟨chart, V, hx₀c, hcU, ⟨⟨hInd, hT⟩, fun K hK ↦ hBD ⟨K, hK⟩⟩, hmap⟩

omit [FiniteDimensional ℝ E] in
/-- The joint generalized eigen-distribution `⨅ a, D^{(a)}_{idx a}(x)` (`eq:Va`). -/
def jointGeneralizedEigenDist {α : Type*} (𝒦 : α → OperatorField I M)
    {ι : α → Type*} (lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯) (ρ : (a : α) → ι a → ℕ)
    (idx : (a : α) → ι a) (x : M) : Submodule ℝ (TangentSpace I x) :=
  ⨅ a : α, generalizedEigenDist (𝒦 a) (lam a (idx a)) (ρ a (idx a)) x

omit [FiniteDimensional ℝ E] in
theorem jointGeneralizedEigenDist_def {α : Type*} (𝒦 : α → OperatorField I M)
    {ι : α → Type*} (lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯) (ρ : (a : α) → ι a → ℕ)
    (idx : (a : α) → ι a) (x : M) :
    jointGeneralizedEigenDist 𝒦 lam ρ idx x =
      ⨅ a : α, generalizedEigenDist (𝒦 a) (lam a (idx a)) (ρ a (idx a)) x := by rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_jointGeneralizedEigenDist {α : Type*} (𝒦 : α → OperatorField I M)
    {ι : α → Type*} (lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯) (ρ : (a : α) → ι a → ℕ)
    (idx : (a : α) → ι a) (x : M) (v : TangentSpace I x) :
    v ∈ jointGeneralizedEigenDist 𝒦 lam ρ idx x ↔
      ∀ a : α, v ∈ generalizedEigenDist (𝒦 a) (lam a (idx a)) (ρ a (idx a)) x := by
  rw [jointGeneralizedEigenDist_def, Submodule.mem_iInf]

/-- Every joint intersection of generalized eigen-distributions of Haantjes operators is
involutive on `U`. -/
theorem isInvolutiveDistributionOn_jointGeneralizedEigenDist [T2Space M]
    {α : Type*} {𝒦 : α → OperatorField I M} {U : Set M} (hU : IsOpen U)
    (hK : ∀ a, IsHaantjesOperatorOn (𝒦 a) U) {ι : α → Type*} [∀ a, Finite (ι a)]
    {lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ a i j, i ≠ j → ∀ x ∈ U, lam a i x ≠ lam a j x) (ρ : (a : α) → ι a → ℕ)
    (hIndep : ∀ a, ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x))
    (hTop : ∀ a, ∀ x ∈ U, (⨆ i, generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x) = ⊤)
    (idx : (a : α) → ι a) :
    IsInvolutiveDistributionOn I (jointGeneralizedEigenDist 𝒦 lam ρ idx) U :=
  isInvolutiveDistributionOn_iInf fun a ↦
    isInvolutiveDistributionOn_generalizedEigenDist hU (hK a) (hDistinct a) (ρ a)
      (hIndep a) (hTop a) (idx a)

/-- **Simultaneous Block-Diagonalization (Refinement Form, `th:HJ`, `eq:TVa`).** If pairwise
commuting Haantjes operators `𝒦 a` have joint intersections `V b` spanning `T_x M` whose
complementary sums are smooth and involutive, then every `V b` is involutive and around every
interior `x₀ ∈ U` a local chart flattens each `V b` and block-diagonalizes all `𝒦 a`. -/
theorem exists_haantjesChart_refinement [T2Space M]
    {α : Type*} {𝒦 : α → OperatorField I M} (hComm : ∀ a b, Commute (𝒦 a) (𝒦 b))
    {U : TopologicalSpace.Opens M} (hK : ∀ a, IsHaantjesOperatorOn (𝒦 a) (U : Set M))
    {ι : α → Type*} [∀ a, Finite (ι a)] {lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ a i j, i ≠ j → ∀ x ∈ U, lam a i x ≠ lam a j x) (ρ : (a : α) → ι a → ℕ)
    (hIndep : ∀ a, ∀ x ∈ U, iSupIndep (fun i ↦ generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x))
    (hTop : ∀ a, ∀ x ∈ U, (⨆ i, generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x) = ⊤)
    {β : Type*} [Finite β] (idx : β → (a : α) → ι a)
    (hV_indep : ∀ x ∈ U, iSupIndep (fun b ↦ jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x))
    (hV_top : ∀ x ∈ U, (⨆ b, jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x) = ⊤)
    (hV_smooth : ∀ b : β, ∃ k : ℕ, IsContMDiffDistribution I ∞ k (fun x : U ↦
      ⨆ (c) (_ : c ≠ b), restrictDist U (jointGeneralizedEigenDist 𝒦 lam ρ (idx c)) x))
    (hV_inv : ∀ b : β, IsInvolutiveDistribution I (fun x : U ↦
      ⨆ (c) (_ : c ≠ b), restrictDist U (jointGeneralizedEigenDist 𝒦 lam ρ (idx c)) x))
    {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) :
    (∀ b : β, IsInvolutiveDistributionOn I (jointGeneralizedEigenDist 𝒦 lam ρ (idx b))
      (U : Set M)) ∧
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (W : β → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ (U : Set M) ∧ iSupIndep W ∧ (⨆ b, W b) = ⊤ ∧
      (∀ x ∈ chart.source, ∀ b : β,
        (jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x).map
          (mvfderiv I chart x).toLinearMap = W b) ∧
      ∀ a : α, IsBlockDiagonalInChart (𝒦 a) chart W := by
  refine ⟨fun b ↦ isInvolutiveDistributionOn_jointGeneralizedEigenDist U.isOpen hK hDistinct ρ
    hIndep hTop (idx b), ?_⟩
  obtain ⟨chart, W, hx₀c, hcU, hInd, hT, hmap, hBD⟩ :=
    exists_chart_blockDiagonal_of_finite_involutive hx₀ hIx₀
      (fun b ↦ jointGeneralizedEigenDist 𝒦 lam ρ (idx b))
      hV_indep hV_top hV_smooth hV_inv
  refine ⟨chart, W, hx₀c, hcU, hInd, hT, hmap, fun a ↦ hBD (𝒦 a) fun x _ b w hw ↦ ?_⟩
  rw [mem_jointGeneralizedEigenDist] at hw ⊢
  exact fun d ↦ apply_mem_generalizedEigenDist_of_commute (lam d (idx b d)) (ρ d (idx b d))
    (hComm a d) (hw d)

end HaantjesCoordinatesTheorem

section PhaseSpaceWitness

/-- Standard canonical basis of the symplectic phase space `ℝⁿ × ℝⁿ`. -/
def phaseSpaceStdBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Unfolding lemma for `phaseSpaceStdBasis`. -/
theorem phaseSpaceStdBasis_def (n : ℕ) :
    phaseSpaceStdBasis n =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by rfl

/-- Left basis vectors of `phaseSpaceStdBasis n` are `(e_i, 0)`. -/
theorem phaseSpaceStdBasis_inl (n : ℕ) (i : Fin n) :
    phaseSpaceStdBasis n (Sum.inl i) = (EuclideanSpace.single i (1 : ℝ), 0) := by
  ext k <;> simp [phaseSpaceStdBasis_def, Module.Basis.prod_apply, EuclideanSpace.basisFun_apply]

/-- Right basis vectors of `phaseSpaceStdBasis n` are `(0, e_i)`. -/
theorem phaseSpaceStdBasis_inr (n : ℕ) (i : Fin n) :
    phaseSpaceStdBasis n (Sum.inr i) = (0, EuclideanSpace.single i (1 : ℝ)) := by
  ext k <;> simp [phaseSpaceStdBasis_def, Module.Basis.prod_apply, EuclideanSpace.basisFun_apply]

/-- The `a`-th canonical conjugate coordinate 2-plane `span {∂_{q^a}, ∂_{p_a}}` in `ℝⁿ × ℝⁿ`. -/
def phaseSpaceBlock (n : ℕ) (a : Fin n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {phaseSpaceStdBasis n (Sum.inl a), phaseSpaceStdBasis n (Sum.inr a)}

theorem phaseSpaceBlock_def (n : ℕ) (a : Fin n) :
    phaseSpaceBlock n a = Submodule.span ℝ
      {phaseSpaceStdBasis n (Sum.inl a), phaseSpaceStdBasis n (Sum.inr a)} := by rfl

/-- The global identity coordinate chart on `EuclideanSpace ℝ (Fin n) × ℝⁿ`. -/
def stdPhaseSpaceChart (n : ℕ) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞ where
  toPartialEquiv := PartialEquiv.refl _
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_id
  contMDiffOn_invFun := contMDiffOn_id

theorem stdPhaseSpaceChart_def (n : ℕ) : (stdPhaseSpaceChart n :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = id := by rfl

private theorem stdPhaseSpaceChart_mvfderiv (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (stdPhaseSpaceChart n) x u =
      (NormedSpace.fromTangentSpace x u :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, stdPhaseSpaceChart_def, mfderiv_id]; rfl

private theorem diagonalOperator_apply_fromTangentSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) (i : ι) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (diagonalOperator b lam x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i))) =
      lam i x • b i :=
  diagonalOperator_apply_basis b lam x i

/-- Standard coordinates on `ℝⁿ × ℝⁿ` form diagonal coordinates for
`phaseSpaceHaantjesAlgebra n`. -/
theorem isDiagonalCoordinates_phaseSpace (n : ℕ) :
    IsDiagonalCoordinates (phaseSpaceHaantjesAlgebra n) (stdPhaseSpaceChart n)
      (phaseSpaceStdBasis n) := by
  intro K hK x _ a v hv
  rw [← (phaseSpaceHaantjesAlgebra n).mem_toSubalgebra] at hK; rcases hK with ⟨lam, rfl⟩
  have hKeq : ∀ y w,
      diagonalOperator ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (Sum.elim lam lam) y w =
      diagonalOperator (phaseSpaceStdBasis n) (Sum.elim lam lam) y w := fun _ _ ↦ rfl
  rw [stdPhaseSpaceChart_mvfderiv, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, hveq⟩
  have hv' : v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (c • phaseSpaceStdBasis n a) :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm_apply_apply v).symm.trans
      (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm hveq.symm)
  rw [stdPhaseSpaceChart_mvfderiv, hKeq, hv', map_smul, map_smul, map_smul,
    diagonalOperator_apply_fromTangentSpace, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Standard coordinates on `ℝⁿ × ℝⁿ` are Darboux–Haantjes coordinates for
`phaseSpaceHaantjesAlgebra n` adapted to `phaseSpaceBlock n`. -/
theorem isDarbouxHaantjesCoordinates_phaseSpace (n : ℕ) :
    IsDarbouxHaantjesCoordinates
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
      (phaseSpaceHaantjesAlgebra n) (stdPhaseSpaceChart n)
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (phaseSpaceBlock n) := by
  rw [isDarbouxHaantjesCoordinates_iff]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [iSupIndep_def]; intro a; rw [Submodule.disjoint_def]; intro v hv1 hv2
    rw [phaseSpaceBlock_def, Submodule.mem_span_pair] at hv1; rcases hv1 with ⟨c₁, c₂, hveq⟩
    have hvan : ∀ d : Fin n ⊕ Fin n, (d = Sum.inl a ∨ d = Sum.inr a) →
        (⨆ (c) (_ : c ≠ a), phaseSpaceBlock n c) ≤
          LinearMap.ker ((phaseSpaceStdBasis n).coord d) := fun d hd ↦
      iSup₂_le fun c hca ↦ Submodule.span_le.mpr <| by
        rintro _ (rfl | rfl) <;> rcases hd with rfl | rfl <;>
          simp [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self, hca]
    have hc1 := hvan (Sum.inl a) (Or.inl rfl) hv2
    have hc2 := hvan (Sum.inr a) (Or.inr rfl) hv2
    rw [← hveq, LinearMap.mem_ker, map_add, map_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, (phaseSpaceStdBasis n).repr_self,
      (phaseSpaceStdBasis n).repr_self] at hc1 hc2
    simp only [Finsupp.single_eq_same, Finsupp.single_apply, smul_eq_mul, mul_one] at hc1 hc2
    have h01 : c₁ = 0 := by simpa using hc1
    have h02 : c₂ = 0 := by simpa using hc2
    rw [← hveq, h01, h02, zero_smul, zero_smul, add_zero]
  · rw [eq_top_iff]; intro v _; rw [← (phaseSpaceStdBasis n).sum_repr v]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rcases j with a | a
    · exact Submodule.mem_iSup_of_mem a
        (by rw [phaseSpaceBlock_def]; exact Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.mem_iSup_of_mem a
        (by rw [phaseSpaceBlock_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro K hK x _ a v hv
    rw [← (phaseSpaceHaantjesAlgebra n).mem_toSubalgebra] at hK; rcases hK with ⟨lam, rfl⟩
    have hKeq : ∀ y w,
        diagonalOperator ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (Sum.elim lam lam) y w =
        diagonalOperator (phaseSpaceStdBasis n) (Sum.elim lam lam) y w := fun _ _ ↦ rfl
    rw [stdPhaseSpaceChart_mvfderiv, phaseSpaceBlock_def, Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, hveq⟩
    have hv' : v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (c₁ • phaseSpaceStdBasis n (Sum.inl a) + c₂ • phaseSpaceStdBasis n (Sum.inr a)) :=
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm_apply_apply v).symm.trans
        (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm hveq.symm)
    rw [stdPhaseSpaceChart_mvfderiv, phaseSpaceBlock_def, hKeq, hv', map_add, map_add, map_smul,
      map_smul, map_smul, map_smul, map_add, map_smul, map_smul,
      diagonalOperator_apply_fromTangentSpace, diagonalOperator_apply_fromTangentSpace,
      Sum.elim_inl, Sum.elim_inr]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert _ _))))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
  · intro x _ v w
    have hev := TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (stdPhaseSpaceChart n) x v w
    conv_lhs at hev =>
      rw [stdPhaseSpaceChart_def]; simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    exact hev

end PhaseSpaceWitness

end Haantjes

module

public import PaperLib.Analysis.Quaternion.Fredholm
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Analysis.Contour.Cycle.Grid

/-!
# Quaternionic Riesz Sphere Projections and Spectral Decomposition

For a bounded right $\mathbb{H}$-linear operator `A : V →L[ℍᵐᵒᵖ] V` on a right quaternionic
Banach space $V$ and an isolated axial $2$-sphere $[q] \subseteq \sigma_S(A)$
(`Quaternion.IsIsolatedAxialSphere A q`), this module constructs the quaternionic Riesz spectral
projection `Quaternion.rieszSphereProjection A q : V →L[ℍᵐᵒᵖ] V` by complexifying onto the
canonical slice `SliceComplex stdI V`, forming the Dunford–Riesz projection
`LinearPMap.rieszProjection` around $\{z_q, \bar{z}_q\}$, proving its symmetry under the
orthogonal slice conjugation `SliceComplex.flipByConjJ`, and lifting it back to `V →L[ℍᵐᵒᵖ] V`.

It establishes the core structural properties of quaternionic Riesz projections
(Colombo–Gantner–Kimsey 2018, Baloudi–Jeribi–Zmouli 2024):

- **Idempotence, commutation, and invariance** (`rieszSphereProjection_mul_self`,
  `commute_rieszSphereProjection`, `rieszSphereProjection_ne_zero`,
  `isClosed_range_rieszSphereProjection`, `isClosed_ker_rieszSphereProjection`): $P_{[q]}$ is a
  nonzero bounded idempotent commuting with $A$ with closed $A$-invariant range and kernel.
- **Spectral splitting** (`sSpectrum_eq_union_of_isIdempotentElem_commute`): for any bounded
  idempotent `P : V →L[ℍᵐᵒᵖ] V` commuting with `A`,
  $\sigma_S(A) = \sigma_S(A|_{\mathrm{ran}\,P}) \cup \sigma_S(A|_{\ker P})$.
- **Perturbation invertibility** (`isUnit_sQuadraticPencil_add_rieszSphereProjection`,
  `isUnit_sQuadraticPencil_add_correction_rieszSphereProjection`): for an isolated sphere $[q]$,
  $Q_q(A + P_{[q]}) = Q_q(A) + [2A + (1 - 2\mathrm{Re}(q))\mathrm{id}]P_{[q]}$ is invertible.
- **Finite-rank / Weyl equivalence** (`hasFiniteRange_rieszSphereProjection_iff_isWeylLinearMap`):
  for an isolated sphere $[q]$, $P_{[q]}$ has finite rank if and only if $Q_q(A)$ is Weyl.

## Main declarations

- `Quaternion.IsIsolatedAxialSphere`: predicate for $[q]$ being an isolated axial $2$-sphere of
  $\sigma_S(A)$.
- `Quaternion.rieszSphereProjection`: the quaternionic Riesz projection
  $P_{[q]} \in \mathcal{B}(V)$.
- `Quaternion.sSpectrum_eq_union_of_isIdempotentElem_commute`: spectral splitting along commuting
  idempotents.
- `Quaternion.isUnit_sQuadraticPencil_add_rieszSphereProjection`: invertibility after Riesz
  perturbation.
- `Quaternion.hasFiniteRange_rieszSphereProjection_iff_isWeylLinearMap`: finite-rank/Weyl
  equivalence.

## References

* Mohamed Ali Dbeibia, *A note on the Browder S-spectrum of a bounded quaternionic operator*,
  arXiv:2609.10616 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Metric Set Submodule TauCeti.Contour Topology
open scoped Quaternion

namespace Quaternion

/-! ### 1. Isolated axial 2-spheres and slice spectral cycles -/

section IsolatedSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- An axial $2$-sphere $[q]$ is an **isolated sphere** of $\sigma_S(A)$ if $q \in \sigma_S(A)$
and $[q]$ is open in $\sigma_S(A)$, i.e. $U \cap \sigma_S(A) = [q]$ for some open
$U \subseteq \mathbb{H}$. -/
def IsIsolatedAxialSphere (A : V →L[ℍᵐᵒᵖ] V) (q : ℍ) : Prop :=
  q ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ∧
    ∃ U : Set ℍ, IsOpen U ∧ U ∩ sSpectrum (V →L[ℍᵐᵒᵖ] V) A = sAxialSphere q

/-- Definitional unfolding of `Quaternion.IsIsolatedAxialSphere`. -/
theorem isIsolatedAxialSphere_def (A : V →L[ℍᵐᵒᵖ] V) (q : ℍ) :
    IsIsolatedAxialSphere A q = (q ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ∧
      ∃ U : Set ℍ, IsOpen U ∧ U ∩ sSpectrum (V →L[ℍᵐᵒᵖ] V) A = sAxialSphere q) := rfl

/-- Characterization of `Quaternion.IsIsolatedAxialSphere`. -/
@[simp]
theorem isIsolatedAxialSphere_iff (A : V →L[ℍᵐᵒᵖ] V) (q : ℍ) :
    IsIsolatedAxialSphere A q ↔ q ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ∧
      ∃ U : Set ℍ, IsOpen U ∧ U ∩ sSpectrum (V →L[ℍᵐᵒᵖ] V) A = sAxialSphere q := Iff.rfl

theorem IsIsolatedAxialSphere.mem_sSpectrum {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) : q ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A := hq.1

theorem IsIsolatedAxialSphere.of_mem_sAxialSphere {A : V →L[ℍᵐᵒᵖ] V} {p q : ℍ}
    (hp : p ∈ sAxialSphere q) (hq : IsIsolatedAxialSphere A q) :
    IsIsolatedAxialSphere A p :=
  ⟨isAxiallySymmetric_sSpectrum A hq.1 hp, by
    simpa only [sAxialSphere_eq_of_mem hp] using hq.2⟩

/-- Canonical upper-half-plane complex representative `q.re + i ‖q.im‖` of `[q]`. -/
def sliceRep (q : ℍ) : ℂ := ⟨q.re, ‖q.im‖⟩

@[simp]
theorem sliceRep_re (q : ℍ) : (sliceRep q).re = q.re := rfl

@[simp]
theorem sliceRep_im (q : ℍ) : (sliceRep q).im = ‖q.im‖ := rfl

/-- The complex conjugate pair `{sliceRep q, star (sliceRep q)} ⊆ ℂ` representing `[q]` on a
slice. -/
def sliceSphereSet (q : ℍ) : Set ℂ := {sliceRep q, star (sliceRep q)}

theorem sliceRep_mem_sliceSphereSet (q : ℍ) : sliceRep q ∈ sliceSphereSet q :=
  Set.mem_insert _ _

theorem star_sliceRep_mem_sliceSphereSet (q : ℍ) : star (sliceRep q) ∈ sliceSphereSet q :=
  Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem star_mem_sliceSphereSet_iff {q z : ℂ} :
    star z ∈ ({q, star q} : Set ℂ) ↔ z ∈ ({q, star q} : Set ℂ) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (h | h)
  · exact Or.inr (star_injective (by simpa [star_star] using h))
  · exact Or.inl (star_injective h)
  · exact Or.inr (congrArg star h)
  · exact Or.inl (by rw [h, star_star])

theorem sliceSphereSet_eq_of_mem_sAxialSphere {p q : ℍ} (hp : p ∈ sAxialSphere q) :
    sliceSphereSet p = sliceSphereSet q := by
  obtain ⟨hre, him⟩ := mem_sAxialSphere_iff_re_eq_and_norm_im_eq.mp hp
  have hrep : sliceRep p = sliceRep q := Complex.ext hre him
  simp only [sliceSphereSet, hrep]

theorem sliceEmbed_mem_sAxialSphere_iff (I : imaginaryUnitSphere) (q : ℍ) (z : ℂ) :
    sliceEmbed I.val z ∈ sAxialSphere q ↔ z ∈ sliceSphereSet q := by
  rw [mem_sAxialSphere_iff_re_eq_and_norm_im_eq, re_sliceEmbed I.property, im_sliceEmbed I.property,
    norm_smul, Real.norm_eq_abs, I.property.2, mul_one, sliceSphereSet]
  constructor
  · rintro ⟨hre, him⟩
    rcases abs_eq (norm_nonneg q.im) |>.mp him with h | h
    · exact Or.inl (Complex.ext hre h)
    · exact Or.inr (Complex.ext hre (by simpa using h))
  · rintro (rfl | rfl)
    · exact ⟨rfl, abs_of_nonneg (norm_nonneg q.im)⟩
    · exact ⟨rfl, by simp [abs_of_nonneg (norm_nonneg q.im)]⟩

theorem preimage_sliceEmbed_sAxialSphere (I : imaginaryUnitSphere) (q : ℍ) :
    sliceEmbed I.val ⁻¹' sAxialSphere q = sliceSphereSet q := by
  ext z
  exact sliceEmbed_mem_sAxialSphere_iff I q z

end IsolatedSphere

section SliceCycle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

omit [CompleteSpace V] in
private theorem sliceSphereSet_subset_spectrum_liftCLM {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    sliceSphereSet q ⊆ spectrum ℂ (SliceComplex.liftCLM stdI A) := by
  intro z hz
  rw [← mem_sSpectrum_sliceEmbed_stdI_iff]
  exact isAxiallySymmetric_sSpectrum A hq.1
    ((sliceEmbed_mem_sAxialSphere_iff stdI q z).mpr hz)

private theorem isClosed_spectrum_sdiff_sliceSphereSet {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    IsClosed (spectrum ℂ (SliceComplex.liftCLM stdI A) \ sliceSphereSet q) := by
  obtain ⟨U, hU, hUeq⟩ := hq.2
  have hpre : spectrum ℂ (SliceComplex.liftCLM stdI A) \ sliceSphereSet q =
      spectrum ℂ (SliceComplex.liftCLM stdI A) ∩ ((sliceEmbed stdI.val) ⁻¹' U)ᶜ := by
    ext z
    constructor
    · rintro ⟨hz, hnot⟩
      refine ⟨hz, fun hzU ↦ hnot ?_⟩
      rw [← mem_sSpectrum_sliceEmbed_stdI_iff] at hz
      exact (sliceEmbed_mem_sAxialSphere_iff stdI q z).mp (hUeq ▸ ⟨hzU, hz⟩)
    · rintro ⟨hz, hzU⟩
      refine ⟨hz, fun hmem ↦ hzU ?_⟩
      have hax : sliceEmbed stdI.val z ∈ sAxialSphere q :=
        (sliceEmbed_mem_sAxialSphere_iff stdI q z).mpr hmem
      exact (hUeq ▸ hax).1
  rw [hpre]
  have hU_closed : IsClosed ((sliceEmbed stdI.val ⁻¹' U)ᶜ : Set ℂ) :=
    (hU.preimage (continuous_sliceEmbed stdI.val)).isClosed_compl
  have hspec_closed : IsClosed (spectrum ℂ (SliceComplex.liftCLM stdI A)) := by
    have heq : spectrum ℂ (SliceComplex.liftCLM stdI A) =
        (sliceEmbed stdI.val) ⁻¹' sSpectrum (V →L[ℍᵐᵒᵖ] V) A := by
      ext z
      exact (mem_sSpectrum_sliceEmbed_stdI_iff A z).symm
    rw [heq]
    exact (isClosed_sSpectrum_clm A).preimage (continuous_sliceEmbed stdI.val)
  exact hspec_closed.inter hU_closed

theorem exists_isSpectralCycle_sliceSphereSet {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    ∃ C : Cycle,
      ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).IsSpectralCycle
        (sliceSphereSet q) C := by
  set T := SliceComplex.liftCLM stdI A
  set Tp := T.toLinearMap.toPMap ⊤
  have hspec_eq : Tp.spectrum = spectrum ℂ T := ContinuousLinearMap.spectrum_toPMap_top T
  have hW_sub : sliceSphereSet q ⊆ Tp.spectrum := by
    rw [hspec_eq]
    exact sliceSphereSet_subset_spectrum_liftCLM hq
  have hW_comp : IsCompact (sliceSphereSet q) :=
    (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  have hsdiff_closed : IsClosed (Tp.spectrum \ sliceSphereSet q) := by
    rw [hspec_eq]
    exact isClosed_spectrum_sdiff_sliceSphereSet hq
  set G := (Tp.spectrum \ sliceSphereSet q)ᶜ
  have hG : IsOpen G := hsdiff_closed.isOpen_compl
  have hWG : sliceSphereSet q ⊆ G := fun z hz h ↦ h.2 hz
  obtain ⟨C, hC_G, hC_null, hC_wind⟩ := hW_comp.exists_cycle_windingNumber_eq_one hG hWG
  refine ⟨C, ?_⟩
  exact
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
        have hzG : z ∈ G := (Cycle.isIn_iff.mp hC_G hz).1
        have hzW : z ∉ sliceSphereSet q := (Cycle.isIn_iff.mp hC_G hz).2
        by_contra hnot
        have hz_spec : z ∈ Tp.spectrum := (LinearPMap.mem_spectrum_iff Tp z).mpr hnot
        exact hzG ⟨hz_spec, hzW⟩
      subset_spectrum := hW_sub
      isCompact := hW_comp
      isClosed_sdiff := hsdiff_closed
      windingNumber_eq_one := hC_wind
      windingNumber_eq_zero := fun z hz ↦ Cycle.isNullHomologous_iff.mp hC_null z (by
        intro hGmem
        exact hGmem hz) }

end SliceCycle

/-! ### 2. Conjugation symmetry of the slice Riesz projection and quaternionic lift -/

section RieszLift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

private lemma conjJ_conjJ (x : SliceComplex stdI V) :
    SliceComplex.conjJ stdI stdJ (SliceComplex.conjJ stdI stdJ x) = -x := by
  have h := DFunLike.congr_fun (SliceComplex.conjJ_comp_conjJ stdI stdJ) x
  simpa only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_id',
    id_eq] using h

private lemma conjJ_comm_of_flipByConjJ_eq_apply
    {T : SliceComplex stdI V →L[ℂ] SliceComplex stdI V}
    (hT : SliceComplex.flipByConjJ stdI inner_stdI_stdJ T = T) (u : SliceComplex stdI V) :
    SliceComplex.conjJ stdI stdJ (T u) = T (SliceComplex.conjJ stdI stdJ u) := by
  have h1 := DFunLike.congr_fun hT (SliceComplex.conjJ stdI stdJ u)
  simp only [SliceComplex.flipByConjJ_apply, conjJ_conjJ, map_neg, neg_neg] at h1
  exact h1

private lemma sub_smul_conjJ_eq {T : SliceComplex stdI V →L[ℂ] SliceComplex stdI V}
    (hT : SliceComplex.flipByConjJ stdI inner_stdI_stdJ T = T) (z : ℂ)
    (u : SliceComplex stdI V) :
    (z • 1 - T) (SliceComplex.conjJ stdI stdJ u) =
      SliceComplex.conjJ stdI stdJ ((star z • 1 - T) u) := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub,
    SliceComplex.conjJ_smul_complex stdI inner_stdI_stdJ, star_star,
    conjJ_comm_of_flipByConjJ_eq_apply hT u]

private lemma flipByConjJ_flipByConjJ (T : SliceComplex stdI V →L[ℂ] SliceComplex stdI V) :
    SliceComplex.flipByConjJ stdI inner_stdI_stdJ
      (SliceComplex.flipByConjJ stdI inner_stdI_stdJ T) = T := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [SliceComplex.flipByConjJ_apply, map_neg, neg_neg, conjJ_conjJ]

section CompleteLift

variable [CompleteSpace V]

theorem flipByConjJ_rieszProjection_eq {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} {C : Cycle}
    (hC : ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).IsSpectralCycle
      (sliceSphereSet q) C) :
    SliceComplex.flipByConjJ stdI inner_stdI_stdJ
        (((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).rieszProjection C) =
      ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).rieszProjection C := by
  set E := SliceComplex stdI V
  set T := SliceComplex.liftCLM stdI A
  set Tp := T.toLinearMap.toPMap ⊤
  set P₁ := Tp.rieszProjection C
  set P₂ := SliceComplex.flipByConjJ stdI inner_stdI_stdJ P₁
  have hP₁_idem : P₁ * P₁ = P₁ := LinearPMap.rieszProjection_mul_self hC
  have hP₂_idem : P₂ * P₂ = P₂ := by
    rw [← SliceComplex.flipByConjJ_mul, hP₁_idem]
  have hP₁_comm_T : P₁ * T = T * P₁ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hcomm := LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
      (⟨x, trivial⟩ : Tp.domain)
    have h1 : Tp ⟨x, trivial⟩ = T x := rfl
    have h2 : Tp ⟨P₁ x, LinearPMap.rieszProjection_mem_domain hC.isIn_resolventSet x⟩ =
        T (P₁ x) := rfl
    change P₁ (T x) = T (P₁ x)
    rw [← h1, ← h2]
    exact hcomm
  have hP₂_comm_T : P₂ * T = T * P₂ := by
    have hflip := congrArg (SliceComplex.flipByConjJ stdI inner_stdI_stdJ) hP₁_comm_T
    rwa [SliceComplex.flipByConjJ_mul, SliceComplex.flipByConjJ_mul,
      SliceComplex.flipByConjJ_liftCLM] at hflip
  have hP₂_comm_P₁ : P₂ * P₁ = P₁ * P₂ := by
    rw [show P₁ = Tp.rieszProjection C from rfl, LinearPMap.rieszProjection_def,
      LinearPMap.rieszIntegral_def, mul_smul_comm, smul_mul_assoc]
    congr 1
    have hcont : ContinuousOn (fun s ↦ (1 : ℂ) • Tp.resolvent s) (Cycle.trace C) :=
      (Tp.analyticOnNhd_resolvent.continuousOn.mono
        (Cycle.isIn_iff.mp hC.isIn_resolventSet)).const_smul (1 : ℂ)
    have hL := Cycle.integral_comp_comm (f := fun s ↦ (1 : ℂ) • Tp.resolvent s)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
      (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) P₂)
    have hR := Cycle.integral_comp_comm (f := fun s ↦ (1 : ℂ) • Tp.resolvent s)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip P₂)
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hL hR
    change ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) P₂)
        (Cycle.integral (fun s ↦ (1 : ℂ) • Tp.resolvent s) C) =
      Cycle.integral (fun s ↦ (1 : ℂ) • Tp.resolvent s) C * P₂
    rw [← hL, ← hR]
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs_res := Cycle.isIn_iff.mp hC.isIn_resolventSet hs
    have hres_unit : IsUnit (s • 1 - T) := by
      have hnot : s ∉ Tp.spectrum := fun hmem ↦ (LinearPMap.mem_spectrum_iff Tp s).mp hmem hs_res
      rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum.mem_iff, not_not,
        Algebra.algebraMap_eq_smul_one] at hnot
      exact hnot
    have hres_eq : Tp.resolvent s = ((hres_unit.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
      have hresAt : Tp.IsResolventAt s ((hres_unit.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) :=
        IsUnit.isResolventAt_toPMap_top (by simpa [resolventSet, spectrum.mem_iff,
          Algebra.algebraMap_eq_smul_one] using hres_unit)
      exact LinearPMap.resolvent_eq_of_isResolventAt hresAt
    rw [one_smul, hres_eq]
    have hcomm_sub : P₂ * (s • 1 - T) = (s • 1 - T) * P₂ := by
      rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
        hP₂_comm_T]
    have hinv := hres_unit.unit.mul_inv
    have hinv' := hres_unit.unit.inv_mul
    calc P₂ * ↑hres_unit.unit⁻¹
        = (↑hres_unit.unit⁻¹ * ↑hres_unit.unit) * (P₂ * ↑hres_unit.unit⁻¹) := by
            rw [hinv', one_mul]
      _ = ↑hres_unit.unit⁻¹ * ((s • 1 - T) * P₂) * ↑hres_unit.unit⁻¹ := by
            simp only [mul_assoc, hres_unit.unit_spec]
      _ = ↑hres_unit.unit⁻¹ * (P₂ * (s • 1 - T)) * ↑hres_unit.unit⁻¹ := by
            rw [hcomm_sub]
      _ = (↑hres_unit.unit⁻¹ * P₂) * (↑hres_unit.unit * ↑hres_unit.unit⁻¹) := by
            simp only [mul_assoc, hres_unit.unit_spec]
      _ = ↑hres_unit.unit⁻¹ * P₂ := by rw [hinv, mul_one]
  set Q := P₁ * (1 - P₂)
  have hQ_idem : Q * Q = Q := by
    have hc : Commute (1 - P₂) P₁ :=
      (Commute.one_left P₁).sub_left (show Commute P₂ P₁ from hP₂_comm_P₁)
    have h12 : (1 - P₂) * (1 - P₂) = 1 - P₂ := by
      calc (1 - P₂) * (1 - P₂) = (1 - P₂) * 1 - (1 - P₂) * P₂ := mul_sub _ _ _
        _ = 1 - P₂ - (P₂ - P₂ * P₂) := by rw [mul_one, sub_mul, one_mul]
        _ = 1 - P₂ := by rw [hP₂_idem, sub_self, sub_zero]
    calc P₁ * (1 - P₂) * (P₁ * (1 - P₂))
        = P₁ * ((1 - P₂) * P₁) * (1 - P₂) := by simp only [mul_assoc]
      _ = P₁ * (P₁ * (1 - P₂)) * (1 - P₂) := by rw [hc.eq]
      _ = (P₁ * P₁) * ((1 - P₂) * (1 - P₂)) := by simp only [mul_assoc]
      _ = P₁ * (1 - P₂) := by rw [hP₁_idem, h12]
  have hQ_comm_T : Q * T = T * Q := by
    have h1P₂ : (1 - P₂) * T = T * (1 - P₂) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hP₂_comm_T]
    calc P₁ * (1 - P₂) * T = P₁ * ((1 - P₂) * T) := mul_assoc _ _ _
      _ = P₁ * (T * (1 - P₂)) := by rw [h1P₂]
      _ = (P₁ * T) * (1 - P₂) := (mul_assoc _ _ _).symm
      _ = (T * P₁) * (1 - P₂) := by rw [hP₁_comm_T]
      _ = T * (P₁ * (1 - P₂)) := mul_assoc _ _ _
  have hQ_range_closed : IsClosed (LinearMap.range Q.toLinearMap : Set E) := by
    have heq : (LinearMap.range Q.toLinearMap : Set E) = {x : E | Q x = x} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact DFunLike.congr_fun hQ_idem y
      · intro hx
        exact ⟨x, hx⟩
    rw [heq]
    exact isClosed_eq Q.continuous continuous_id
  set M := LinearMap.range Q.toLinearMap
  have : CompleteSpace M := hQ_range_closed.completeSpace_coe
  have hTM_mem : ∀ y : M, T (y : E) ∈ M := fun y ↦ by
    obtain ⟨u, hu⟩ := y.property
    have hu' : Q u = (y : E) := hu
    refine ⟨T u, ?_⟩
    have h1 : Q (T u) = T (Q u) := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hQ_comm_T u
    change Q (T u) = T (y : E)
    rw [h1, hu']
  let T_M : M →L[ℂ] M := (T.comp M.subtypeL).codRestrict M hTM_mem
  have hspec_empty : spectrum ℂ T_M = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false, spectrum.mem_iff, not_not,
      Algebra.algebraMap_eq_smul_one]
    by_cases hzW : z ∈ sliceSphereSet q
    · have hstar_mem : star z ∈ sliceSphereSet q := star_mem_sliceSphereSet_iff.mpr hzW
      have hstar_res :
          star z ∈ (Tp.spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
        by_contra hnot
        have hmem : star z ∈ (Tp.spectralPartOnKer hC.isIn_resolventSet).spectrum :=
          (LinearPMap.mem_spectrum_iff _ _).mpr hnot
        rw [LinearPMap.spectrum_spectralPartOnKer hC] at hmem
        exact hmem.2 hstar_mem
      set R_N := (Tp.spectralPartOnKer hC.isIn_resolventSet).resolvent (star z)
      have hconj_ker : ∀ y : M, SliceComplex.conjJ stdI stdJ (y : E) ∈
          LinearMap.ker P₁.toLinearMap := fun y ↦ by
        obtain ⟨u, hu⟩ := y.property
        have hyP₂ : P₂ (y : E) = 0 := by
          have : P₂ (Q u) = 0 := by
            change (P₂ * (P₁ * (1 - P₂))) u = 0
            rw [← mul_assoc, hP₂_comm_P₁, mul_assoc, mul_sub, mul_one, hP₂_idem, sub_self,
              mul_zero, zero_apply]
          rw [← hu]
          exact this
        have h1 : SliceComplex.conjJ stdI stdJ (P₁ (SliceComplex.conjJ stdI stdJ (y : E))) =
            0 := by
          simpa [P₂, SliceComplex.flipByConjJ_apply] using hyP₂
        have h2 := congrArg (SliceComplex.conjJ stdI stdJ) h1
        rw [map_zero, conjJ_conjJ, neg_eq_zero] at h2
        exact h2
      have hM_sub_P₁ : ∀ y : M, P₁ (y : E) = (y : E) := fun y ↦ by
        obtain ⟨u, hu⟩ := y.property
        rw [← hu]
        change (P₁ * (P₁ * (1 - P₂))) u = (P₁ * (1 - P₂)) u
        rw [← mul_assoc, hP₁_idem]
      have hM_sub_P₂ : ∀ y : M, P₂ (y : E) = 0 := fun y ↦ by
        obtain ⟨u, hu⟩ := y.property
        rw [← hu]
        change (P₂ * (P₁ * (1 - P₂))) u = 0
        rw [← mul_assoc, hP₂_comm_P₁, mul_assoc, mul_sub, mul_one, hP₂_idem, sub_self,
          mul_zero, zero_apply]
      let f_aux : M → E := fun y ↦
        -(SliceComplex.conjJ stdI stdJ (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E),
          hconj_ker y⟩).val)
      have hf_mem : ∀ y : M, f_aux y ∈ M := fun y ↦ by
        set u := (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩).val
        have hu_ker : P₁ u = 0 := (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩).property
        have hw_P₂ : P₂ (f_aux y) = 0 := by
          dsimp only [f_aux, P₂]
          change -(SliceComplex.conjJ stdI stdJ (P₁ (SliceComplex.conjJ stdI stdJ
            (-(SliceComplex.conjJ stdI stdJ u))))) = 0
          rw [map_neg, conjJ_conjJ, neg_neg]
          rw [hu_ker, map_zero, neg_zero]
        have hw_eq : (z • 1 - T) (f_aux y) = (y : E) := by
          have hRN_eq : (star z • 1 - T) u = SliceComplex.conjJ stdI stdJ (y : E) := by
            have hsm := congrArg Subtype.val
              (LinearPMap.smul_sub_apply_resolvent hstar_res
                ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩)
            rw [Submodule.coe_sub, SetLike.val_smul,
              LinearPMap.coe_spectralPartOnKer_apply] at hsm
            exact hsm
          calc (z • 1 - T) (f_aux y)
              = -((z • 1 - T) (SliceComplex.conjJ stdI stdJ u)) := by
                  change (z • 1 - T) (-(SliceComplex.conjJ stdI stdJ u)) = _
                  rw [map_neg]
            _ = -(SliceComplex.conjJ stdI stdJ ((star z • 1 - T) u)) := by
                  rw [sub_smul_conjJ_eq (SliceComplex.flipByConjJ_liftCLM stdI inner_stdI_stdJ A)]
            _ = -(SliceComplex.conjJ stdI stdJ (SliceComplex.conjJ stdI stdJ (y : E))) := by
                  rw [hRN_eq]
            _ = (y : E) := by rw [conjJ_conjJ, neg_neg]
        have hP₁w : P₁ (f_aux y) = f_aux y := by
          have hdiff_sub : (z • 1 - T) (f_aux y - P₁ (f_aux y)) = 0 := by
            have hcomm1 : (z • 1 - T) (P₁ (f_aux y)) = P₁ ((z • 1 - T) (f_aux y)) := by
              simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
              have hPT := DFunLike.congr_fun hP₁_comm_T (f_aux y)
              simp only [mul_apply_eq_comp] at hPT
              rw [hPT]
            rw [map_sub, hcomm1, hw_eq, hM_sub_P₁ y, sub_self]
          have hP₂diff : P₂ (f_aux y - P₁ (f_aux y)) = 0 := by
            have h21 : P₂ (P₁ (f_aux y)) = P₁ (P₂ (f_aux y)) := by
              simpa only [mul_apply_eq_comp] using
                DFunLike.congr_fun hP₂_comm_P₁ (f_aux y)
            rw [map_sub, h21, hw_P₂, map_zero, sub_self]
          have hconj_diff_ker : SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y)) ∈
              LinearMap.ker P₁.toLinearMap := by
            have h1 : SliceComplex.conjJ stdI stdJ
                (P₁ (SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y)))) = 0 := by
              have hP₂' : -(SliceComplex.conjJ stdI stdJ
                  (P₁ (SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y))))) = 0 := by
                simpa [P₂, SliceComplex.flipByConjJ_apply] using hP₂diff
              exact neg_eq_zero.mp hP₂'
            have h2 := congrArg (SliceComplex.conjJ stdI stdJ) h1
            rw [map_zero, conjJ_conjJ, neg_eq_zero] at h2
            exact h2
          have hstar_diff : (star z • 1 - T)
              (SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y))) = 0 := by
            have h1 := sub_smul_conjJ_eq (SliceComplex.flipByConjJ_liftCLM stdI inner_stdI_stdJ A)
              (star z) (f_aux y - P₁ (f_aux y))
            rw [star_star, hdiff_sub, map_zero] at h1
            exact h1
          have hinj_N : Function.Injective
              (fun v : LinearMap.ker P₁.toLinearMap ↦ ((star z • 1 - T) v.val)) := by
            intro a b hab
            have hres_ab := LinearPMap.resolvent_smul_sub_apply hstar_res
              ⟨a - b, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩
            have heq0 : (star z • (a - b : LinearMap.ker P₁.toLinearMap) -
                Tp.spectralPartOnKer hC.isIn_resolventSet
                  ⟨a - b, (LinearPMap.mem_spectralPartOnKer_domain
                    hC.isIn_resolventSet).2 trivial⟩) = 0 := by
              apply Subtype.ext
              rw [Submodule.coe_sub, SetLike.val_smul, LinearPMap.coe_spectralPartOnKer_apply]
              have hsub0 : (star z • 1 - T) a.val - (star z • 1 - T) b.val = 0 :=
                sub_eq_zero.mpr hab
              change star z • (a.val - b.val) - T (a.val - b.val) = 0
              calc star z • (a.val - b.val) - T (a.val - b.val)
                  = (star z • a.val - T a.val) - (star z • b.val - T b.val) := by
                      rw [smul_sub, map_sub]; abel
                _ = 0 := hsub0
            rw [heq0, map_zero] at hres_ab
            exact sub_eq_zero.mp hres_ab.symm
          have hv0 : (⟨SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y)),
              hconj_diff_ker⟩ : LinearMap.ker P₁.toLinearMap) = 0 :=
            hinj_N (by simpa using hstar_diff)
          have hv0' : SliceComplex.conjJ stdI stdJ (f_aux y - P₁ (f_aux y)) = 0 :=
            congrArg Subtype.val hv0
          have hv1 := congrArg (SliceComplex.conjJ stdI stdJ) hv0'
          rw [map_zero, conjJ_conjJ, neg_eq_zero] at hv1
          exact (sub_eq_zero.mp hv1).symm
        refine ⟨f_aux y, ?_⟩
        change P₁ (f_aux y - P₂ (f_aux y)) = f_aux y
        rw [hw_P₂, sub_zero, hP₁w]
      let R_M : M →L[ℂ] M :=
        LinearMap.mkContinuous
          { toFun := fun y ↦ ⟨f_aux y, hf_mem y⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
              have heq : (⟨SliceComplex.conjJ stdI stdJ ((y₁ + y₂ : M) : E),
                  hconj_ker (y₁ + y₂)⟩ : LinearMap.ker P₁.toLinearMap) =
                  ⟨SliceComplex.conjJ stdI stdJ (y₁ : E), hconj_ker y₁⟩ +
                  ⟨SliceComplex.conjJ stdI stdJ (y₂ : E), hconj_ker y₂⟩ := Subtype.ext <| by
                simp only [Submodule.coe_add, map_add]
              dsimp only [f_aux]
              rw [heq, map_add, Submodule.coe_add, Submodule.coe_add, map_add, neg_add]
            map_smul' := fun c y ↦ Subtype.ext <| by
              have heq : (⟨SliceComplex.conjJ stdI stdJ ((c • y : M) : E),
                  hconj_ker (c • y)⟩ : LinearMap.ker P₁.toLinearMap) =
                  star c • ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩ := Subtype.ext <| by
                simp only [SetLike.val_smul,
                  SliceComplex.conjJ_smul_complex stdI inner_stdI_stdJ]
              dsimp only [f_aux]
              rw [heq, map_smul, SetLike.val_smul,
                SliceComplex.conjJ_smul_complex stdI inner_stdI_stdJ, star_star, RingHom.id_apply,
                SetLike.val_smul, smul_neg] }
          (‖SliceComplex.conjJ stdI stdJ‖ * ‖R_N‖ * ‖SliceComplex.conjJ stdI stdJ‖)
          fun y ↦ by
            change ‖-(SliceComplex.conjJ stdI stdJ (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E),
              hconj_ker y⟩).val)‖ ≤ _
            rw [norm_neg]
            calc ‖SliceComplex.conjJ stdI stdJ (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E),
                  hconj_ker y⟩).val‖
                ≤ ‖SliceComplex.conjJ stdI stdJ‖ *
                  ‖(R_N ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩).val‖ :=
                    (SliceComplex.conjJ stdI stdJ).le_opNorm _
              _ ≤ ‖SliceComplex.conjJ stdI stdJ‖ *
                  (‖R_N‖ * ‖(⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩ :
                    LinearMap.ker P₁.toLinearMap)‖) := by
                    gcongr; exact R_N.le_opNorm _
              _ ≤ ‖SliceComplex.conjJ stdI stdJ‖ *
                  (‖R_N‖ * (‖SliceComplex.conjJ stdI stdJ‖ * ‖y‖)) := by
                    gcongr; exact (SliceComplex.conjJ stdI stdJ).le_opNorm (y : E)
              _ = (‖SliceComplex.conjJ stdI stdJ‖ * ‖R_N‖ * ‖SliceComplex.conjJ stdI stdJ‖) *
                  ‖y‖ := by ring
      refine ⟨⟨z • 1 - T_M, R_M, ?_, ?_⟩, rfl⟩
      · refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
        change z • (f_aux y) - T (f_aux y) = (y : E)
        set u := (R_N ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩).val
        have hRN_eq : (star z • 1 - T) u = SliceComplex.conjJ stdI stdJ (y : E) := by
          have hsm := congrArg Subtype.val
            (LinearPMap.smul_sub_apply_resolvent hstar_res
              ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩)
          rw [Submodule.coe_sub, SetLike.val_smul,
            LinearPMap.coe_spectralPartOnKer_apply] at hsm
          exact hsm
        calc z • f_aux y - T (f_aux y)
            = -((z • 1 - T) (SliceComplex.conjJ stdI stdJ u)) := by
                change z • (-(SliceComplex.conjJ stdI stdJ u)) -
                  T (-(SliceComplex.conjJ stdI stdJ u)) = _
                rw [smul_neg, map_neg, sub_apply, smul_apply, one_apply_eq_self]
                abel
          _ = -(SliceComplex.conjJ stdI stdJ ((star z • 1 - T) u)) := by
                rw [sub_smul_conjJ_eq (SliceComplex.flipByConjJ_liftCLM stdI inner_stdI_stdJ A)]
          _ = -(SliceComplex.conjJ stdI stdJ (SliceComplex.conjJ stdI stdJ (y : E))) := by
                rw [hRN_eq]
          _ = (y : E) := by rw [conjJ_conjJ, neg_neg]
      · refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
        change f_aux (z • y - T_M y) = (y : E)
        have hsub_conj : SliceComplex.conjJ stdI stdJ ((z • y - T_M y : M) : E) =
            (star z • 1 - T) (SliceComplex.conjJ stdI stdJ (y : E)) := by
          have hcomm_T : SliceComplex.conjJ stdI stdJ (T (y : E)) =
              T (SliceComplex.conjJ stdI stdJ (y : E)) :=
            conjJ_comm_of_flipByConjJ_eq_apply
              (SliceComplex.flipByConjJ_liftCLM stdI inner_stdI_stdJ A) (y : E)
          change SliceComplex.conjJ stdI stdJ (z • (y : E) - T (y : E)) =
            star z • SliceComplex.conjJ stdI stdJ (y : E) - T (SliceComplex.conjJ stdI stdJ (y : E))
          rw [map_sub, SliceComplex.conjJ_smul_complex stdI inner_stdI_stdJ, hcomm_T]
        have hdom_y : (⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩ :
            LinearMap.ker P₁.toLinearMap) ∈ (Tp.spectralPartOnKer hC.isIn_resolventSet).domain :=
          (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial
        have hRN_sub : R_N ⟨SliceComplex.conjJ stdI stdJ ((z • y - T_M y : M) : E),
            hconj_ker _⟩ = ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩ := by
          have heq_arg : (⟨SliceComplex.conjJ stdI stdJ ((z • y - T_M y : M) : E),
              hconj_ker (z • y - T_M y)⟩ : LinearMap.ker P₁.toLinearMap) =
              star z • ⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩ -
              Tp.spectralPartOnKer hC.isIn_resolventSet
                ⟨⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩, hdom_y⟩ := by
            apply Subtype.ext
            change SliceComplex.conjJ stdI stdJ ((z • y - T_M y : M) : E) = _
            rw [hsub_conj, Submodule.coe_sub, SetLike.val_smul,
              LinearPMap.coe_spectralPartOnKer_apply]
            rfl
          rw [heq_arg]
          exact LinearPMap.resolvent_smul_sub_apply hstar_res
            ⟨⟨SliceComplex.conjJ stdI stdJ (y : E), hconj_ker y⟩, hdom_y⟩
        dsimp only [f_aux]
        rw [hRN_sub, conjJ_conjJ, neg_neg]
    · have hz_res : z ∈ _root_.resolventSet ℂ (Tp.spectralPartOnRange hC) := by
        have hnot : z ∉ _root_.spectrum ℂ (Tp.spectralPartOnRange hC) := by
          rw [LinearPMap.spectrum_spectralPartOnRange hC]
          exact hzW
        exact _root_.spectrum.notMem_iff.mp hnot
      obtain ⟨u₁, hu₁⟩ := hz_res
      set R₁ := (u₁.inv : LinearMap.range P₁.toLinearMap →L[ℂ] LinearMap.range P₁.toLinearMap)
      have hM_le_ran : M ≤ LinearMap.range P₁.toLinearMap := fun x hx ↦ by
        obtain ⟨u, hu⟩ := hx
        have : P₁ x = x := by
          rw [← hu]
          change (P₁ * (P₁ * (1 - P₂))) u = (P₁ * (1 - P₂)) u
          rw [← mul_assoc, hP₁_idem]
        exact ⟨x, this⟩
      have hM_sub_P₂ : ∀ y : M, P₂ (y : E) = 0 := fun y ↦ by
        obtain ⟨u, hu⟩ := y.property
        rw [← hu]
        change (P₂ * (P₁ * (1 - P₂))) u = 0
        rw [← mul_assoc, hP₂_comm_P₁, mul_assoc, mul_sub, mul_one, hP₂_idem, sub_self,
          mul_zero, zero_apply]
      have hR₁_mem : ∀ y : M, (R₁ ⟨(y : E), hM_le_ran y.property⟩ : E) ∈ M := fun y ↦ by
        set v := R₁ ⟨(y : E), hM_le_ran y.property⟩
        have hv_eq : (z • 1 - T) (v : E) = (y : E) := by
          have h1 := DFunLike.congr_fun u₁.val_inv ⟨(y : E), hM_le_ran y.property⟩
          rw [hu₁] at h1
          have h2 := congrArg Subtype.val h1
          change z • (v : E) - (Tp.spectralPartOnRange hC v : E) = (y : E) at h2
          rw [LinearPMap.coe_spectralPartOnRange_apply] at h2
          exact h2
        have hP₂v_ran : P₂ (v : E) ∈ LinearMap.range P₁.toLinearMap := by
          obtain ⟨w, hw⟩ := v.property
          refine ⟨P₂ w, ?_⟩
          change (P₁ * P₂) w = P₂ (v : E)
          rw [← hP₂_comm_P₁]
          exact congrArg P₂ hw
        have hP₂v_eq : (z • 1 - T) (P₂ (v : E)) = 0 := by
          have hcomm2 : (z • 1 - T) (P₂ (v : E)) = P₂ ((z • 1 - T) (v : E)) := by
            simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
            have hPT := DFunLike.congr_fun hP₂_comm_T (v : E)
            simp only [mul_apply_eq_comp] at hPT
            rw [hPT]
          rw [hcomm2, hv_eq, hM_sub_P₂ y]
        have hP₂v_zero_sub :
            (algebraMap ℂ (LinearMap.range P₁.toLinearMap →L[ℂ] LinearMap.range P₁.toLinearMap) z -
              Tp.spectralPartOnRange hC) ⟨P₂ (v : E), hP₂v_ran⟩ = 0 := by
          apply Subtype.ext
          change z • P₂ (v : E) -
            (Tp.spectralPartOnRange hC ⟨P₂ (v : E), hP₂v_ran⟩ : E) = 0
          rw [LinearPMap.coe_spectralPartOnRange_apply]
          exact hP₂v_eq
        have hP₂v_zero : P₂ (v : E) = 0 := by
          have hinv := congrArg (fun x ↦ (R₁ x : E)) hP₂v_zero_sub
          have h2 := congrArg Subtype.val (DFunLike.congr_fun u₁.inv_val ⟨P₂ (v : E), hP₂v_ran⟩)
          rw [hu₁] at h2
          simpa [map_zero] using h2.symm.trans hinv
        have hv_P₁ : P₁ (v : E) = (v : E) := by
          obtain ⟨w, hw⟩ := v.property
          have hw' : P₁ w = (v : E) := hw
          have hi : P₁ (P₁ w) = P₁ w := DFunLike.congr_fun hP₁_idem w
          rw [← hw', hi]
        refine ⟨(v : E), ?_⟩
        change P₁ ((v : E) - P₂ (v : E)) = (v : E)
        rw [hP₂v_zero, sub_zero, hv_P₁]
      let incl : M →L[ℂ] LinearMap.range P₁.toLinearMap :=
        LinearMap.mkContinuous
          { toFun := fun y ↦ ⟨(y : E), hM_le_ran y.property⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun y ↦ by simp
      let R_M : M →L[ℂ] M :=
        LinearMap.mkContinuous
          { toFun := fun y ↦ ⟨(R₁ (incl y) : E), hR₁_mem y⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext <| by simp [map_add]
            map_smul' := fun c y ↦ Subtype.ext <| by simp [map_smul] }
          ‖R₁‖ fun y ↦ R₁.le_opNorm (incl y)
      refine ⟨⟨z • 1 - T_M, R_M, ?_, ?_⟩, rfl⟩
      · refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
        change z • (R₁ (incl y) : E) - T (R₁ (incl y) : E) = (y : E)
        have h1 := congrArg Subtype.val (DFunLike.congr_fun u₁.val_inv (incl y))
        rw [hu₁] at h1
        change z • (R₁ (incl y) : E) - (Tp.spectralPartOnRange hC (R₁ (incl y)) : E) = (y : E)
          at h1
        rw [LinearPMap.coe_spectralPartOnRange_apply] at h1
        exact h1
      · refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
        change (R₁ (incl (z • y - T_M y)) : E) = (y : E)
        have heq_arg : incl (z • y - T_M y) =
            (algebraMap ℂ (LinearMap.range P₁.toLinearMap →L[ℂ] LinearMap.range P₁.toLinearMap) z -
              Tp.spectralPartOnRange hC) (incl y) := by
          apply Subtype.ext
          change z • (y : E) - T (y : E) = z • (y : E) - (Tp.spectralPartOnRange hC (incl y) : E)
          rw [LinearPMap.coe_spectralPartOnRange_apply]
          rfl
        rw [heq_arg]
        have h1 := congrArg Subtype.val (DFunLike.congr_fun u₁.inv_val (incl y))
        rw [hu₁] at h1
        exact h1
  have hM_sub : Subsingleton M := by
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    obtain ⟨μ, hμ⟩ := _root_.spectrum.nonempty T_M
    rw [hspec_empty] at hμ
    exact hμ
  have hQ_zero : Q = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : (⟨Q x, ⟨x, rfl⟩⟩ : M) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hx
  have hP₁_eq_mul : P₁ = P₁ * P₂ := by
    have h1 : P₁ - P₁ * P₂ = 0 := by simpa [Q, mul_sub, mul_one] using hQ_zero
    exact sub_eq_zero.mp h1
  have hP₂_eq_P₁P₂ : P₂ = P₁ * P₂ := by
    have hflip := congrArg (SliceComplex.flipByConjJ stdI inner_stdI_stdJ) hP₁_eq_mul
    have hflip2 : SliceComplex.flipByConjJ stdI inner_stdI_stdJ P₂ = P₁ :=
      flipByConjJ_flipByConjJ P₁
    change P₂ = SliceComplex.flipByConjJ stdI inner_stdI_stdJ (P₁ * P₂) at hflip
    rw [SliceComplex.flipByConjJ_mul, hflip2, hP₂_comm_P₁] at hflip
    exact hflip
  exact hP₂_eq_P₁P₂.trans hP₁_eq_mul.symm

end CompleteLift

theorem commute_conjJ_of_flipByConjJ_eq {T : SliceComplex stdI V →L[ℂ] SliceComplex stdI V}
    (hT : SliceComplex.flipByConjJ stdI inner_stdI_stdJ T = T) :
    Commute (T.restrictScalars ℝ) (SliceComplex.conjJ stdI stdJ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change T (SliceComplex.conjJ stdI stdJ x) = SliceComplex.conjJ stdI stdJ (T x)
  exact (conjJ_comm_of_flipByConjJ_eq_apply hT x).symm

section CompleteLiftProj

variable [CompleteSpace V]

/-- The **quaternionic Riesz projection** `P_{[q]} : V →L[ℍᵐᵒᵖ] V` associated to an isolated
axial $2$-sphere `[q]` of `σ_S(A)` (and `0` outside isolated spheres). -/
def rieszSphereProjection (A : V →L[ℍᵐᵒᵖ] V) (q : ℍ) : V →L[ℍᵐᵒᵖ] V := by
  classical
  exact if hq : IsIsolatedAxialSphere A q then
    let hC := (exists_isSpectralCycle_sliceSphereSet hq).choose_spec
    SliceComplex.liftOfCommuteConjJ stdI inner_stdI_stdJ
      (commute_conjJ_of_flipByConjJ_eq (flipByConjJ_rieszProjection_eq hC))
  else 0

/-- Along the slice `stdI`, `rieszSphereProjection A q` complexifies to the complex Riesz
projection along any spectral cycle isolating `sliceSphereSet q`. -/
theorem liftCLM_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) {C : Cycle}
    (hC : ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).IsSpectralCycle
      (sliceSphereSet q) C) :
    SliceComplex.liftCLM stdI (rieszSphereProjection A q) =
      ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).rieszProjection C := by
  classical
  rw [rieszSphereProjection, dite_eq_left hq, SliceComplex.liftCLM_liftOfCommuteConjJ]
  exact LinearPMap.rieszProjection_eq_of_isSpectralCycle
    (exists_isSpectralCycle_sliceSphereSet hq).choose_spec hC

/-- `rieszSphereProjection A q` depends only on the axial $2$-sphere `[q]`. -/
theorem rieszSphereProjection_eq_of_mem_sAxialSphere {A : V →L[ℍᵐᵒᵖ] V} {p q : ℍ}
    (hp : p ∈ sAxialSphere q) (hq : IsIsolatedAxialSphere A q) :
    rieszSphereProjection A p = rieszSphereProjection A q := by
  have hp_iso := hq.of_mem_sAxialSphere hp
  obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
  have hCp : ((SliceComplex.liftCLM stdI A).toLinearMap.toPMap ⊤).IsSpectralCycle
      (sliceSphereSet p) C := by
    rwa [sliceSphereSet_eq_of_mem_sAxialSphere hp]
  apply SliceComplex.liftCLM_injective
  rw [liftCLM_rieszSphereProjection hp_iso hCp, liftCLM_rieszSphereProjection hq hC]

end CompleteLiftProj

end RieszLift

/-! ### 3. Properties of the Riesz projection -/

section RieszProperties

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- `rieszSphereProjection A q` is an idempotent (`P * P = P`). -/
theorem rieszSphereProjection_mul_self {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    rieszSphereProjection A q * rieszSphereProjection A q = rieszSphereProjection A q := by
  obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
  apply SliceComplex.liftCLM_injective
  rw [SliceComplex.liftCLM_mul, liftCLM_rieszSphereProjection hq hC]
  exact LinearPMap.rieszProjection_mul_self hC

/-- `rieszSphereProjection A q` commutes with `A`. -/
theorem commute_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    Commute (rieszSphereProjection A q) A := by
  obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
  rw [Commute, SemiconjBy]
  apply SliceComplex.liftCLM_injective
  rw [SliceComplex.liftCLM_mul, SliceComplex.liftCLM_mul, liftCLM_rieszSphereProjection hq hC]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  set T := SliceComplex.liftCLM stdI A
  set Tp := T.toLinearMap.toPMap ⊤
  have hcomm := LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
    (⟨x, trivial⟩ : Tp.domain)
  have h1 : Tp ⟨x, trivial⟩ = T x := rfl
  have h2 : Tp ⟨Tp.rieszProjection C x,
      LinearPMap.rieszProjection_mem_domain hC.isIn_resolventSet x⟩ =
      T (Tp.rieszProjection C x) := rfl
  change Tp.rieszProjection C (T x) = T (Tp.rieszProjection C x)
  rw [← h1, ← h2]
  exact hcomm

/-- `rieszSphereProjection A q ≠ 0` when `[q]` is an isolated sphere of `σ_S(A)`. -/
theorem rieszSphereProjection_ne_zero {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    rieszSphereProjection A q ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
  intro h0
  have h1 : SliceComplex.liftCLM stdI (rieszSphereProjection A q) = 0 := by
    rw [h0, SliceComplex.liftCLM_zero]
  rw [liftCLM_rieszSphereProjection hq hC] at h1
  exact LinearPMap.rieszProjection_ne_zero_of_nonempty hC
    ⟨sliceRep q, sliceRep_mem_sliceSphereSet q⟩ h1

/-- The range of `rieszSphereProjection A q` is closed. -/
theorem isClosed_range_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    IsClosed (LinearMap.range (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V) : Set V) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range (rieszSphereProjection_mul_self hq)

/-- The kernel of `rieszSphereProjection A q` is closed. -/
theorem isClosed_ker_rieszSphereProjection (A : V →L[ℍᵐᵒᵖ] V) (q : ℍ) :
    IsClosed (LinearMap.ker (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V) : Set V) :=
  (rieszSphereProjection A q).isClosed_ker

/-- The range of `rieszSphereProjection A q` is `A`-invariant. -/
theorem range_rieszSphereProjection_invariant {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    ∀ x ∈ LinearMap.range (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V),
      A x ∈ LinearMap.range (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V) := by
  rintro x ⟨y, rfl⟩
  refine ⟨A y, ?_⟩
  have hc := DFunLike.congr_fun (commute_rieszSphereProjection hq).eq.symm y
  change A (rieszSphereProjection A q y) = rieszSphereProjection A q (A y) at hc
  exact hc.symm

/-- The kernel of `rieszSphereProjection A q` is `A`-invariant. -/
theorem ker_rieszSphereProjection_invariant {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    ∀ x ∈ LinearMap.ker (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V),
      A x ∈ LinearMap.ker (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V) := by
  intro x hx
  change rieszSphereProjection A q (A x) = 0
  have hc : rieszSphereProjection A q (A x) = A (rieszSphereProjection A q x) :=
    DFunLike.congr_fun (commute_rieszSphereProjection hq).eq x
  rw [hc, show rieszSphereProjection A q x = 0 from hx, A.map_zero]

end RieszProperties

/-! ### 4. Spectral splitting along a commuting bounded idempotent -/

section SpectralSplitting

section Restrict

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℍᵐᵒᵖ V]

@[simp]
theorem restrict_one {S : Submodule ℍᵐᵒᵖ V} (hS : ∀ x ∈ S, (1 : V →L[ℍᵐᵒᵖ] V) x ∈ S) :
    (1 : V →L[ℍᵐᵒᵖ] V).restrict hS = 1 :=
  ContinuousLinearMap.ext fun _ ↦ rfl

theorem restrict_pow (A : V →L[ℍᵐᵒᵖ] V) {S : Submodule ℍᵐᵒᵖ V} (hS : ∀ x ∈ S, A x ∈ S)
    (n : ℕ) :
    (A.restrict hS) ^ n = (A ^ n).restrict (fun x hx ↦ by
      induction n generalizing x with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hS _ (ih x hx)) := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    ext x
    simp only [pow_succ, mul_apply_eq_comp, ih, ContinuousLinearMap.coe_restrict_apply]

end Restrict

section Splitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V]

theorem sQuadraticPencil_restrict (q : ℍ) (A : V →L[ℍᵐᵒᵖ] V) {S : Submodule ℍᵐᵒᵖ V}
    (hS : ∀ x ∈ S, A x ∈ S) (hSq : ∀ x ∈ S, sQuadraticPencil q A x ∈ S) :
    sQuadraticPencil q (A.restrict hS) = (sQuadraticPencil q A).restrict hSq := by
  ext x
  change ((A.restrict hS ^ 2 - (2 * q.re) • A.restrict hS +
    (‖q‖ ^ 2) • (1 : S →L[ℍᵐᵒᵖ] S)) x : V) = (sQuadraticPencil q A) x.val
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_add,
    Submodule.coe_sub, sQuadraticPencil_def, pow_two, mul_apply_eq_comp,
    ContinuousLinearMap.coe_restrict_apply]
  rfl

/-- For every bounded idempotent `P : V →L[ℍᵐᵒᵖ] V` commuting with `A`,
`σ_S(A) = σ_S(A|_{ran P}) ∪ σ_S(A|_{ker P})`. -/
theorem sSpectrum_eq_union_of_isIdempotentElem_commute (A P : V →L[ℍᵐᵒᵖ] V)
    (hP : P * P = P) (hcomm : Commute P A) :
    let M := LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V)
    let N := LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V)
    let hM : ∀ x ∈ M, A x ∈ M := by
      rintro x ⟨y, rfl⟩
      refine ⟨A y, ?_⟩
      exact (DFunLike.congr_fun hcomm.eq.symm y).symm
    let hN : ∀ x ∈ N, A x ∈ N := by
      intro x hx
      change P (A x) = 0
      have hc : P (A x) = A (P x) := DFunLike.congr_fun hcomm.eq x
      rw [hc, show P x = 0 from hx, A.map_zero]
    sSpectrum (V →L[ℍᵐᵒᵖ] V) A =
      sSpectrum (M →L[ℍᵐᵒᵖ] M) (A.restrict hM) ∪
        sSpectrum (N →L[ℍᵐᵒᵖ] N) (A.restrict hN) := by
  intro M N hM hN
  ext q
  simp only [Set.mem_union, mem_sSpectrum_iff, ← not_and_or, not_iff_not]
  set B := sQuadraticPencil q A
  have hcommB : Commute P B := by
    dsimp only [B]
    rw [sQuadraticPencil_def]
    exact (((hcomm.pow_right 2).sub_right
      (hcomm.smul_right (2 * q.re))).add_right ((Commute.one_right P).smul_right (‖q‖ ^ 2)))
  have hMB : ∀ x ∈ M, B x ∈ M := by
    rintro x ⟨y, rfl⟩
    refine ⟨B y, ?_⟩
    exact (DFunLike.congr_fun hcommB.eq.symm y).symm
  have hNB : ∀ x ∈ N, B x ∈ N := by
    intro x hx
    change P (B x) = 0
    have hc : P (B x) = B (P x) := DFunLike.congr_fun hcommB.eq x
    rw [hc, show P x = 0 from hx, B.map_zero]
  rw [sQuadraticPencil_restrict q A hM hMB, sQuadraticPencil_restrict q A hN hNB]
  constructor
  · rintro ⟨u, hu⟩
    set R := (u.inv : V →L[ℍᵐᵒᵖ] V)
    have hBR : B * R = 1 := hu ▸ u.val_inv
    have hRB : R * B = 1 := hu ▸ u.inv_val
    have hcommR : Commute P R := by
      calc P * R = (R * B) * (P * R) := by rw [hRB, one_mul]
        _ = R * (B * P) * R := by simp only [mul_assoc]
        _ = R * (P * B) * R := by rw [hcommB.eq]
        _ = R * P * (B * R) := by simp only [mul_assoc]
        _ = R * P := by rw [hBR, mul_one]
    have hMR : ∀ x ∈ M, R x ∈ M := by
      rintro x ⟨y, rfl⟩
      refine ⟨R y, ?_⟩
      exact (DFunLike.congr_fun hcommR.eq.symm y).symm
    have hNR : ∀ x ∈ N, R x ∈ N := by
      intro x hx
      change P (R x) = 0
      have hc : P (R x) = R (P x) := DFunLike.congr_fun hcommR.eq x
      rw [hc, show P x = 0 from hx, R.map_zero]
    refine ⟨⟨⟨B.restrict hMB, R.restrict hMR, ?_, ?_⟩, rfl⟩,
      ⟨⟨B.restrict hNB, R.restrict hNR, ?_, ?_⟩, rfl⟩⟩
    · ext x; exact DFunLike.congr_fun hBR x.val
    · ext x; exact DFunLike.congr_fun hRB x.val
    · ext x; exact DFunLike.congr_fun hBR x.val
    · ext x; exact DFunLike.congr_fun hRB x.val
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    set R₁ := (u₁.inv : M →L[ℍᵐᵒᵖ] M)
    set R₂ := (u₂.inv : N →L[ℍᵐᵒᵖ] N)
    have hP_proj : ∀ v : V, P v ∈ M := fun v ↦ ⟨v, rfl⟩
    have h1P_proj : ∀ v : V, v - P v ∈ N := fun v ↦ by
      change P (v - P v) = 0
      have hPP : P (P v) = P v := DFunLike.congr_fun hP v
      rw [P.map_sub, hPP, sub_self]
    let π₁ : V →L[ℍᵐᵒᵖ] M := P.codRestrict M hP_proj
    let π₂ : V →L[ℍᵐᵒᵖ] N := (1 - P).codRestrict N h1P_proj
    let R : V →L[ℍᵐᵒᵖ] V := M.subtypeL ∘L R₁ ∘L π₁ + N.subtypeL ∘L R₂ ∘L π₂
    refine ⟨⟨B, R, ?_, ?_⟩, rfl⟩
    · ext v
      have hBR₁ : B (R₁ (π₁ v) : V) = P v := by
        have h := congrArg Subtype.val (DFunLike.congr_fun u₁.val_inv (π₁ v))
        rw [hu₁] at h
        exact h
      have hBR₂ : B (R₂ (π₂ v) : V) = v - P v := by
        have h := congrArg Subtype.val (DFunLike.congr_fun u₂.val_inv (π₂ v))
        rw [hu₂] at h
        exact h
      change B ((R₁ (π₁ v) : V) + (R₂ (π₂ v) : V)) = v
      rw [B.map_add, hBR₁, hBR₂, add_sub_cancel]
    · ext v
      have hcPB : P (B v) = B (P v) := DFunLike.congr_fun hcommB.eq v
      have hπ₁B : π₁ (B v) = B.restrict hMB (π₁ v) := Subtype.ext <| by
        change P (B v) = B (P v)
        exact hcPB
      have hπ₂B : π₂ (B v) = B.restrict hNB (π₂ v) := Subtype.ext <| by
        change (B v - P (B v)) = B (v - P v)
        rw [B.map_sub, hcPB]
      have hRB₁ : (R₁ (π₁ (B v)) : V) = P v := by
        rw [hπ₁B]
        have h := congrArg Subtype.val (DFunLike.congr_fun u₁.inv_val (π₁ v))
        rw [hu₁] at h
        exact h
      have hRB₂ : (R₂ (π₂ (B v)) : V) = v - P v := by
        rw [hπ₂B]
        have h := congrArg Subtype.val (DFunLike.congr_fun u₂.inv_val (π₂ v))
        rw [hu₂] at h
        exact h
      change (R₁ (π₁ (B v)) : V) + (R₂ (π₂ (B v)) : V) = v
      rw [hRB₁, hRB₂, add_sub_cancel]

end Splitting

end SpectralSplitting

/-! ### 5. Perturbation identity, Riesz invertibility, and finite-rank Weyl equivalence -/

section PerturbationAndWeyl

section PerturbationIdentity

variable {V : Type*} [Ring V] [Algebra ℝ V]

/-- Perturbation identity for the quadratic $S$-pencil when `A` and `K` commute:
$Q_q(A + K) = Q_q(A) + 2AK + K^2 - 2\mathrm{Re}(q)K$. -/
theorem sQuadraticPencil_add_of_commute (q : ℍ) {A K : V} (hcomm : Commute A K) :
    sQuadraticPencil q (A + K) =
      sQuadraticPencil q A + ((2 : ℝ) • (A * K) + K ^ 2 - (2 * q.re) • K) := by
  simp only [sQuadraticPencil_def]
  have hsq : (A + K) ^ 2 = A ^ 2 + (2 : ℝ) • (A * K) + K ^ 2 := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add, hcomm.eq, two_smul]
    abel
  rw [hsq, smul_add]
  abel

/-- Specialized perturbation identity when `P` is a commuting idempotent (`P ^ 2 = P`). -/
theorem sQuadraticPencil_add_of_isIdempotentElem_commute (q : ℍ) {A P : V}
    (hP : P * P = P) (hcomm : Commute A P) :
    sQuadraticPencil q (A + P) =
      sQuadraticPencil q A + ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V)) * P := by
  rw [sQuadraticPencil_add_of_commute q hcomm, sq, hP]
  have hmul : ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V)) * P =
      (2 : ℝ) • (A * P) + P - (2 * q.re) • P := by
    rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, sub_smul, one_smul]
    abel
  rw [hmul]

end PerturbationIdentity

section InvertibilityAndWeyl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- For an isolated sphere `[q]` of `σ_S(A)`, `Q_q(A + P_{[q]})` is invertible. -/
theorem isUnit_sQuadraticPencil_add_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    IsUnit (sQuadraticPencil q (A + rieszSphereProjection A q)) := by
  obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
  set T := SliceComplex.liftCLM stdI A
  set P := rieszSphereProjection A q
  set Tp := T.toLinearMap.toPMap ⊤
  set P₁ := Tp.rieszProjection C
  have hP₁_eq : SliceComplex.liftCLM stdI P = P₁ := liftCLM_rieszSphereProjection hq hC
  have hP₁_idem : P₁ * P₁ = P₁ := LinearPMap.rieszProjection_mul_self hC
  have hP₁_comm_T : P₁ * T = T * P₁ := by
    rw [← hP₁_eq, ← SliceComplex.liftCLM_mul, ← SliceComplex.liftCLM_mul,
      (commute_rieszSphereProjection hq).eq]
  have hzq_mem : sliceEmbed stdI.val (sliceRep q) ∈ sAxialSphere q :=
    sliceEmbed_re_norm_im_mem_sAxialSphere stdI.property q
  rw [← sQuadraticPencil_eq_of_mem_sAxialSphere hzq_mem, ← isUnit_liftCLM_iff stdI,
    liftCLM_sQuadraticPencil, SliceComplex.liftCLM_add, hP₁_eq]
  have hfactor : ∀ z ∈ sliceSphereSet q,
      IsUnit (T + P₁ - z • (1 : SliceComplex stdI V →L[ℂ] SliceComplex stdI V)) := by
    intro z hz
    set M := LinearMap.range P₁.toLinearMap
    set N := LinearMap.ker P₁.toLinearMap
    have hM_inv : ∀ y ∈ M, (T + P₁) y ∈ M := by
      rintro y ⟨u, rfl⟩
      refine ⟨(T + P₁) u, ?_⟩
      exact (DFunLike.congr_fun (show P₁ * (T + P₁) = (T + P₁) * P₁ by
        rw [mul_add, add_mul, hP₁_comm_T]) u)
    have hN_inv : ∀ y ∈ N, (T + P₁) y ∈ N := by
      intro y hy
      change P₁ ((T + P₁) y) = 0
      have hc : P₁ (T y) = T (P₁ y) := DFunLike.congr_fun hP₁_comm_T y
      rw [add_apply, show P₁ y = 0 from hy, add_zero, hc, show P₁ y = 0 from hy, T.map_zero]
    have hzM : (z - 1) ∉ sliceSphereSet q := by
      intro hmem
      have hre : (z - 1).re = q.re := by
        rcases hmem with h1 | h1 <;> rw [h1] <;> simp
      have hre_z : z.re = q.re := by
        rcases hz with h1 | h1 <;> rw [h1] <;> simp
      simp only [sub_re, one_re] at hre
      linarith
    have hzM_res : (z - 1) ∈ _root_.resolventSet ℂ (Tp.spectralPartOnRange hC) := by
      have hnot : (z - 1) ∉ _root_.spectrum ℂ (Tp.spectralPartOnRange hC) := by
        rw [LinearPMap.spectrum_spectralPartOnRange hC]
        exact hzM
      exact _root_.spectrum.notMem_iff.mp hnot
    have hzN_res : z ∈ (Tp.spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
      by_contra hnot
      have hmem : z ∈ (Tp.spectralPartOnKer hC.isIn_resolventSet).spectrum :=
        (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [LinearPMap.spectrum_spectralPartOnKer hC] at hmem
      exact hmem.2 hz
    obtain ⟨uM, huM⟩ := hzM_res
    set R_M := (uM.inv : M →L[ℂ] M)
    set R_N := (Tp.spectralPartOnKer hC.isIn_resolventSet).resolvent z
    have hP₁_proj : ∀ x : SliceComplex stdI V, P₁ x ∈ M := fun x ↦ ⟨x, rfl⟩
    have h1P₁_proj : ∀ x : SliceComplex stdI V, x - P₁ x ∈ N := fun x ↦ by
      change P₁ (x - P₁ x) = 0
      have hPP : P₁ (P₁ x) = P₁ x := DFunLike.congr_fun hP₁_idem x
      rw [P₁.map_sub, hPP, sub_self]
    let π₁ : SliceComplex stdI V →L[ℂ] M := P₁.codRestrict M hP₁_proj
    let π₂ : SliceComplex stdI V →L[ℂ] N := (1 - P₁).codRestrict N h1P₁_proj
    let R : SliceComplex stdI V →L[ℂ] SliceComplex stdI V :=
      M.subtypeL ∘L R_M ∘L π₁ + N.subtypeL ∘L R_N ∘L π₂
    let B := T + P₁ - z • (1 : SliceComplex stdI V →L[ℂ] SliceComplex stdI V)
    have hB_comm_P₁ : P₁ * B = B * P₁ := by
      rw [mul_sub, sub_mul, mul_add, add_mul, hP₁_comm_T, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, mul_one, one_mul]
    have hBM : ∀ x : M, B (x : SliceComplex stdI V) =
        -((algebraMap ℂ (M →L[ℂ] M) (z - 1) - Tp.spectralPartOnRange hC) x :
          SliceComplex stdI V) := fun x ↦ by
      change (T (x : SliceComplex stdI V) + P₁ (x : SliceComplex stdI V) -
        z • (x : SliceComplex stdI V)) =
        -((z - 1) • (x : SliceComplex stdI V) - (Tp.spectralPartOnRange hC x : SliceComplex stdI V))
      have hxP₁ : P₁ (x : SliceComplex stdI V) = (x : SliceComplex stdI V) := by
        obtain ⟨u, hu⟩ := x.property
        have hu' : P₁ u = (x : SliceComplex stdI V) := hu
        have hPP : P₁ (P₁ u) = P₁ u := DFunLike.congr_fun hP₁_idem u
        rw [← hu', hPP]
      rw [hxP₁, LinearPMap.coe_spectralPartOnRange_apply, sub_smul, one_smul]
      change T (x : SliceComplex stdI V) + (x : SliceComplex stdI V) -
        z • (x : SliceComplex stdI V) =
        -(z • (x : SliceComplex stdI V) - (x : SliceComplex stdI V) -
          T (x : SliceComplex stdI V))
      abel
    have hBN : ∀ x : N, B (x : SliceComplex stdI V) =
        -((z • x - Tp.spectralPartOnKer hC.isIn_resolventSet
          ⟨x, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩ : N) :
          SliceComplex stdI V) := fun x ↦ by
      change T (x : SliceComplex stdI V) + P₁ (x : SliceComplex stdI V) -
        z • (x : SliceComplex stdI V) =
        -(z • (x : SliceComplex stdI V) - ((Tp.spectralPartOnKer hC.isIn_resolventSet _ : N) :
          SliceComplex stdI V))
      rw [show P₁ (x : SliceComplex stdI V) = 0 from x.property, add_zero,
        LinearPMap.coe_spectralPartOnKer_apply]
      change T (x : SliceComplex stdI V) - z • (x : SliceComplex stdI V) =
        -(z • (x : SliceComplex stdI V) - T (x : SliceComplex stdI V))
      abel
    refine ⟨⟨B, -R, ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      change B (-((R_M (π₁ x) : SliceComplex stdI V) + (R_N (π₂ x) : SliceComplex stdI V))) = x
      rw [B.map_neg, B.map_add, hBM (R_M (π₁ x)), hBN (R_N (π₂ x))]
      have h1 : (((algebraMap ℂ (M →L[ℂ] M) (z - 1) - Tp.spectralPartOnRange hC)
          (R_M (π₁ x)) : M) : SliceComplex stdI V) = P₁ x := by
        have h := congrArg Subtype.val (DFunLike.congr_fun uM.val_inv (π₁ x))
        rw [huM] at h
        exact h
      have h2 := congrArg Subtype.val (LinearPMap.smul_sub_apply_resolvent hzN_res (π₂ x))
      change (z • (R_N (π₂ x)) - Tp.spectralPartOnKer hC.isIn_resolventSet
        ⟨R_N (π₂ x), LinearPMap.resolvent_mem_domain hzN_res (π₂ x)⟩ : N).val = x - P₁ x at h2
      have hdom_RN : (R_N (π₂ x) : SliceComplex stdI V) ∈ Tp.domain := trivial
      have hsub_RN : (⟨R_N (π₂ x), LinearPMap.resolvent_mem_domain hzN_res (π₂ x)⟩ :
          (Tp.spectralPartOnKer hC.isIn_resolventSet).domain) =
          ⟨R_N (π₂ x), (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
            hdom_RN⟩ := rfl
      rw [hsub_RN] at h2
      rw [neg_add_rev, neg_neg, neg_neg, add_comm, h1, h2]
      abel
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      have hcPB : P₁ (B x) = B (P₁ x) := DFunLike.congr_fun hB_comm_P₁ x
      have hπ₁B : π₁ (B x) =
          -((algebraMap ℂ (M →L[ℂ] M) (z - 1) - Tp.spectralPartOnRange hC) (π₁ x)) := by
        apply Subtype.ext
        change P₁ (B x) = _
        have hBM' := hBM (π₁ x)
        change B (P₁ x) = _ at hBM'
        rw [hcPB, hBM']
        rfl
      have hdom_π₂ : (π₂ x : SliceComplex stdI V) ∈ Tp.domain := trivial
      have hπ₂B : π₂ (B x) = -(z • π₂ x - Tp.spectralPartOnKer hC.isIn_resolventSet
          ⟨π₂ x, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
            hdom_π₂⟩) := by
        apply Subtype.ext
        have hcomm_x : B (x - P₁ x) = B x - P₁ (B x) := by
          rw [B.map_sub, hcPB]
        change (B x - P₁ (B x)) = _
        have hBN' := hBN (π₂ x)
        change B (x - P₁ x) = _ at hBN'
        rw [← hcomm_x, hBN']
        rfl
      change -((R_M (π₁ (B x)) : SliceComplex stdI V) + (R_N (π₂ (B x)) : SliceComplex stdI V)) =
        x
      rw [hπ₁B, hπ₂B, map_neg, map_neg, Submodule.coe_neg, Submodule.coe_neg]
      have h1 : (R_M ((algebraMap ℂ (M →L[ℂ] M) (z - 1) - Tp.spectralPartOnRange hC)
          (π₁ x)) : SliceComplex stdI V) = P₁ x := by
        have h := congrArg Subtype.val (DFunLike.congr_fun uM.inv_val (π₁ x))
        rw [huM] at h
        exact h
      have h2 := congrArg Subtype.val (LinearPMap.resolvent_smul_sub_apply hzN_res
        ⟨π₂ x, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hdom_π₂⟩)
      change (R_N (z • π₂ x - Tp.spectralPartOnKer hC.isIn_resolventSet
        ⟨π₂ x, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
          hdom_π₂⟩) : SliceComplex stdI V) = x - P₁ x at h2
      rw [h1, h2]
      abel
  exact (hfactor (sliceRep q) (sliceRep_mem_sliceSphereSet q)).mul
    (hfactor (star (sliceRep q)) (star_sliceRep_mem_sliceSphereSet q))

/-- Explicit correction form of Riesz perturbation invertibility:
$Q_q(A) + [2A + (1 - 2\mathrm{Re}(q))\mathrm{id}] P_{[q]}$ is invertible. -/
theorem isUnit_sQuadraticPencil_add_correction_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    IsUnit (sQuadraticPencil q A +
      ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)) * rieszSphereProjection A q) := by
  rw [← sQuadraticPencil_add_of_isIdempotentElem_commute q (rieszSphereProjection_mul_self hq)
    (commute_rieszSphereProjection hq).symm]
  exact isUnit_sQuadraticPencil_add_rieszSphereProjection hq

/-- If a bounded Fredholm operator `B : E →L[ℂ] E` commutes with a bounded idempotent `P`,
its restriction to `range P` is Fredholm. -/
private theorem isFredholm_restrict_range_of_commute {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {B P : E →L[ℂ] E} (hB : B.IsFredholm) (hP : P * P = P)
    (hcomm : Commute P B) :
    let M := LinearMap.range P.toLinearMap
    let hM : ∀ x : M, (B.comp M.subtypeL) x ∈ M := by
      rintro ⟨x, y, rfl⟩
      refine ⟨B y, ?_⟩
      exact (DFunLike.congr_fun hcomm.eq.symm y).symm
    ((B.comp M.subtypeL).codRestrict M hM).IsFredholm := by
  intro M hM
  set B_M := (B.comp M.subtypeL).codRestrict M hM
  have hM_closed : IsClosed (M : Set E) := by
    have heq : (M : Set E) = {x : E | P x = x} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact DFunLike.congr_fun hP y
      · intro hx
        exact ⟨x, hx⟩
    rw [heq]
    exact isClosed_eq P.continuous continuous_id
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hfin := (TauCeti.isFredholm_iff_finite_ker_coker B).mp hB
  have hker : FiniteDimensional ℂ B_M.ker := by
    let incl : B_M.ker →ₗ[ℂ] B.ker :=
      { toFun := fun x ↦ ⟨x.val.val, by
          have hx : B_M x.val = 0 := x.property
          exact congrArg Subtype.val hx⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective incl := fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun v : B.ker ↦ (v : E)) hab))
    have := hfin.1
    exact Module.Finite.of_injective incl hinj
  have hcoker : FiniteDimensional ℂ (M ⧸ B_M.range) := by
    let f : M →ₗ[ℂ] E ⧸ B.range := B.range.mkQ.comp M.subtype
    have hker_f : LinearMap.ker f = B_M.range := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, f]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨P u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
        change B (P u) = (x : E)
        have hc : B (P u) = P (B u) := (DFunLike.congr_fun hcomm.eq u).symm
        rw [hc, hu]
        obtain ⟨w, hw⟩ := x.property
        have hw' : P w = (x : E) := hw
        have hPP : P (P w) = P w := DFunLike.congr_fun hP w
        rw [← hw', hPP]
      · rintro ⟨u, rfl⟩
        exact ⟨(u : E), rfl⟩
    let g : (M ⧸ B_M.range) →ₗ[ℂ] (E ⧸ B.range) :=
      B_M.range.liftQ f (by rw [hker_f])
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_f, Submodule.mkQ_map_self]
    have := hfin.2
    exact Module.Finite.of_injective g hinj
  exact (TauCeti.isFredholm_iff_finite_ker_coker B_M).mpr ⟨hker, hcoker⟩

/-- If a product of two commuting operators `U, V : E →L[ℂ] E` is Fredholm, then `U` is
Fredholm. -/
private theorem isFredholm_left_of_isFredholm_mul_of_commute {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U V : E →L[ℂ] E} (hUV : (U * V).IsFredholm)
    (hcomm : Commute U V) :
    U.IsFredholm := by
  have hfin := (TauCeti.isFredholm_iff_finite_ker_coker (U * V)).mp hUV
  have hker : FiniteDimensional ℂ U.ker := by
    have hle : U.ker ≤ (U * V).ker := fun x hx ↦ by
      change (U * V) x = 0
      rw [hcomm.eq]
      change V (U x) = 0
      rw [show U x = 0 from hx, V.map_zero]
    have := hfin.1
    exact Submodule.finiteDimensional_of_le hle
  have hcoker : FiniteDimensional ℂ (E ⧸ U.range) := by
    have hle : (U * V).range ≤ U.range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨V x, rfl⟩
    have := hfin.2
    exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  exact (TauCeti.isFredholm_iff_finite_ker_coker U).mpr ⟨hker, hcoker⟩

/-- For an isolated sphere `[q]` of `σ_S(A)`, `P_{[q]}` has finite rank if and only if
`Q_q(A)` is a Weyl operator. -/
theorem hasFiniteRange_rieszSphereProjection_iff_isWeylLinearMap {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : IsIsolatedAxialSphere A q) :
    LinearMap.HasFiniteRange (rieszSphereProjection A q : V →ₗ[ℍᵐᵒᵖ] V) ↔
      (sQuadraticPencil q A : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap := by
  set P := rieszSphereProjection A q
  constructor
  · intro hP
    have hP_comp : IsCompactOperator P := isCompactOperator_of_hasFiniteRange_clm hP
    set R := sQuadraticPencil q (A + P)
    have hR_unit : IsUnit R := isUnit_sQuadraticPencil_add_rieszSphereProjection hq
    have hR_weyl : (R : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap :=
      isWeylLinearMap_of_isBrowderLinearMap (isBrowderLinearMap_of_isUnit hR_unit)
    set K' : V →L[ℍᵐᵒᵖ] V :=
      ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)) * P
    have hK'_comp : IsCompactOperator (-K') := by
      have hK1 : IsCompactOperator
          (((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)).restrictScalars ℝ ∘
            (P : V → V)) :=
        hP_comp.clm_comp
          (((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)).restrictScalars ℝ)
      exact hK1.neg
    have hQ_eq : sQuadraticPencil q A = R + (-K') := by
      rw [show R = sQuadraticPencil q A + K' from
        sQuadraticPencil_add_of_isIdempotentElem_commute q (rieszSphereProjection_mul_self hq)
          (commute_rieszSphereProjection hq).symm]
      abel
    have hQ_weyl : ((R + (-K') : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap :=
      isWeylLinearMap_add_of_isCompactOperator hR_weyl hK'_comp
    have hQ_weyl' : ((sQuadraticPencil q A : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap :=
      hQ_eq ▸ hQ_weyl
    exact hQ_weyl'
  · intro hW
    obtain ⟨C, hC⟩ := exists_isSpectralCycle_sliceSphereSet hq
    set T := SliceComplex.liftCLM stdI A
    set Tp := T.toLinearMap.toPMap ⊤
    set P₁ := Tp.rieszProjection C
    have hP₁_eq : SliceComplex.liftCLM stdI P = P₁ := liftCLM_rieszSphereProjection hq hC
    have hP₁_idem : P₁ * P₁ = P₁ := LinearPMap.rieszProjection_mul_self hC
    have hP₁_comm_T : P₁ * T = T * P₁ := by
      rw [← hP₁_eq, ← SliceComplex.liftCLM_mul, ← SliceComplex.liftCLM_mul,
        (commute_rieszSphereProjection hq).eq]
    have hzq_mem : sliceEmbed stdI.val (sliceRep q) ∈ sAxialSphere q :=
      sliceEmbed_re_norm_im_mem_sAxialSphere stdI.property q
    have hQ_eq : sQuadraticPencil q A = sQuadraticPencil (sliceEmbed stdI.val (sliceRep q)) A :=
      (sQuadraticPencil_eq_of_mem_sAxialSphere hzq_mem A).symm
    have hW_slice : (SliceComplex.liftCLM stdI (sQuadraticPencil q A)).IsWeyl :=
      (isWeyl_liftCLM_iff stdI (sQuadraticPencil q A)).mpr hW
    have hF_slice : ((T - sliceRep q • 1) * (T - star (sliceRep q) • 1)).IsFredholm := by
      rw [← liftCLM_sQuadraticPencil stdI A (sliceRep q), ← hQ_eq]
      exact hW_slice.isFredholm
    set B₁ := (T - sliceRep q • 1) * (T - star (sliceRep q) • 1)
    have hcomm_P₁B₁ : Commute P₁ B₁ := by
      have h1 : Commute P₁ (T - sliceRep q • 1) :=
        (show Commute P₁ T from hP₁_comm_T).sub_right ((Commute.one_right P₁).smul_right _)
      have h2 : Commute P₁ (T - star (sliceRep q) • 1) :=
        (show Commute P₁ T from hP₁_comm_T).sub_right ((Commute.one_right P₁).smul_right _)
      exact h1.mul_right h2
    set M := LinearMap.range P₁.toLinearMap
    have hM_closed : IsClosed (M : Set (SliceComplex stdI V)) :=
      LinearPMap.isClosed_range_rieszProjection hC
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have hM_B₁ : ∀ x : M, (B₁.comp M.subtypeL) x ∈ M := by
      rintro ⟨x, y, rfl⟩
      refine ⟨B₁ y, ?_⟩
      exact (DFunLike.congr_fun hcomm_P₁B₁.eq.symm y).symm
    have hF_BM : ((B₁.comp M.subtypeL).codRestrict M hM_B₁).IsFredholm :=
      isFredholm_restrict_range_of_commute hF_slice hP₁_idem hcomm_P₁B₁
    set T_M := Tp.spectralPartOnRange hC
    have hT_M_eq : ∀ x : M, (T_M x : SliceComplex stdI V) = T (x : SliceComplex stdI V) :=
      fun x ↦ LinearPMap.coe_spectralPartOnRange_apply hC x
    have hBM_eq : (B₁.comp M.subtypeL).codRestrict M hM_B₁ =
        (T_M - sliceRep q • 1) * (T_M - star (sliceRep q) • 1) := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      change B₁ (x : SliceComplex stdI V) =
        ((T_M - sliceRep q • 1) ((T_M - star (sliceRep q) • 1) x) : SliceComplex stdI V)
      simp only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub, SetLike.val_smul,
        hT_M_eq]
      rfl
    rw [hBM_eq] at hF_BM
    have hcomm_TM : Commute (T_M - sliceRep q • 1) (T_M - star (sliceRep q) • 1) := by
      have hc1 : Commute T_M (star (sliceRep q) • (1 : M →L[ℂ] M)) :=
        (Commute.one_right T_M).smul_right _
      have hc2 : Commute (sliceRep q • (1 : M →L[ℂ] M)) (T_M - star (sliceRep q) • 1) :=
        (((Commute.one_left T_M).sub_right
          ((Commute.one_right (1 : M →L[ℂ] M)).smul_right (star (sliceRep q)))).smul_left
            (sliceRep q))
      exact ((Commute.refl T_M).sub_right hc1).sub_left hc2
    have hF_left : (T_M - sliceRep q • 1).IsFredholm :=
      isFredholm_left_of_isFredholm_mul_of_commute hF_BM hcomm_TM
    have hF_right : (T_M - star (sliceRep q) • 1).IsFredholm :=
      isFredholm_left_of_isFredholm_mul_of_commute (hcomm_TM.eq ▸ hF_BM) hcomm_TM.symm
    have hfin_M : FiniteDimensional ℂ M := by
      by_contra hinf
      obtain ⟨μ, hμ⟩ := ContinuousLinearMap.essentialSpectrum_nonempty hinf T_M
      have hμ_spec : μ ∈ sliceSphereSet q := by
        rw [← LinearPMap.spectrum_spectralPartOnRange hC]
        exact ContinuousLinearMap.essentialSpectrum_subset_spectrum T_M hμ
      rw [ContinuousLinearMap.mem_essentialSpectrum_iff] at hμ
      rcases hμ_spec with rfl | rfl
      · exact hμ hF_left
      · exact hμ hF_right
    have hP₁_fin : LinearMap.HasFiniteRange P₁.toLinearMap :=
      (Module.Finite.iff_fg).mp hfin_M
    rw [← hP₁_eq] at hP₁_fin
    exact (hasFiniteRange_liftCLM_iff stdI P).mp hP₁_fin

end InvertibilityAndWeyl

end PerturbationAndWeyl

end Quaternion

end

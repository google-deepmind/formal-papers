module

public import PaperLib.Analysis.Sobolev.AddCircle.Algebra

/-!
# Parity-Mean Subspaces, Real Harmonic Series, and Antiderivative Isomorphism on `AddCircle.Sobolev`

This module develops parity and zero-mean Hilbert subspaces (`evenSubmodule`, `oddSubmodule`,
`zeroMeanSubmodule`, `evenZeroMeanSubmodule`) with `CompleteSpace` instances and projections
(`evenProjCLM`, `oddProjCLM`), parity-restricted Sobolev operators (`derivEvenToOddCLM`,
`derivOddToEvenZeroMeanCLM`, `deriv2EvenZeroMeanCLM`, `deriv2OddCLM`, `inclusionEven`,
`inclusionOdd`, `inclusionZeroMean`, `inclusionEvenZeroMean`, `fluctEvenToEvenZeroMeanCLM`,
`mulEvenEvenCLM`, `mulOddOddCLM`, `mulEvenOddCLM`), real cosine/sine Fourier coefficients
(`cosCoeff`, `sinCoeff`) and Parseval expansions, and the periodic antiderivative isomorphism
`derivOddEquiv` (`antiderivEvenZeroMeanCLM`) on `AddCircle.Sobolev T m` (`[Fact (0 < T)]`).

## Main declarations

* Submodules and projections: `AddCircle.Sobolev.evenSubmodule`, `AddCircle.Sobolev.oddSubmodule`,
  `AddCircle.Sobolev.zeroMeanSubmodule`, `AddCircle.Sobolev.evenZeroMeanSubmodule`,
  `AddCircle.Sobolev.evenProjCLM`, `AddCircle.Sobolev.oddProjCLM`,
  `AddCircle.Sobolev.isCompl_evenSubmodule_oddSubmodule`.
* Restricted operators: `AddCircle.Sobolev.cosModeEvenZeroMean`, `AddCircle.Sobolev.sinModeOdd`,
  `AddCircle.Sobolev.derivEvenToOddCLM`, `AddCircle.Sobolev.derivOddToEvenZeroMeanCLM`,
  `AddCircle.Sobolev.deriv2EvenZeroMeanCLM`, `AddCircle.Sobolev.deriv2OddCLM`,
  `AddCircle.Sobolev.inclusionEven`, `AddCircle.Sobolev.inclusionOdd`,
  `AddCircle.Sobolev.inclusionZeroMean`, `AddCircle.Sobolev.inclusionEvenZeroMean`,
  `AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM`, `AddCircle.Sobolev.mulEvenEvenCLM`,
  `AddCircle.Sobolev.mulOddOddCLM`, `AddCircle.Sobolev.mulEvenOddCLM`.
* Harmonic series and antiderivative isomorphism: `AddCircle.Sobolev.cosCoeff`,
  `AddCircle.Sobolev.sinCoeff`, `AddCircle.Sobolev.hasSum_inner_harmonics`,
  `AddCircle.Sobolev.hasSum_fluctCLM_harmonics`, `AddCircle.Sobolev.antiderivEvenZeroMeanCLM`,
  `AddCircle.Sobolev.derivOddEquiv`, `AddCircle.Sobolev.norm_le_norm_antiderivEvenZeroMeanCLM`,
  `AddCircle.Sobolev.norm_antiderivEvenZeroMeanCLM_le`,
  `AddCircle.Sobolev.norm_antiderivEvenZeroMeanCLM_le_coarse`.

## References

* Masashi Aiki, Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex
  Filament*, arXiv:2604.15655 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real

namespace AddCircle.Sobolev

/-! ### Part (i): Closed Parity and Zero-Mean Submodules and Orthogonal Projections -/

section SubmodulesDefs
variable (T : ℝ) [Fact (0 < T)] (m : ℕ)
/-- Closed submodule $H^m_{\mathrm{even}}(\mathrm{AddCircle}\,T)$ (`reflect T m u = u`). -/
def evenSubmodule : Submodule ℝ (Sobolev T m) :=
  LinearMap.ker ((reflect T m).toLinearMap - LinearMap.id)

/-- Closed submodule $H^m_{\mathrm{odd}}(\mathrm{AddCircle}\,T)$ (`reflect T m u = -u`). -/
def oddSubmodule : Submodule ℝ (Sobolev T m) :=
  LinearMap.ker ((reflect T m).toLinearMap + LinearMap.id)

/-- Closed submodule $\dot{H}^m(\mathrm{AddCircle}\,T)$ (`meanCLM T m u = 0`). -/
def zeroMeanSubmodule : Submodule ℝ (Sobolev T m) := LinearMap.ker (meanCLM T m).toLinearMap

/-- Closed submodule $\dot{H}^m_{\mathrm{even}}(\mathrm{AddCircle}\,T)$
(`evenSubmodule T m ⊓ zeroMeanSubmodule T m`). -/
def evenZeroMeanSubmodule : Submodule ℝ (Sobolev T m) := evenSubmodule T m ⊓ zeroMeanSubmodule T m

theorem evenZeroMeanSubmodule_def :
    evenZeroMeanSubmodule T m = evenSubmodule T m ⊓ zeroMeanSubmodule T m := by
  rw [evenZeroMeanSubmodule]

/-- Orthogonal projection `u ↦ (1 / 2) • (u + reflect T m u)` onto even Sobolev elements. -/
def evenProjCLM : Sobolev T m →L[ℝ] Sobolev T m :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Sobolev T m) +
    (reflect T m).toContinuousLinearEquiv.toContinuousLinearMap)

theorem evenProjCLM_def : evenProjCLM T m = (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Sobolev T m) +
    (reflect T m).toContinuousLinearEquiv.toContinuousLinearMap) := by rw [evenProjCLM]

theorem evenProjCLM_apply (u : Sobolev T m) :
    evenProjCLM T m u = (1 / 2 : ℝ) • (u + reflect T m u) := by simp [evenProjCLM]

/-- Orthogonal projection `u ↦ (1 / 2) • (u - reflect T m u)` onto odd Sobolev elements. -/
def oddProjCLM : Sobolev T m →L[ℝ] Sobolev T m :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Sobolev T m) -
    (reflect T m).toContinuousLinearEquiv.toContinuousLinearMap)

theorem oddProjCLM_def : oddProjCLM T m = (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Sobolev T m) -
    (reflect T m).toContinuousLinearEquiv.toContinuousLinearMap) := by rw [oddProjCLM]

theorem oddProjCLM_apply (u : Sobolev T m) :
    oddProjCLM T m u = (1 / 2 : ℝ) • (u - reflect T m u) := by simp [oddProjCLM]
end SubmodulesDefs

section SubmodulesMem
variable {T : ℝ} [Fact (0 < T)] {m : ℕ}
@[simp, grind =] theorem mem_evenSubmodule_iff {u : Sobolev T m} :
    u ∈ evenSubmodule T m ↔ reflect T m u = u := by simp [evenSubmodule, sub_eq_zero]

theorem mem_evenSubmodule_iff_toContinuousMap (hm : 1 ≤ m) {u : Sobolev T m} :
    u ∈ evenSubmodule T m ↔
      ∀ x : AddCircle T, toContinuousMap T hm u (-x) = toContinuousMap T hm u x := by
  rw [mem_evenSubmodule_iff, ← (toContinuousMap_injective T hm).eq_iff, ContinuousMap.ext_iff]
  exact forall_congr' fun x ↦ by rw [toContinuousMap_reflect_apply]

@[simp, grind =] theorem mem_oddSubmodule_iff {u : Sobolev T m} :
    u ∈ oddSubmodule T m ↔ reflect T m u = -u := by simp [oddSubmodule, add_eq_zero_iff_eq_neg]

theorem mem_oddSubmodule_iff_toContinuousMap (hm : 1 ≤ m) {u : Sobolev T m} :
    u ∈ oddSubmodule T m ↔
      ∀ x : AddCircle T, toContinuousMap T hm u (-x) = -toContinuousMap T hm u x := by
  rw [mem_oddSubmodule_iff, ← (toContinuousMap_injective T hm).eq_iff, ContinuousMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [toContinuousMap_reflect_apply, map_neg (toContinuousMap T hm), neg_apply]

@[simp, grind =] theorem mem_zeroMeanSubmodule_iff {u : Sobolev T m} :
    u ∈ zeroMeanSubmodule T m ↔ meanCLM T m u = 0 := by simp [zeroMeanSubmodule]

@[simp, grind =] theorem mem_evenZeroMeanSubmodule_iff {u : Sobolev T m} :
    u ∈ evenZeroMeanSubmodule T m ↔ reflect T m u = u ∧ meanCLM T m u = 0 := by
  rw [evenZeroMeanSubmodule_def, Submodule.mem_inf, mem_evenSubmodule_iff,
    mem_zeroMeanSubmodule_iff]

theorem mem_evenSubmodule_iff_coeff_neg {u : Sobolev T m} :
    u ∈ evenSubmodule T m ↔ ∀ n : ℤ, u.coeff (-n) = u.coeff n := by
  rw [mem_evenSubmodule_iff]
  exact ⟨fun h n ↦ by simpa only [coeff_reflect] using congrArg (fun w ↦ w.coeff n) h,
    fun h ↦ ext_coeff fun n ↦ by rw [coeff_reflect, h n]⟩

theorem mem_evenSubmodule_iff_im_coeff {u : Sobolev T m} :
    u ∈ evenSubmodule T m ↔ ∀ n : ℤ, (u.coeff n).im = 0 := by
  rw [mem_evenSubmodule_iff_coeff_neg]; refine forall_congr' fun n ↦ ?_
  rw [coeff_neg_index]; refine ⟨fun h ↦ ?_, fun h ↦ Complex.ext (by simp) (by simp [h])⟩
  have him := congrArg Complex.im h; simp only [RCLike.star_def, Complex.conj_im] at him; linarith

theorem mem_oddSubmodule_iff_coeff_neg {u : Sobolev T m} :
    u ∈ oddSubmodule T m ↔ ∀ n : ℤ, u.coeff (-n) = -u.coeff n := by
  rw [mem_oddSubmodule_iff]
  exact ⟨fun h n ↦ by simpa only [coeff_reflect, coeff_neg] using congrArg (fun w ↦ w.coeff n) h,
    fun h ↦ ext_coeff fun n ↦ by rw [coeff_reflect, coeff_neg, h n]⟩

theorem mem_oddSubmodule_iff_re_coeff {u : Sobolev T m} :
    u ∈ oddSubmodule T m ↔ ∀ n : ℤ, (u.coeff n).re = 0 := by
  rw [mem_oddSubmodule_iff_coeff_neg]; refine forall_congr' fun n ↦ ?_
  rw [coeff_neg_index]; refine ⟨fun h ↦ ?_, fun h ↦ Complex.ext (by simp [h]) (by simp)⟩
  have hre := congrArg Complex.re h
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith

theorem mem_zeroMeanSubmodule_iff_coeff_zero {u : Sobolev T m} :
    u ∈ zeroMeanSubmodule T m ↔ u.coeff 0 = 0 := by
  rw [mem_zeroMeanSubmodule_iff, meanCLM_def]
  exact ⟨fun h ↦ by rw [← ofReal_re_coeff_zero u, h, Complex.ofReal_zero], fun h ↦ by simp [h]⟩

/-- Every odd Sobolev element has zero spatial mean (`oddSubmodule T m ≤ zeroMeanSubmodule T m`). -/
theorem oddSubmodule_le_zeroMeanSubmodule : oddSubmodule T m ≤ zeroMeanSubmodule T m :=
  fun _ hu ↦ by
    rw [mem_zeroMeanSubmodule_iff, meanCLM_def]; exact (mem_oddSubmodule_iff_re_coeff.1 hu) 0

/-- Even and odd Sobolev elements are orthogonal in `Sobolev T m`. -/
theorem inner_eq_zero_of_mem_even_of_mem_odd {u v : Sobolev T m}
    (hu : u ∈ evenSubmodule T m) (hv : v ∈ oddSubmodule T m) : ⟪u, v⟫_ℝ = 0 := by
  have h := (reflect T m).inner_map_map u v
  rw [mem_evenSubmodule_iff.1 hu, mem_oddSubmodule_iff.1 hv, inner_neg_right] at h; linarith

/-- Constant functions are orthogonal to all elements of `zeroMeanSubmodule T m`. -/
theorem inner_constCLM_eq_zero_of_mem_zeroMean {u : Sobolev T m} (c : ℝ)
    (hu : u ∈ zeroMeanSubmodule T m) : ⟪constCLM T m c, u⟫_ℝ = 0 := by
  rw [inner_constCLM_left, mem_zeroMeanSubmodule_iff.1 hu, mul_zero]

/-- `evenProjCLM T m` fixes every element of `evenSubmodule T m`. -/
theorem evenProjCLM_eq_self_of_mem {u : Sobolev T m} (hu : u ∈ evenSubmodule T m) :
    evenProjCLM T m u = u := by
  rw [evenProjCLM_apply, mem_evenSubmodule_iff.1 hu, ← two_smul ℝ u, smul_smul]; norm_num

/-- `oddProjCLM T m` fixes every element of `oddSubmodule T m`. -/
theorem oddProjCLM_eq_self_of_mem {u : Sobolev T m} (hu : u ∈ oddSubmodule T m) :
    oddProjCLM T m u = u := by
  rw [oddProjCLM_apply, mem_oddSubmodule_iff.1 hu, sub_neg_eq_add, ← two_smul ℝ u, smul_smul]
  norm_num

/-- `evenProjCLM T m` annihilates every element of `oddSubmodule T m`. -/
theorem evenProjCLM_eq_zero_of_mem_odd {u : Sobolev T m} (hu : u ∈ oddSubmodule T m) :
    evenProjCLM T m u = 0 := by
  rw [evenProjCLM_apply, mem_oddSubmodule_iff.1 hu, add_neg_cancel, smul_zero]

/-- `oddProjCLM T m` annihilates every element of `evenSubmodule T m`. -/
theorem oddProjCLM_eq_zero_of_mem_even {u : Sobolev T m} (hu : u ∈ evenSubmodule T m) :
    oddProjCLM T m u = 0 := by
  rw [oddProjCLM_apply, mem_evenSubmodule_iff.1 hu, sub_self, smul_zero]
end SubmodulesMem

section SubmodulesProj
variable (T : ℝ) [Fact (0 < T)] (m : ℕ)
/-- `evenSubmodule T m` is a closed subset of `Sobolev T m`. -/
theorem isClosed_evenSubmodule : IsClosed (evenSubmodule T m : Set (Sobolev T m)) := by
  convert isClosed_eq (reflect T m).continuous continuous_id using 1
  ext; exact mem_evenSubmodule_iff

/-- `oddSubmodule T m` is a closed subset of `Sobolev T m`. -/
theorem isClosed_oddSubmodule : IsClosed (oddSubmodule T m : Set (Sobolev T m)) := by
  convert isClosed_eq (reflect T m).continuous continuous_neg using 1
  ext; exact mem_oddSubmodule_iff

/-- `zeroMeanSubmodule T m` is a closed subset of `Sobolev T m`. -/
theorem isClosed_zeroMeanSubmodule : IsClosed (zeroMeanSubmodule T m : Set (Sobolev T m)) :=
  isClosed_eq (meanCLM T m).continuous continuous_const

/-- `evenZeroMeanSubmodule T m` is a closed subset of `Sobolev T m`. -/
theorem isClosed_evenZeroMeanSubmodule :
    IsClosed (evenZeroMeanSubmodule T m : Set (Sobolev T m)) :=
  (isClosed_evenSubmodule T m).inter (isClosed_zeroMeanSubmodule T m)

/-- Completeness of the Hilbert subspace `evenSubmodule T m`. -/
instance instCompleteSpaceEvenSubmodule : CompleteSpace ↥(evenSubmodule T m) :=
  (isClosed_evenSubmodule T m).completeSpace_coe

/-- Completeness of the Hilbert subspace `oddSubmodule T m`. -/
instance instCompleteSpaceOddSubmodule : CompleteSpace ↥(oddSubmodule T m) :=
  (isClosed_oddSubmodule T m).completeSpace_coe

/-- Completeness of the Hilbert subspace `zeroMeanSubmodule T m`. -/
instance instCompleteSpaceZeroMeanSubmodule : CompleteSpace ↥(zeroMeanSubmodule T m) :=
  (isClosed_zeroMeanSubmodule T m).completeSpace_coe

/-- Completeness of the Hilbert subspace `evenZeroMeanSubmodule T m`. -/
instance instCompleteSpaceEvenZeroMeanSubmodule : CompleteSpace ↥(evenZeroMeanSubmodule T m) :=
  (isClosed_evenZeroMeanSubmodule T m).completeSpace_coe

@[simp] theorem reflect_evenProjCLM (u : Sobolev T m) :
    reflect T m (evenProjCLM T m u) = evenProjCLM T m u := by
  rw [evenProjCLM_apply, map_smul, map_add, reflect_reflect, add_comm]

@[simp] theorem reflect_oddProjCLM (u : Sobolev T m) :
    reflect T m (oddProjCLM T m u) = -oddProjCLM T m u := by
  rw [oddProjCLM_apply, map_smul, map_sub, reflect_reflect, ← smul_neg, neg_sub]

/-- `evenProjCLM T m` lands in `evenSubmodule T m`. -/
theorem evenProjCLM_mem_evenSubmodule (u : Sobolev T m) :
    evenProjCLM T m u ∈ evenSubmodule T m := mem_evenSubmodule_iff.2 (reflect_evenProjCLM T m u)

/-- `oddProjCLM T m` lands in `oddSubmodule T m`. -/
theorem oddProjCLM_mem_oddSubmodule (u : Sobolev T m) :
    oddProjCLM T m u ∈ oddSubmodule T m := mem_oddSubmodule_iff.2 (reflect_oddProjCLM T m u)

@[simp] theorem evenProjCLM_idem (u : Sobolev T m) :
    evenProjCLM T m (evenProjCLM T m u) = evenProjCLM T m u :=
  evenProjCLM_eq_self_of_mem (evenProjCLM_mem_evenSubmodule T m u)

@[simp] theorem oddProjCLM_idem (u : Sobolev T m) :
    oddProjCLM T m (oddProjCLM T m u) = oddProjCLM T m u :=
  oddProjCLM_eq_self_of_mem (oddProjCLM_mem_oddSubmodule T m u)

@[simp] theorem evenProjCLM_oddProjCLM (u : Sobolev T m) :
    evenProjCLM T m (oddProjCLM T m u) = 0 :=
  evenProjCLM_eq_zero_of_mem_odd (oddProjCLM_mem_oddSubmodule T m u)

@[simp] theorem oddProjCLM_evenProjCLM (u : Sobolev T m) :
    oddProjCLM T m (evenProjCLM T m u) = 0 :=
  oddProjCLM_eq_zero_of_mem_even (evenProjCLM_mem_evenSubmodule T m u)

/-- Operator decomposition of the identity into even and odd projections. -/
theorem evenProjCLM_add_oddProjCLM :
    evenProjCLM T m + oddProjCLM T m = ContinuousLinearMap.id ℝ (Sobolev T m) := by
  ext u; rw [add_apply, ContinuousLinearMap.id_apply, evenProjCLM_apply, oddProjCLM_apply,
    ← smul_add, add_add_sub_cancel, ← two_smul ℝ u, smul_smul]; norm_num

/-- Pointwise decomposition `evenProjCLM T m u + oddProjCLM T m u = u`. -/
theorem evenProjCLM_add_oddProjCLM_apply (u : Sobolev T m) :
    evenProjCLM T m u + oddProjCLM T m u = u := by
  simpa using congrArg (fun L : Sobolev T m →L[ℝ] Sobolev T m ↦ L u)
    (evenProjCLM_add_oddProjCLM T m)

/-- `evenSubmodule T m` and `oddSubmodule T m` form complementary submodules of `Sobolev T m`. -/
theorem isCompl_evenSubmodule_oddSubmodule : IsCompl (evenSubmodule T m) (oddSubmodule T m) := by
  refine ⟨disjoint_iff_inf_le.2 fun u ⟨hu, ho⟩ ↦
    inner_self_eq_zero.1 (inner_eq_zero_of_mem_even_of_mem_odd hu ho), codisjoint_iff.2 ?_⟩
  rw [eq_top_iff]; intro u _; rw [← evenProjCLM_add_oddProjCLM_apply T m u]
  exact Submodule.add_mem_sup (evenProjCLM_mem_evenSubmodule T m u)
    (oddProjCLM_mem_oddSubmodule T m u)
end SubmodulesProj

/-! ### Part (ii): Parity under Differentiation, Inclusions, Mean Subtraction, and Products -/

private def restrictSubmoduleCLM {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (p : Submodule ℝ E)
    (q : Submodule ℝ F) (h : ∀ {x : E}, x ∈ p → L x ∈ q) : p →L[ℝ] q :=
  (L.comp p.subtypeL).codRestrict q fun x ↦ h x.property

section OperatorPreservation
variable {T : ℝ} [Fact (0 < T)]
/-- Every derivative `derivCLM T u` has zero spatial mean. -/
theorem derivCLM_mem_zeroMeanSubmodule {m : ℕ} (u : Sobolev T (m + 1)) :
    derivCLM T u ∈ zeroMeanSubmodule T m := mem_zeroMeanSubmodule_iff.2 (meanCLM_derivCLM T m u)

/-- Differentiation sends `evenSubmodule T (m + 1)` into `oddSubmodule T m`. -/
theorem derivCLM_mem_oddSubmodule {m : ℕ} {u : Sobolev T (m + 1)}
    (hu : u ∈ evenSubmodule T (m + 1)) : derivCLM T u ∈ oddSubmodule T m := by
  have h := derivCLM_reflect T m u; rw [mem_evenSubmodule_iff.1 hu] at h
  exact mem_oddSubmodule_iff.2 (neg_eq_iff_eq_neg.1 h.symm)

/-- Differentiation sends `oddSubmodule T (m + 1)` into `evenZeroMeanSubmodule T m`. -/
theorem derivCLM_mem_evenZeroMeanSubmodule {m : ℕ} {u : Sobolev T (m + 1)}
    (hu : u ∈ oddSubmodule T (m + 1)) : derivCLM T u ∈ evenZeroMeanSubmodule T m := by
  have h := derivCLM_reflect T m u; rw [mem_oddSubmodule_iff.1 hu, map_neg] at h
  exact mem_evenZeroMeanSubmodule_iff.2 ⟨neg_inj.1 h.symm, meanCLM_derivCLM T m u⟩

/-- Second-order differentiation sends `evenSubmodule T (m + 2)` into
`evenZeroMeanSubmodule T m`. -/
theorem deriv2CLM_mem_evenZeroMeanSubmodule {m : ℕ} {u : Sobolev T (m + 2)}
    (hu : u ∈ evenSubmodule T (m + 2)) : deriv2CLM T u ∈ evenZeroMeanSubmodule T m := by
  rw [deriv2CLM_apply]; exact derivCLM_mem_evenZeroMeanSubmodule (derivCLM_mem_oddSubmodule hu)

/-- Second-order differentiation sends `oddSubmodule T (m + 2)` into `oddSubmodule T m`. -/
theorem deriv2CLM_mem_oddSubmodule {m : ℕ} {u : Sobolev T (m + 2)}
    (hu : u ∈ oddSubmodule T (m + 2)) : deriv2CLM T u ∈ oddSubmodule T m := by
  rw [deriv2CLM_apply]; exact derivCLM_mem_oddSubmodule (derivCLM_mem_evenZeroMeanSubmodule hu).1

/-- Scale inclusion preserves `evenSubmodule`. -/
theorem inclusion_mem_evenSubmodule {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Sobolev T m₂}
    (hu : u ∈ evenSubmodule T m₂) : inclusion h u ∈ evenSubmodule T m₁ := by
  rw [mem_evenSubmodule_iff, ← inclusion_reflect, mem_evenSubmodule_iff.1 hu]

/-- Scale inclusion preserves `oddSubmodule`. -/
theorem inclusion_mem_oddSubmodule {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Sobolev T m₂}
    (hu : u ∈ oddSubmodule T m₂) : inclusion h u ∈ oddSubmodule T m₁ := by
  rw [mem_oddSubmodule_iff, ← inclusion_reflect, mem_oddSubmodule_iff.1 hu, map_neg]

/-- Scale inclusion preserves `zeroMeanSubmodule`. -/
theorem inclusion_mem_zeroMeanSubmodule {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Sobolev T m₂}
    (hu : u ∈ zeroMeanSubmodule T m₂) : inclusion h u ∈ zeroMeanSubmodule T m₁ := by
  rw [mem_zeroMeanSubmodule_iff, meanCLM_inclusion, mem_zeroMeanSubmodule_iff.1 hu]

/-- Scale inclusion preserves `evenZeroMeanSubmodule`. -/
theorem inclusion_mem_evenZeroMeanSubmodule {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Sobolev T m₂}
    (hu : u ∈ evenZeroMeanSubmodule T m₂) : inclusion h u ∈ evenZeroMeanSubmodule T m₁ :=
  ⟨inclusion_mem_evenSubmodule h hu.1, inclusion_mem_zeroMeanSubmodule h hu.2⟩

/-- Mean subtraction `fluctCLM T m` maps `evenSubmodule T m` into `evenZeroMeanSubmodule T m`. -/
theorem fluctCLM_mem_evenZeroMeanSubmodule {m : ℕ} {u : Sobolev T m}
    (hu : u ∈ evenSubmodule T m) : fluctCLM T m u ∈ evenZeroMeanSubmodule T m := by
  rw [mem_evenZeroMeanSubmodule_iff]; refine ⟨?_, meanCLM_fluctCLM T m u⟩
  rw [fluctCLM_apply, map_sub, reflect_constCLM, mem_evenSubmodule_iff.1 hu]

/-- `fluctCLM T m` acts as the identity on `zeroMeanSubmodule T m`. -/
theorem fluctCLM_eq_self_of_mem_zeroMean {m : ℕ} {u : Sobolev T m}
    (hu : u ∈ zeroMeanSubmodule T m) : fluctCLM T m u = u := by
  rw [fluctCLM_apply, mem_zeroMeanSubmodule_iff.1 hu, map_zero, sub_zero]

/-- `fluctCLM T m` acts as the identity on `oddSubmodule T m`. -/
theorem fluctCLM_eq_self_of_mem_odd {m : ℕ} {u : Sobolev T m} (hu : u ∈ oddSubmodule T m) :
    fluctCLM T m u = u := fluctCLM_eq_self_of_mem_zeroMean (oddSubmodule_le_zeroMeanSubmodule hu)

/-- For `1 ≤ m`, the Sobolev product of two even elements is even. -/
theorem mulCLM_mem_evenSubmodule_of_even_of_even {m : ℕ} (hm : 1 ≤ m) {u v : Sobolev T m}
    (hu : u ∈ evenSubmodule T m) (hv : v ∈ evenSubmodule T m) :
    mulCLM T hm u v ∈ evenSubmodule T m := by
  rw [mem_evenSubmodule_iff, reflect_mulCLM, mem_evenSubmodule_iff.1 hu,
    mem_evenSubmodule_iff.1 hv]

/-- For `1 ≤ m`, the Sobolev product of two odd elements is even. -/
theorem mulCLM_mem_evenSubmodule_of_odd_of_odd {m : ℕ} (hm : 1 ≤ m) {u v : Sobolev T m}
    (hu : u ∈ oddSubmodule T m) (hv : v ∈ oddSubmodule T m) :
    mulCLM T hm u v ∈ evenSubmodule T m := by
  rw [mem_evenSubmodule_iff, reflect_mulCLM, mem_oddSubmodule_iff.1 hu,
    mem_oddSubmodule_iff.1 hv, map_neg (mulCLM T hm), neg_apply, map_neg, neg_neg]

/-- For `1 ≤ m`, the Sobolev product of an even element and an odd element is odd. -/
theorem mulCLM_mem_oddSubmodule_of_even_of_odd {m : ℕ} (hm : 1 ≤ m) {u v : Sobolev T m}
    (hu : u ∈ evenSubmodule T m) (hv : v ∈ oddSubmodule T m) :
    mulCLM T hm u v ∈ oddSubmodule T m := by
  rw [mem_oddSubmodule_iff, reflect_mulCLM, mem_evenSubmodule_iff.1 hu,
    mem_oddSubmodule_iff.1 hv, map_neg]

/-- For `1 ≤ m`, the Sobolev product of an odd element and an even element is odd. -/
theorem mulCLM_mem_oddSubmodule_of_odd_of_even {m : ℕ} (hm : 1 ≤ m) {u v : Sobolev T m}
    (hu : u ∈ oddSubmodule T m) (hv : v ∈ evenSubmodule T m) :
    mulCLM T hm u v ∈ oddSubmodule T m := by
  rw [mem_oddSubmodule_iff, reflect_mulCLM, mem_oddSubmodule_iff.1 hu,
    mem_evenSubmodule_iff.1 hv, map_neg (mulCLM T hm), neg_apply]

/-- Scale inclusion `evenSubmodule T m₂ →L[ℝ] evenSubmodule T m₁` for `m₁ ≤ m₂`. -/
def inclusionEven {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : evenSubmodule T m₂ →L[ℝ] evenSubmodule T m₁ :=
  restrictSubmoduleCLM (inclusion h) _ _ (inclusion_mem_evenSubmodule h)

@[simp, grind =] theorem coe_inclusionEven {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : evenSubmodule T m₂) :
    (inclusionEven h u : Sobolev T m₁) = inclusion h u.val := by rfl

/-- Scale inclusion `oddSubmodule T m₂ →L[ℝ] oddSubmodule T m₁` for `m₁ ≤ m₂`. -/
def inclusionOdd {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : oddSubmodule T m₂ →L[ℝ] oddSubmodule T m₁ :=
  restrictSubmoduleCLM (inclusion h) _ _ (inclusion_mem_oddSubmodule h)

@[simp, grind =] theorem coe_inclusionOdd {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : oddSubmodule T m₂) :
    (inclusionOdd h u : Sobolev T m₁) = inclusion h u.val := by rfl

/-- Scale inclusion `zeroMeanSubmodule T m₂ →L[ℝ] zeroMeanSubmodule T m₁` for `m₁ ≤ m₂`. -/
def inclusionZeroMean {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    zeroMeanSubmodule T m₂ →L[ℝ] zeroMeanSubmodule T m₁ :=
  restrictSubmoduleCLM (inclusion h) _ _ (inclusion_mem_zeroMeanSubmodule h)

@[simp, grind =] theorem coe_inclusionZeroMean {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : zeroMeanSubmodule T m₂) :
    (inclusionZeroMean h u : Sobolev T m₁) = inclusion h u.val := by rfl

/-- Scale inclusion `evenZeroMeanSubmodule T m₂ →L[ℝ] evenZeroMeanSubmodule T m₁` for `m₁ ≤ m₂`. -/
def inclusionEvenZeroMean {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    evenZeroMeanSubmodule T m₂ →L[ℝ] evenZeroMeanSubmodule T m₁ :=
  restrictSubmoduleCLM (inclusion h) _ _ (inclusion_mem_evenZeroMeanSubmodule h)

@[simp, grind =] theorem coe_inclusionEvenZeroMean {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : evenZeroMeanSubmodule T m₂) :
    (inclusionEvenZeroMean h u : Sobolev T m₁) = inclusion h u.val := by rfl
end OperatorPreservation

section BundledLinearOps
variable (T : ℝ) [Fact (0 < T)] (m : ℕ)
/-- Constant functions belong to `evenSubmodule T m`. -/
theorem constCLM_mem_evenSubmodule (c : ℝ) : constCLM T m c ∈ evenSubmodule T m :=
  mem_evenSubmodule_iff.2 (reflect_constCLM T m c)

/-- Cosine harmonics `cosMode T m l` belong to `evenSubmodule T m`. -/
theorem cosMode_mem_evenSubmodule (l : ℕ) : cosMode T m l ∈ evenSubmodule T m :=
  mem_evenSubmodule_iff.2 (reflect_cosMode T m l)

/-- Positive-frequency cosine harmonics (`1 ≤ l`) belong to `evenZeroMeanSubmodule T m`. -/
theorem cosMode_mem_evenZeroMeanSubmodule {l : ℕ} (hl : 1 ≤ l) :
    cosMode T m l ∈ evenZeroMeanSubmodule T m := by
  have hl0 : l ≠ 0 := by omega
  exact mem_evenZeroMeanSubmodule_iff.2 ⟨reflect_cosMode T m l, by simp [hl0]⟩

/-- Sine harmonics `sinMode T m l` belong to `oddSubmodule T m`. -/
theorem sinMode_mem_oddSubmodule (l : ℕ) : sinMode T m l ∈ oddSubmodule T m :=
  mem_oddSubmodule_iff.2 (reflect_sinMode T m l)

/-- Bundled cosine harmonic `cosMode T m l` (`1 ≤ l`) in `evenZeroMeanSubmodule T m`. -/
def cosModeEvenZeroMean {l : ℕ} (hl : 1 ≤ l) : evenZeroMeanSubmodule T m :=
  ⟨cosMode T m l, cosMode_mem_evenZeroMeanSubmodule T m hl⟩

@[simp, grind =] theorem coe_cosModeEvenZeroMean {l : ℕ} (hl : 1 ≤ l) :
    (cosModeEvenZeroMean T m hl : Sobolev T m) = cosMode T m l := by rfl

/-- Bundled sine harmonic `sinMode T m l` in `oddSubmodule T m`. -/
def sinModeOdd (l : ℕ) : oddSubmodule T m := ⟨sinMode T m l, sinMode_mem_oddSubmodule T m l⟩

@[simp, grind =] theorem coe_sinModeOdd (l : ℕ) :
    (sinModeOdd T m l : Sobolev T m) = sinMode T m l := by rfl

@[simp] theorem reflect_fluctCLM (u : Sobolev T m) :
    reflect T m (fluctCLM T m u) = fluctCLM T m (reflect T m u) := by
  rw [fluctCLM_apply, fluctCLM_apply, map_sub, reflect_constCLM, meanCLM_reflect]

/-- Mean subtraction `fluctCLM T m` lands in `zeroMeanSubmodule T m`. -/
theorem fluctCLM_mem_zeroMeanSubmodule (u : Sobolev T m) :
    fluctCLM T m u ∈ zeroMeanSubmodule T m := mem_zeroMeanSubmodule_iff.2 (meanCLM_fluctCLM T m u)

/-- Periodic first derivative restricted to `evenSubmodule T (m + 1) →L[ℝ] oddSubmodule T m`. -/
def derivEvenToOddCLM : evenSubmodule T (m + 1) →L[ℝ] oddSubmodule T m :=
  restrictSubmoduleCLM (derivCLM T (m := m)) _ _ derivCLM_mem_oddSubmodule

@[simp, grind =] theorem coe_derivEvenToOddCLM (u : evenSubmodule T (m + 1)) :
    (derivEvenToOddCLM T m u : Sobolev T m) = derivCLM T u.val := by rfl

/-- Periodic first derivative restricted to
`oddSubmodule T (m + 1) →L[ℝ] evenZeroMeanSubmodule T m`. -/
def derivOddToEvenZeroMeanCLM : oddSubmodule T (m + 1) →L[ℝ] evenZeroMeanSubmodule T m :=
  restrictSubmoduleCLM (derivCLM T (m := m)) _ _ derivCLM_mem_evenZeroMeanSubmodule

@[simp, grind =] theorem coe_derivOddToEvenZeroMeanCLM (u : oddSubmodule T (m + 1)) :
    (derivOddToEvenZeroMeanCLM T m u : Sobolev T m) = derivCLM T u.val := by rfl

/-- Second-order periodic derivative on `evenZeroMeanSubmodule T (m + 2)`. -/
def deriv2EvenZeroMeanCLM : evenZeroMeanSubmodule T (m + 2) →L[ℝ] evenZeroMeanSubmodule T m :=
  restrictSubmoduleCLM (deriv2CLM T (m := m)) _ _ fun hu ↦ deriv2CLM_mem_evenZeroMeanSubmodule hu.1

@[simp, grind =] theorem coe_deriv2EvenZeroMeanCLM (u : evenZeroMeanSubmodule T (m + 2)) :
    (deriv2EvenZeroMeanCLM T m u : Sobolev T m) = deriv2CLM T u.val := by rfl

/-- Second-order periodic derivative restricted to
`oddSubmodule T (m + 2) →L[ℝ] oddSubmodule T m`. -/
def deriv2OddCLM : oddSubmodule T (m + 2) →L[ℝ] oddSubmodule T m :=
  restrictSubmoduleCLM (deriv2CLM T (m := m)) _ _ deriv2CLM_mem_oddSubmodule

@[simp, grind =] theorem coe_deriv2OddCLM (u : oddSubmodule T (m + 2)) :
    (deriv2OddCLM T m u : Sobolev T m) = deriv2CLM T u.val := by rfl

/-- Mean subtraction restricted to `evenSubmodule T m →L[ℝ] evenZeroMeanSubmodule T m`. -/
def fluctEvenToEvenZeroMeanCLM : evenSubmodule T m →L[ℝ] evenZeroMeanSubmodule T m :=
  restrictSubmoduleCLM (fluctCLM T m) _ _ fluctCLM_mem_evenZeroMeanSubmodule

@[simp, grind =] theorem coe_fluctEvenToEvenZeroMeanCLM (u : evenSubmodule T m) :
    (fluctEvenToEvenZeroMeanCLM T m u : Sobolev T m) = fluctCLM T m u.val := by rfl

/-- `fluctEvenToEvenZeroMeanCLM T m` maps `evenSubmodule T m` onto `evenZeroMeanSubmodule T m`. -/
theorem fluctEvenToEvenZeroMeanCLM_surjective :
    Function.Surjective (fluctEvenToEvenZeroMeanCLM T m) := fun f ↦
  ⟨⟨f.val, f.property.1⟩, Subtype.ext (fluctCLM_eq_self_of_mem_zeroMean f.property.2)⟩
end BundledLinearOps

section BundledMulOps
variable (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
private def restrictMulCLM (p₁ p₂ q : Submodule ℝ (Sobolev T m))
    (h : ∀ {u v : Sobolev T m}, u ∈ p₁ → v ∈ p₂ → mulCLM T hm u v ∈ q) :
    p₁ →L[ℝ] p₂ →L[ℝ] q :=
  (LinearMap.mk₂ ℝ (fun (u : p₁) (v : p₂) ↦
      (⟨mulCLM T hm u.val v.val, h u.property v.property⟩ : q))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))).mkContinuous₂
    ‖mulCLM T hm‖ fun u v ↦ (mulCLM T hm).le_opNorm₂ u.val v.val

/-- Continuous bilinear multiplication on `evenSubmodule T m` for `1 ≤ m`. -/
def mulEvenEvenCLM : evenSubmodule T m →L[ℝ] evenSubmodule T m →L[ℝ] evenSubmodule T m :=
  restrictMulCLM T hm _ _ _ (mulCLM_mem_evenSubmodule_of_even_of_even hm)

@[simp, grind =] theorem coe_mulEvenEvenCLM (u v : evenSubmodule T m) :
    (mulEvenEvenCLM T hm u v : Sobolev T m) = mulCLM T hm u.val v.val := by rfl

/-- Continuous bilinear multiplication sending two odd elements to an even element (`1 ≤ m`). -/
def mulOddOddCLM : oddSubmodule T m →L[ℝ] oddSubmodule T m →L[ℝ] evenSubmodule T m :=
  restrictMulCLM T hm _ _ _ (mulCLM_mem_evenSubmodule_of_odd_of_odd hm)

@[simp, grind =] theorem coe_mulOddOddCLM (u v : oddSubmodule T m) :
    (mulOddOddCLM T hm u v : Sobolev T m) = mulCLM T hm u.val v.val := by rfl

/-- Continuous bilinear multiplication sending an even and an odd element to an odd element. -/
def mulEvenOddCLM : evenSubmodule T m →L[ℝ] oddSubmodule T m →L[ℝ] oddSubmodule T m :=
  restrictMulCLM T hm _ _ _ (mulCLM_mem_oddSubmodule_of_even_of_odd hm)

@[simp, grind =] theorem coe_mulEvenOddCLM (u : evenSubmodule T m) (v : oddSubmodule T m) :
    (mulEvenOddCLM T hm u v : Sobolev T m) = mulCLM T hm u.val v.val := by rfl
end BundledMulOps

/-! ### Part (iii): Real Fourier Coefficients and Cosine/Sine Parseval Expansions -/

section CosSinCoeffs
variable (T : ℝ) [hT : Fact (0 < T)]
private def coeffCLM (m : ℕ) (n : ℤ) : Sobolev T m →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun u := u.coeff n, map_add' _ _ := rfl, map_smul' r u := coeff_smul r u n }
    (Real.sqrt T)⁻¹ fun u ↦ by
      have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.2 hT.out
      rw [inv_mul_eq_div, le_div_iff₀ hsqrt, mul_comm]
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg u) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt hT.out.le]
      exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hT.out.le (one_le_derivWeightSq T m n)) (sq_nonneg _)).trans
        (((hasSum_norm_sq u).summable.le_tsum n fun k _ ↦
          mul_nonneg (mul_nonneg hT.out.le (derivWeightSq_nonneg T m k)) (sq_nonneg _)).trans_eq
          (norm_sq_eq_tsum u).symm)

/-- Continuous real-linear `l`-th cosine Fourier coefficient `u ↦ 2 * (u.coeff l).re`. -/
def cosCoeff (m l : ℕ) : Sobolev T m →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM.comp (coeffCLM T m l)

theorem cosCoeff_apply (m l : ℕ) (u : Sobolev T m) : cosCoeff T m l u = 2 * (u.coeff l).re := by rfl

/-- Continuous real-linear `l`-th sine Fourier coefficient `u ↦ -2 * (u.coeff l).im`. -/
def sinCoeff (m l : ℕ) : Sobolev T m →L[ℝ] ℝ := (-2 : ℝ) • Complex.imCLM.comp (coeffCLM T m l)

theorem sinCoeff_apply (m l : ℕ) (u : Sobolev T m) :
    sinCoeff T m l u = -2 * (u.coeff l).im := by rfl

@[simp] theorem cosCoeff_inclusion {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (l : ℕ) (u : Sobolev T m₂) :
    cosCoeff T m₁ l (inclusion h u) = cosCoeff T m₂ l u := by
  rw [cosCoeff_apply, coeff_inclusion, cosCoeff_apply]

@[simp] theorem sinCoeff_inclusion {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (l : ℕ) (u : Sobolev T m₂) :
    sinCoeff T m₁ l (inclusion h u) = sinCoeff T m₂ l u := by
  rw [sinCoeff_apply, coeff_inclusion, sinCoeff_apply]

/-- Inner product of `u` with `cosMode T m l` (`1 ≤ l`) in terms of `cosCoeff T m l u`. -/
theorem inner_cosMode_eq_cosCoeff (m : ℕ) (u : Sobolev T m) {l : ℕ} (hl : 1 ≤ l) :
    ⟪u, cosMode T m l⟫_ℝ = (T / 2) * derivWeightSq T m l * cosCoeff T m l u := by
  rw [inner_cosMode_right T m u hl, cosCoeff_apply]; ring

/-- Inner product of `u` with `sinMode T m l` (`1 ≤ l`) in terms of `sinCoeff T m l u`. -/
theorem inner_sinMode_eq_sinCoeff (m : ℕ) (u : Sobolev T m) {l : ℕ} (hl : 1 ≤ l) :
    ⟪u, sinMode T m l⟫_ℝ = (T / 2) * derivWeightSq T m l * sinCoeff T m l u := by
  rw [inner_sinMode_right T m u hl, sinCoeff_apply]; ring

private theorem inner_zero_eq_integral (u v : Sobolev T 0) :
    ⟪u, v⟫_ℝ = ∫ s : AddCircle T, toLp T 0 u s * toLp T 0 v s := by
  rw [← (equivLpZero T).inner_map_map u v, ← toLp_zero, ← toLp_zero, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [mul_comm])

/-- Physical-space integral formula for `cosCoeff T m l u`. -/
theorem cosCoeff_eq_integral (m l : ℕ) (u : Sobolev T m) :
    cosCoeff T m l u = (2 / T) * ∫ s : AddCircle T,
      toLp T 0 (inclusion (Nat.zero_le m) u) s * toLp T 0 (cosMode T 0 l) s := by
  have hT0 : T ≠ 0 := hT.out.ne'; rw [← inner_zero_eq_integral]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [cosMode_zero, inner_constCLM_right, meanCLM_inclusion, meanCLM_def, cosCoeff_apply,
      Nat.cast_zero]; field_simp
  · rw [inner_cosMode_eq_cosCoeff T 0 _ (Nat.one_le_iff_ne_zero.2 hl), derivWeightSq_zero_order,
      cosCoeff_inclusion]; field_simp

/-- Physical-space integral formula for `sinCoeff T m l u`. -/
theorem sinCoeff_eq_integral (m l : ℕ) (u : Sobolev T m) :
    sinCoeff T m l u = (2 / T) * ∫ s : AddCircle T,
      toLp T 0 (inclusion (Nat.zero_le m) u) s * toLp T 0 (sinMode T 0 l) s := by
  have hT0 : T ≠ 0 := hT.out.ne'; rw [← inner_zero_eq_integral]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [sinMode_zero, inner_zero_right, mul_zero, sinCoeff_apply, Nat.cast_zero, im_coeff_zero,
      mul_zero]
  · rw [inner_sinMode_eq_sinCoeff T 0 _ (Nat.one_le_iff_ne_zero.2 hl), derivWeightSq_zero_order,
      sinCoeff_inclusion]; field_simp

@[simp] theorem cosCoeff_constCLM (m l : ℕ) (c : ℝ) :
    cosCoeff T m l (constCLM T m c) = if l = 0 then 2 * c else 0 := by
  rw [cosCoeff_apply, coeff_constCLM]; by_cases hl : l = 0 <;> simp [hl]

@[simp] theorem sinCoeff_constCLM (m l : ℕ) (c : ℝ) : sinCoeff T m l (constCLM T m c) = 0 := by
  rw [sinCoeff_apply, coeff_constCLM]; split_ifs <;> simp

@[simp] theorem cosCoeff_cosMode (m l k : ℕ) :
    cosCoeff T m l (cosMode T m k) = if l = k then (if l = 0 then 2 else 1) else 0 := by
  rw [cosCoeff_apply, coeff_cosMode]
  by_cases hlk : l = k
  · subst hlk; rcases eq_or_ne l 0 with rfl | hl
    · norm_num
    · have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp [hl, hne]
  · have h : (l : ℤ) ≠ (k : ℤ) ∧ (l : ℤ) ≠ -(k : ℤ) := by omega
    simp [hlk, h.1, h.2]

@[simp] theorem cosCoeff_sinMode (m l k : ℕ) : cosCoeff T m l (sinMode T m k) = 0 := by
  rw [cosCoeff_apply, coeff_sinMode]; split_ifs <;> simp [div_eq_mul_inv]

@[simp] theorem sinCoeff_cosMode (m l k : ℕ) : sinCoeff T m l (cosMode T m k) = 0 := by
  rw [sinCoeff_apply, coeff_cosMode]; split_ifs <;> norm_num

omit T hT in
private theorem one_div_two_mul_I : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  calc (1 : ℂ) = -Complex.I ^ 2 := by simp
    _ = -(Complex.I / 2) * (2 * Complex.I) := by ring

@[simp] theorem sinCoeff_sinMode (m l k : ℕ) :
    sinCoeff T m l (sinMode T m k) = if l = k then (if l = 0 then 0 else 1) else 0 := by
  rw [sinCoeff_apply, coeff_sinMode, one_div_two_mul_I]
  by_cases hlk : l = k
  · subst hlk; rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp [hl, hne]
  · have h : (l : ℤ) ≠ (k : ℤ) ∧ (l : ℤ) ≠ -(k : ℤ) := by omega
    simp [hlk, h.1, h.2]

omit hT in
private theorem derivFactor_natCast (l : ℕ) :
    (2 * Real.pi * Complex.I * ((l : ℕ) : ℤ) / T : ℂ) =
      ((2 * Real.pi * (l : ℝ) / T : ℝ) : ℂ) * Complex.I := by push_cast; ring

@[simp] theorem cosCoeff_derivCLM (m l : ℕ) (u : Sobolev T (m + 1)) :
    cosCoeff T m l (derivCLM T u) = (2 * Real.pi * l / T) * sinCoeff T (m + 1) l u := by
  rw [cosCoeff_apply, sinCoeff_apply, coeff_derivCLM, derivFactor_natCast, mul_assoc,
    Complex.re_ofReal_mul, Complex.I_mul_re]; ring

@[simp] theorem sinCoeff_derivCLM (m l : ℕ) (u : Sobolev T (m + 1)) :
    sinCoeff T m l (derivCLM T u) = -(2 * Real.pi * l / T) * cosCoeff T (m + 1) l u := by
  rw [sinCoeff_apply, cosCoeff_apply, coeff_derivCLM, derivFactor_natCast, mul_assoc,
    Complex.im_ofReal_mul, Complex.I_mul_im]; ring

@[simp] theorem cosCoeff_reflect (m l : ℕ) (u : Sobolev T m) :
    cosCoeff T m l (reflect T m u) = cosCoeff T m l u := by
  rw [cosCoeff_apply, coeff_reflect, coeff_neg_index, RCLike.star_def, Complex.conj_re,
    cosCoeff_apply]

@[simp] theorem sinCoeff_reflect (m l : ℕ) (u : Sobolev T m) :
    sinCoeff T m l (reflect T m u) = -sinCoeff T m l u := by
  rw [sinCoeff_apply, coeff_reflect, coeff_neg_index, RCLike.star_def, Complex.conj_im,
    sinCoeff_apply]; ring
end CosSinCoeffs

section ParsevalAndSeries
variable {T : ℝ} [Fact (0 < T)] {m : ℕ}
theorem mem_evenSubmodule_iff_sinCoeff {u : Sobolev T m} :
    u ∈ evenSubmodule T m ↔ ∀ l : ℕ, 1 ≤ l → sinCoeff T m l u = 0 := by
  rw [mem_evenSubmodule_iff_im_coeff]
  refine ⟨fun h l _ ↦ by rw [sinCoeff_apply, h l, mul_zero], fun h n ↦ ?_⟩
  match n with
  | (0 : ℤ) => exact im_coeff_zero u
  | ((k + 1 : ℕ) : ℤ) => have hk := h (k + 1) (Nat.succ_pos k); rw [sinCoeff_apply] at hk; linarith
  | Int.negSucc k =>
    have hk := h (k + 1) (Nat.succ_pos k); rw [sinCoeff_apply] at hk
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, coeff_neg_index, RCLike.star_def,
      Complex.conj_im]; linarith

theorem mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff {u : Sobolev T m} :
    u ∈ evenZeroMeanSubmodule T m ↔
      meanCLM T m u = 0 ∧ ∀ l : ℕ, 1 ≤ l → sinCoeff T m l u = 0 := by
  rw [evenZeroMeanSubmodule_def, Submodule.mem_inf, mem_evenSubmodule_iff_sinCoeff,
    mem_zeroMeanSubmodule_iff, and_comm]

theorem mem_oddSubmodule_iff_meanCLM_and_cosCoeff {u : Sobolev T m} :
    u ∈ oddSubmodule T m ↔ meanCLM T m u = 0 ∧ ∀ l : ℕ, 1 ≤ l → cosCoeff T m l u = 0 := by
  rw [mem_oddSubmodule_iff_re_coeff]
  refine ⟨fun h ↦ ⟨by rw [meanCLM_def, h 0], fun l _ ↦ by rw [cosCoeff_apply, h l, mul_zero]⟩,
    fun ⟨h0, hc⟩ n ↦ ?_⟩
  match n with
  | (0 : ℤ) => rwa [meanCLM_def] at h0
  | ((k + 1 : ℕ) : ℤ) => have hk := hc (k + 1) (Nat.succ_pos k); rw [cosCoeff_apply] at hk; linarith
  | Int.negSucc k =>
    have hk := hc (k + 1) (Nat.succ_pos k); rw [cosCoeff_apply] at hk
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, coeff_neg_index, RCLike.star_def,
      Complex.conj_re]; linarith

/-- Cosine/sine Parseval `HasSum` identity for the real inner product on `Sobolev T m`. -/
theorem hasSum_inner_harmonics (u v : Sobolev T m) :
    HasSum (fun k : ℕ ↦ (T / 2) * derivWeightSq T m (k + 1) *
        (cosCoeff T m (k + 1) u * cosCoeff T m (k + 1) v +
          sinCoeff T m (k + 1) u * sinCoeff T m (k + 1) v))
      (⟪u, v⟫_ℝ - T * meanCLM T m u * meanCLM T m v) := by
  have hfull := hasSum_inner u v
  set g : ℤ → ℝ := fun n ↦ (T * derivWeightSq T m n) * ((u.coeff n) * star (v.coeff n)).re
  have hg_pos : Summable fun k : ℕ ↦ g ((k : ℤ) + 1) :=
    hfull.summable.comp_injective fun a b hab ↦ by omega
  have hg_neg : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) :=
    hfull.summable.comp_injective fun a b hab ↦ by omega
  have hg_even (n : ℤ) : g (-n) = g n := by
    simp only [g, derivWeightSq_neg, coeff_neg_index, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hg0 : g 0 = T * meanCLM T m u * meanCLM T m v := by
    simp only [g, derivWeightSq_zero_right, mul_one, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, im_coeff_zero, meanCLM_def]; ring
  have htsum : ⟪u, v⟫_ℝ = (∑' k : ℕ, g ((k : ℤ) + 1)) + g 0 + ∑' k : ℕ, g (-((k : ℤ) + 1)) := by
    rw [← hfull.tsum_eq]; exact tsum_of_add_one_of_neg_add_one hg_pos hg_neg
  have h2 : HasSum (fun k : ℕ ↦ 2 * g ((k : ℤ) + 1)) (⟪u, v⟫_ℝ - g 0) := by
    convert hg_pos.hasSum.mul_left 2 using 1
    rw [htsum, tsum_congr fun _ ↦ hg_even _]; ring
  rw [← hg0]; refine h2.congr_fun fun k ↦ ?_
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, cosCoeff_apply, cosCoeff_apply,
    sinCoeff_apply, sinCoeff_apply]
  simp only [g, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Cosine/sine Parseval `tsum` formula for the real inner product on `Sobolev T m`. -/
theorem inner_eq_tsum_harmonics (u v : Sobolev T m) :
    ⟪u, v⟫_ℝ = T * meanCLM T m u * meanCLM T m v + ∑' k : ℕ, (T / 2) * derivWeightSq T m (k + 1) *
      (cosCoeff T m (k + 1) u * cosCoeff T m (k + 1) v +
        sinCoeff T m (k + 1) u * sinCoeff T m (k + 1) v) := by
  rw [(hasSum_inner_harmonics u v).tsum_eq]; ring

/-- Cosine/sine Parseval `HasSum` identity for the squared norm on `Sobolev T m`. -/
theorem hasSum_norm_sq_harmonics (u : Sobolev T m) :
    HasSum (fun k : ℕ ↦ (T / 2) * derivWeightSq T m (k + 1) *
        (cosCoeff T m (k + 1) u ^ 2 + sinCoeff T m (k + 1) u ^ 2))
      (‖u‖ ^ 2 - T * meanCLM T m u ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq, mul_assoc] using hasSum_inner_harmonics u u

/-- Cosine/sine Parseval `tsum` formula for the squared norm on `Sobolev T m`. -/
theorem norm_sq_eq_tsum_harmonics (u : Sobolev T m) :
    ‖u‖ ^ 2 = T * meanCLM T m u ^ 2 + ∑' k : ℕ, (T / 2) * derivWeightSq T m (k + 1) *
      (cosCoeff T m (k + 1) u ^ 2 + sinCoeff T m (k + 1) u ^ 2) := by
  rw [(hasSum_norm_sq_harmonics u).tsum_eq]; ring

omit [Fact (0 < T)] in
private theorem ext_coeff_nonneg {a b : Sobolev T m} (h0 : a.coeff 0 = b.coeff 0)
    (hpos : ∀ j : ℕ, a.coeff ((j + 1 : ℕ) : ℤ) = b.coeff ((j + 1 : ℕ) : ℤ)) : a = b :=
  ext_coeff fun n ↦ match n with
    | (0 : ℤ) => h0
    | ((j + 1 : ℕ) : ℤ) => hpos j
    | Int.negSucc j => by
      rw [show (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega,
        coeff_neg_index, coeff_neg_index, hpos j]

private theorem symm_single_pos_eq_cosMode (k : ℕ) (c : ℝ) :
    (toRealℓ2 T m).symm (lp.single 2 ((k + 1 : ℕ) : ℤ)
      (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (c / 2))) =
      c • cosMode T m (k + 1) := by
  have hw : Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m _).ne'
  refine ext_coeff_nonneg ?_ fun j ↦ ?_
  · have h0 : (0 : ℤ) ≠ ((k + 1 : ℕ) : ℤ) ∧ (0 : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
    rw [coeff_toRealℓ2_symm_zero, coeff_smul, coeff_cosMode, lp.single_apply, Pi.single_apply]
    simp only [h0.1, h0.2, ↓reduceIte, zero_div, Complex.ofReal_zero, add_zero, mul_zero, smul_zero]
  · have hn : Int.negSucc j ≠ ((k + 1 : ℕ) : ℤ) ∧
        ((j + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
    rw [coeff_toRealℓ2_symm_nat_succ, coeff_smul, coeff_cosMode, Complex.real_smul,
      lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [hn.1, hn.2, ↓reduceIte, zero_div, neg_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, mul_one]; rw [mul_div_cancel_left₀ _ hw]
      apply Complex.ext <;> simp; ring
    · have hj : ((j + 1 : ℕ) : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
      simp only [hj, ↓reduceIte, zero_div, mul_zero]; apply Complex.ext <;> simp

private theorem symm_single_negSucc_eq_sinMode (k : ℕ) (c : ℝ) :
    (toRealℓ2 T m).symm (lp.single 2 (Int.negSucc k)
      (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (c / 2))) =
      c • sinMode T m (k + 1) := by
  have hw : Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m _).ne'
  refine ext_coeff_nonneg ?_ fun j ↦ ?_
  · have h0 : (0 : ℤ) ≠ Int.negSucc k ∧ (0 : ℤ) ≠ ((k + 1 : ℕ) : ℤ) ∧
        (0 : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
    rw [coeff_toRealℓ2_symm_zero, coeff_smul, coeff_sinMode, lp.single_apply, Pi.single_apply]
    simp only [h0.1, h0.2.1, h0.2.2, ↓reduceIte, zero_div, Complex.ofReal_zero, sub_zero,
      mul_zero, smul_zero]
  · have hn : ((j + 1 : ℕ) : ℤ) ≠ Int.negSucc k ∧
        ((j + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
    rw [coeff_toRealℓ2_symm_nat_succ, coeff_smul, coeff_sinMode, one_div_two_mul_I,
      Complex.real_smul, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [hn.1, hn.2, ↓reduceIte, zero_div, sub_zero]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, mul_one]; rw [mul_div_cancel_left₀ _ hw]
      apply Complex.ext <;> simp; ring
    · have hneg : Int.negSucc j ≠ Int.negSucc k := fun h ↦ hjk (Int.negSucc.inj h)
      have hj : ((j + 1 : ℕ) : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, hj, ↓reduceIte, zero_div, neg_zero, mul_zero]; apply Complex.ext <;> simp

/-- Every Sobolev element's zero-mean part `fluctCLM T m u` expands unconditionally in
`Sobolev T m` as the real Fourier series of cosine and sine harmonics. -/
theorem hasSum_fluctCLM_harmonics (u : Sobolev T m) :
    HasSum (fun k : ℕ ↦ cosCoeff T m (k + 1) u • cosMode T m (k + 1) +
        sinCoeff T m (k + 1) u • sinMode T m (k + 1)) (fluctCLM T m u) := by
  set y : lp (fun _ : ℤ ↦ ℝ) 2 := toRealℓ2 T m (fluctCLM T m u) with hy_def
  let F : ℤ → Sobolev T m := fun n ↦ (toRealℓ2 T m).symm (lp.single 2 n (y n))
  have hF : HasSum F (fluctCLM T m u) := by
    have hs := (lp.hasSum_single (p := 2) (by norm_num) y).mapL
      ((toRealℓ2ₗᵢ T m).symm.toContinuousLinearEquiv : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] Sobolev T m)
    simpa only [F, hy_def, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_toRealℓ2ₗᵢ_symm,
      LinearEquiv.symm_apply_apply] using hs
  have hF_pos : Summable fun k : ℕ ↦ F ((k : ℤ) + 1) :=
    hF.summable.comp_injective fun a b hab ↦ by omega
  have hF_neg : Summable fun k : ℕ ↦ F (-((k : ℤ) + 1)) :=
    hF.summable.comp_injective fun a b hab ↦ by omega
  have hF0 : F 0 = 0 := by
    have h0 := meanCLM_fluctCLM T m u; rw [meanCLM_def] at h0
    have hy0 : y 0 = 0 := by rw [hy_def, toRealℓ2_apply_zero, h0, mul_zero]
    simp [F, hy0]
  rw [← hF.tsum_eq, tsum_of_add_one_of_neg_add_one hF_pos hF_neg, hF0, add_zero]
  refine (hF_pos.hasSum.add hF_neg.hasSum).congr_fun fun k ↦ ?_
  have hfluct : (fluctCLM T m u).coeff ((k + 1 : ℕ) : ℤ) = u.coeff ((k + 1 : ℕ) : ℤ) := by
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [fluctCLM_apply, coeff_sub, coeff_constCLM]; simp only [hne, ↓reduceIte, sub_zero]
  have hy_pos : y ((k + 1 : ℕ) : ℤ) =
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (cosCoeff T m (k + 1) u / 2) := by
    rw [hy_def, toRealℓ2_apply_nat_succ, hfluct, cosCoeff_apply]; ring
  have hy_neg : y (Int.negSucc k) =
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (sinCoeff T m (k + 1) u / 2) := by
    rw [hy_def, toRealℓ2_apply_negSucc, hfluct, sinCoeff_apply]; ring
  rw [show -((k : ℤ) + 1) = Int.negSucc k by omega,
    show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]; dsimp only [F]
  rw [hy_pos, hy_neg, symm_single_pos_eq_cosMode, symm_single_negSucc_eq_sinMode]

/-- Cosine-only `HasSum` expansion of `fluctCLM T m u` for `u ∈ evenSubmodule T m`. -/
theorem hasSum_fluctCLM_cosMode_of_mem_even {u : Sobolev T m} (hu : u ∈ evenSubmodule T m) :
    HasSum (fun k : ℕ ↦ cosCoeff T m (k + 1) u • cosMode T m (k + 1)) (fluctCLM T m u) := by
  refine (hasSum_fluctCLM_harmonics u).congr_fun fun k ↦ ?_
  rw [mem_evenSubmodule_iff_sinCoeff.1 hu (k + 1) (Nat.succ_pos k), zero_smul, add_zero]

/-- Cosine-only `HasSum` expansion in `Sobolev T m` for `u ∈ evenZeroMeanSubmodule T m`. -/
theorem hasSum_cosMode_of_mem_evenZeroMean {u : Sobolev T m} (hu : u ∈ evenZeroMeanSubmodule T m) :
    HasSum (fun k : ℕ ↦ cosCoeff T m (k + 1) u • cosMode T m (k + 1)) u := by
  simpa only [fluctCLM_eq_self_of_mem_zeroMean hu.2] using
    hasSum_fluctCLM_cosMode_of_mem_even hu.1

/-- Cosine-only `HasSum` expansion inside the Hilbert subspace `evenZeroMeanSubmodule T m`. -/
theorem hasSum_cosModeEvenZeroMean (f : evenZeroMeanSubmodule T m) :
    HasSum (fun k : ℕ ↦ cosCoeff T m (k +
        1) f.val • cosModeEvenZeroMean T m (Nat.succ_pos k)) f := by
  rw [HasSum, tendsto_subtype_rng]
  refine (hasSum_cosMode_of_mem_evenZeroMean f.property).congr' (Eventually.of_forall fun s ↦ ?_)
  have h := map_sum (evenZeroMeanSubmodule T m).subtypeL
    (fun k ↦ cosCoeff T m (k + 1) f.val • cosModeEvenZeroMean T m (Nat.succ_pos k)) s
  simp at h ⊢

/-- Sine-only `HasSum` expansion in `Sobolev T m` for `u ∈ oddSubmodule T m`. -/
theorem hasSum_sinMode_of_mem_odd {u : Sobolev T m} (hu : u ∈ oddSubmodule T m) :
    HasSum (fun k : ℕ ↦ sinCoeff T m (k + 1) u • sinMode T m (k + 1)) u := by
  have h := hasSum_fluctCLM_harmonics u; rw [fluctCLM_eq_self_of_mem_odd hu] at h
  refine h.congr_fun fun k ↦ ?_
  rw [(mem_oddSubmodule_iff_meanCLM_and_cosCoeff.1 hu).2 (k + 1) (Nat.succ_pos k), zero_smul,
    zero_add]

/-- Sine-only `HasSum` expansion inside the Hilbert subspace `oddSubmodule T m`. -/
theorem hasSum_sinModeOdd (u : oddSubmodule T m) :
    HasSum (fun k : ℕ ↦ sinCoeff T m (k + 1) u.val • sinModeOdd T m (k + 1)) u := by
  rw [HasSum, tendsto_subtype_rng]
  refine (hasSum_sinMode_of_mem_odd u.property).congr' (Eventually.of_forall fun s ↦ ?_)
  have h := map_sum (oddSubmodule T m).subtypeL
    (fun k ↦ sinCoeff T m (k + 1) u.val • sinModeOdd T m (k + 1)) s
  simp at h ⊢
end ParsevalAndSeries

/-! ### Part (iv): Periodic Antiderivative and Odd-to-Even Derivative Isomorphism -/

section Antiderivative
variable (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)
private def antiderivCoeff (u : Sobolev T m) (n : ℤ) : ℂ :=
  if n = 0 then 0 else (T / (2 * Real.pi * Complex.I * (n : ℤ)) : ℂ) * u.coeff n

private theorem norm_antiderivFactor (n : ℤ) :
    ‖(T / (2 * Real.pi * Complex.I * (n : ℤ)) : ℂ)‖ = T / (2 * Real.pi * |(n : ℝ)|) := by
  simp [abs_of_pos hT.out, abs_of_pos Real.pi_pos]

omit hT in
private theorem antiderivCoeff_neg (u : Sobolev T m) (n : ℤ) :
    antiderivCoeff T m u (-n) = star (antiderivCoeff T m u n) := by
  by_cases hn : n = 0
  · subst hn; simp [antiderivCoeff]
  · have hneg : -n ≠ 0 := neg_ne_zero.2 hn
    simp only [antiderivCoeff, hn, hneg, ↓reduceIte, star_mul', coeff_neg_index]
    congr 1; simp [RCLike.star_def, div_eq_mul_inv]

private theorem memℓp_antiderivCoeff (u : Sobolev T m) :
    Memℓp (fun n ↦
      TauCeti.CircleSobolev.weight ((m + 1 : ℕ) : ℝ) n • antiderivCoeff T m u n) 2 := by
  refine TauCeti.CircleSobolev.memℓp_of_forall_le (a := u.toCircleSobolev)
    (C := T / Real.pi) fun n ↦ ?_
  have hT0 : 0 < T := hT.out
  by_cases hn : n = 0
  · subst hn; simp only [antiderivCoeff, ↓reduceIte, norm_zero, mul_zero]
    positivity [TauCeti.CircleSobolev.weight_nonneg (m : ℝ) 0]
  · have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hn_pos : 0 < |(n : ℝ)| := zero_lt_one.trans_le hn_abs
    simp only [antiderivCoeff, hn, ↓reduceIte]
    rw [norm_mul, norm_antiderivFactor T n,
      show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl,
      TauCeti.CircleSobolev.weight_add, TauCeti.CircleSobolev.weight_def 1, Real.rpow_one,
      ← coeff_def]
    have hstep : (1 + |(n : ℝ)|) * (T / (2 * Real.pi * |(n : ℝ)|)) ≤ T / Real.pi := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) Real.pi_pos]
      have htp : 0 ≤ T * Real.pi := (mul_pos hT0 Real.pi_pos).le
      exact (by ring : (1 + |(n : ℝ)|) * T * Real.pi = (1 + |(n : ℝ)|) * (T * Real.pi)).trans_le
        ((mul_le_mul_of_nonneg_right (show 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| by linarith) htp).trans_eq
          (by ring))
    exact (by ring : _ = ((1 + |(n : ℝ)|) * (T / (2 * Real.pi * |(n : ℝ)|))) *
      (TauCeti.CircleSobolev.weight (m : ℝ) n * ‖u.coeff n‖)).trans_le
      (mul_le_mul_of_nonneg_right hstep
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ n) (norm_nonneg _)))

private def antiderivSobolevFun (u : Sobolev T m) : Sobolev T (m + 1) :=
  ⟨⟨antiderivCoeff T m u, memℓp_antiderivCoeff T m u⟩, antiderivCoeff_neg T m u⟩

private theorem antiderivSobolevFun_mem_odd (f : evenZeroMeanSubmodule T m) :
    antiderivSobolevFun T m f.val ∈ oddSubmodule T (m + 1) := by
  rw [mem_oddSubmodule_iff_coeff_neg]; intro n
  change antiderivCoeff T m f.val (-n) = -antiderivCoeff T m f.val n
  by_cases hn : n = 0
  · subst hn; simp [antiderivCoeff]
  · have hneg : -n ≠ 0 := neg_ne_zero.2 hn
    simp only [antiderivCoeff, hn, hneg, ↓reduceIte, mem_evenSubmodule_iff_coeff_neg.1
        f.property.1 n,
      Int.cast_neg, mul_neg, div_neg, neg_mul]

private theorem derivWeightSq_one_le_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    derivWeightSq T m 1 ≤ derivWeightSq T m n := by
  have hT0 : 0 < T := hT.out
  have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [derivWeightSq_def, derivWeightSq_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : 2 * Real.pi * (1 : ℝ) / T ≤ 2 * Real.pi * |(n : ℝ)| / T := by gcongr
  have hsq : (2 * Real.pi * |(n : ℝ)| / T) ^ 2 = (2 * Real.pi * (n : ℝ) / T) ^ 2 := by
    rw [div_pow, div_pow, mul_pow (2 * Real.pi), mul_pow (2 * Real.pi), sq_abs]
  calc (2 * Real.pi * ((1 : ℤ) : ℝ) / T) ^ (2 * j)
      = (2 * Real.pi * (1 : ℝ) / T) ^ (2 * j) := by norm_num
    _ ≤ (2 * Real.pi * |(n : ℝ)| / T) ^ (2 * j) := pow_le_pow_left₀ (by positivity) h1 _
    _ = (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) := by rw [pow_mul, pow_mul, hsq]

private theorem norm_sq_antiderivSobolevFun_le (f : evenZeroMeanSubmodule T m) :
    ‖antiderivSobolevFun T m f.val‖ ^ 2 ≤
      (1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) * ‖f.val‖ ^ 2 := by
  have hT0 : 0 < T := hT.out; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hw0 : 0 < derivWeightSq T m 0 := derivWeightSq_pos T m 0
  have hw1 : 0 < T * derivWeightSq T m 1 := mul_pos hT0 (derivWeightSq_pos T m 1)
  refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq (antiderivSobolevFun T m f.val))
    ((hasSum_norm_sq f.val).mul_left (1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))))
  change (T * derivWeightSq T (m + 1) n) * ‖antiderivCoeff T m f.val n‖ ^ 2 ≤ _
  by_cases hn : n = 0
  · subst hn; simp only [antiderivCoeff, ↓reduceIte, norm_zero, sq, mul_zero]; positivity
  · have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hmode : (T * derivWeightSq T (m + 1) n) * ‖antiderivCoeff T m f.val n‖ ^ 2 =
        (T ^ 3 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) + T * derivWeightSq T m n) *
          ‖f.val.coeff n‖ ^ 2 := by
      simp only [antiderivCoeff, hn, ↓reduceIte]
      rw [norm_mul, norm_antiderivFactor T n, derivWeightSq_succ, mul_pow]
      have hsq : (T / (2 * Real.pi * |(n : ℝ)|)) ^ 2 =
          T ^ 2 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by rw [div_pow, mul_pow, sq_abs]; ring
      have hTne : T ≠ 0 := hT0.ne'; rw [hsq]; field_simp; ring
    rw [hmode]
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rw [← sq_abs]; nlinarith
    have hw_le : T * derivWeightSq T m 1 ≤ (n : ℝ) ^ 2 * (T * derivWeightSq T m n) :=
      (one_mul _).symm.trans_le <| mul_le_mul hn_sq
        (mul_le_mul_of_nonneg_left (derivWeightSq_one_le_of_ne_zero T m hn) hT0.le)
        hw1.le (sq_nonneg _)
    have hfrac : T ^ 3 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) ≤
        (T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) * (T * derivWeightSq T m n) := by
      have hn_pos : 0 < (n : ℝ) ^ 2 := zero_lt_one.trans_le hn_sq
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (by ring : _ = (4 * Real.pi ^ 2 * T ^ 3) * (T * derivWeightSq T m 1)).trans_le
        ((mul_le_mul_of_nonneg_left hw_le (by positivity)).trans_eq (by ring))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Periodic Fourier antiderivative `evenZeroMeanSubmodule T m →L[ℝ] oddSubmodule T (m + 1)`
sending mode `n = 0` to `0` and mode `n ≠ 0` to `(T / (2π i n)) * f.1.coeff n`. -/
def antiderivEvenZeroMeanCLM : evenZeroMeanSubmodule T m →L[ℝ] oddSubmodule T (m + 1) :=
  LinearMap.mkContinuous
    { toFun f := ⟨antiderivSobolevFun T m f.val, antiderivSobolevFun_mem_odd T m f⟩
      map_add' f g := Subtype.ext <| ext_coeff fun n ↦ by
        change antiderivCoeff T m (f.val + g.val) n =
          antiderivCoeff T m f.val n + antiderivCoeff T m g.val n
        by_cases hn : n = 0 <;> simp [antiderivCoeff, hn, mul_add]
      map_smul' r f := Subtype.ext <| ext_coeff fun n ↦ by
        rw [RingHom.id_apply]
        change antiderivCoeff T m (r • f.val) n = r • antiderivCoeff T m f.val n
        by_cases hn : n = 0 <;> simp [antiderivCoeff, hn, Complex.real_smul, mul_left_comm] }
    √(1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) fun f ↦ by
      have hT0 : 0 < T := hT.out; have hw1 : 0 < derivWeightSq T m 1 := derivWeightSq_pos T m 1
      have hpos : 0 ≤ 1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1)) := by positivity
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt hpos]; exact norm_sq_antiderivSobolevFun_le T m f

@[simp, grind =] theorem coeff_antiderivEvenZeroMeanCLM (f : evenZeroMeanSubmodule T m) (n : ℤ) :
    (antiderivEvenZeroMeanCLM T m f : Sobolev T (m + 1)).coeff n =
      if n = 0 then 0 else (T / (2 * Real.pi * Complex.I * (n : ℤ)) : ℂ) * f.val.coeff n := by rfl

omit T hT m in
private theorem two_pi_I_intCast_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * (n : ℤ)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero) (Int.cast_ne_zero.2 hn)

@[simp] theorem derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM
    (f : evenZeroMeanSubmodule T m) :
    derivOddToEvenZeroMeanCLM T m (antiderivEvenZeroMeanCLM T m f) = f := by
  apply Subtype.ext; apply ext_coeff; intro n
  rw [coe_derivOddToEvenZeroMeanCLM, coeff_derivCLM, coeff_antiderivEvenZeroMeanCLM]
  by_cases hn : n = 0
  · subst hn; simp [mem_zeroMeanSubmodule_iff_coeff_zero.1 f.property.2]
  · have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
    have hfac := two_pi_I_intCast_ne_zero hn; simp only [hn, ↓reduceIte]; field_simp

@[simp] theorem antiderivEvenZeroMeanCLM_derivOddToEvenZeroMeanCLM (u : oddSubmodule T (m + 1)) :
    antiderivEvenZeroMeanCLM T m (derivOddToEvenZeroMeanCLM T m u) = u := by
  apply Subtype.ext; apply ext_coeff; intro n
  rw [coeff_antiderivEvenZeroMeanCLM, coe_derivOddToEvenZeroMeanCLM, coeff_derivCLM]
  by_cases hn : n = 0
  · subst hn
    exact (mem_zeroMeanSubmodule_iff_coeff_zero.1
        (oddSubmodule_le_zeroMeanSubmodule u.property)).symm
  · have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
    have hfac := two_pi_I_intCast_ne_zero hn; simp only [hn, ↓reduceIte]; field_simp

/-- Topological linear isomorphism $\partial_s \colon H^{m+1}_{\mathrm{odd}}(\mathrm{AddCircle}\,T)
\xrightarrow{\sim} \dot{H}^m_{\mathrm{even}}(\mathrm{AddCircle}\,T)$ with inverse
`antiderivEvenZeroMeanCLM T m`. -/
def derivOddEquiv : oddSubmodule T (m + 1) ≃L[ℝ] evenZeroMeanSubmodule T m :=
  ContinuousLinearEquiv.ofContinuousLinearMap (derivOddToEvenZeroMeanCLM T m)
    (antiderivEvenZeroMeanCLM T m)
    (ContinuousLinearMap.ext (derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM T m))
    (ContinuousLinearMap.ext (antiderivEvenZeroMeanCLM_derivOddToEvenZeroMeanCLM T m))

@[simp, grind =] theorem derivOddEquiv_apply (u : oddSubmodule T (m + 1)) :
    derivOddEquiv T m u = derivOddToEvenZeroMeanCLM T m u := by rfl

@[simp, grind =] theorem derivOddEquiv_symm_apply (f : evenZeroMeanSubmodule T m) :
    (derivOddEquiv T m).symm f = antiderivEvenZeroMeanCLM T m f := by rfl

@[simp] theorem antiderivEvenZeroMeanCLM_cosModeEvenZeroMean {l : ℕ} (hl : 1 ≤ l) :
    antiderivEvenZeroMeanCLM T m (cosModeEvenZeroMean T m hl) =
      (T / (2 * Real.pi * l)) • sinModeOdd T (m + 1) l := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hT0 : T ≠ 0 := hT.out.ne'; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  apply (derivOddEquiv T m).injective
  rw [derivOddEquiv_apply, derivOddEquiv_apply, derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM]
  apply Subtype.ext
  rw [coe_cosModeEvenZeroMean, coe_derivOddToEvenZeroMeanCLM, Submodule.coe_smul_of_tower,
    coe_sinModeOdd, map_smul, derivCLM_sinMode, smul_smul]
  have hmul : (T / (2 * Real.pi * (l : ℝ))) * (2 * Real.pi * (l : ℝ) / T) = 1 := by field_simp
  rw [hmul, one_smul]

/-- Sine Fourier coefficient of `antiderivEvenZeroMeanCLM T m f` at frequency `1 ≤ l`. -/
theorem sinCoeff_antiderivEvenZeroMeanCLM (f : evenZeroMeanSubmodule T m) {l : ℕ} (hl : 1 ≤ l) :
    sinCoeff T (m + 1) l (antiderivEvenZeroMeanCLM T m f).val =
      (T / (2 * Real.pi * l)) * cosCoeff T m l f.val := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hT0 : T ≠ 0 := hT.out.ne'; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hc := congrArg (cosCoeff T m l ∘ Subtype.val)
    (derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM T m f)
  simp only [Function.comp_apply, coe_derivOddToEvenZeroMeanCLM, cosCoeff_derivCLM] at hc
  calc sinCoeff T (m + 1) l (antiderivEvenZeroMeanCLM T m f).val
      = (T / (2 * Real.pi * l)) *
          ((2 * Real.pi * l / T) * sinCoeff T (m + 1) l (antiderivEvenZeroMeanCLM T m f).val) := by
        field_simp
    _ = (T / (2 * Real.pi * l)) * cosCoeff T m l f.val := by rw [hc]

/-- Lower norm bound `‖f‖ ≤ ‖antiderivEvenZeroMeanCLM T m f‖` (`derivCLM` is contractive). -/
theorem norm_le_norm_antiderivEvenZeroMeanCLM (f : evenZeroMeanSubmodule T m) :
    ‖f‖ ≤ ‖antiderivEvenZeroMeanCLM T m f‖ := by
  calc ‖f‖ = ‖derivOddToEvenZeroMeanCLM T m (antiderivEvenZeroMeanCLM T m f)‖ := by
        rw [derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM]
    _ = ‖derivCLM T (antiderivEvenZeroMeanCLM T m f).val‖ := rfl
    _ ≤ ‖(antiderivEvenZeroMeanCLM T m f).val‖ := norm_derivCLM_le T _
    _ = ‖antiderivEvenZeroMeanCLM T m f‖ := rfl

/-- Sharp upper norm bound on `antiderivEvenZeroMeanCLM T m f` attained at mode `l = 1`. -/
theorem norm_antiderivEvenZeroMeanCLM_le (f : evenZeroMeanSubmodule T m) :
    ‖antiderivEvenZeroMeanCLM T m f‖ ≤
      √(1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) * ‖f‖ :=
  (antiderivEvenZeroMeanCLM T m).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg f))

/-- Coarse order-independent upper norm bound on `antiderivEvenZeroMeanCLM T m f`. -/
theorem norm_antiderivEvenZeroMeanCLM_le_coarse (f : evenZeroMeanSubmodule T m) :
    ‖antiderivEvenZeroMeanCLM T m f‖ ≤ √(1 + (T / (2 * Real.pi)) ^ 2) * ‖f‖ := by
  refine (norm_antiderivEvenZeroMeanCLM_le T m f).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg f))
  have hT0 : 0 < T := hT.out; have hpi : 0 < Real.pi := Real.pi_pos
  have hw1 : 1 ≤ derivWeightSq T m 1 := one_le_derivWeightSq T m 1
  have hfrac : T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1)) ≤
      T ^ 3 / (4 * Real.pi ^ 2 * T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hT0.le hw1) (by positivity))
  have hsimp : T ^ 3 / (4 * Real.pi ^ 2 * T) = (T / (2 * Real.pi)) ^ 2 := by field_simp; ring
  linarith
end Antiderivative

/-- Unconditional sine-series expansion of `antiderivEvenZeroMeanCLM T m f` in
`oddSubmodule T (m + 1)`. -/
theorem hasSum_antiderivEvenZeroMeanCLM {T : ℝ} [Fact (0 < T)] {m : ℕ}
    (f : evenZeroMeanSubmodule T m) :
    HasSum (fun k : ℕ ↦ ((T / (2 * Real.pi * (k + 1 : ℕ))) * cosCoeff T m (k + 1) f.val) •
      sinModeOdd T (m + 1) (k + 1)) (antiderivEvenZeroMeanCLM T m f) := by
  refine (hasSum_sinModeOdd (antiderivEvenZeroMeanCLM T m f)).congr_fun fun k ↦ ?_
  rw [sinCoeff_antiderivEvenZeroMeanCLM T m f (Nat.succ_pos k)]

end AddCircle.Sobolev

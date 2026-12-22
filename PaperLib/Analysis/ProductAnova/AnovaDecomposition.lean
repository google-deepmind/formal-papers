module

public import PaperLib.Analysis.ProductAnova.WienerSpace
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# General ANOVA Decomposition in Product `L²` Spaces

This module develops coordinatewise ANOVA decompositions for square-integrable functions on a
finite product measure space $L^2(\bigotimes_{i \in \iota} \mu_i)$ equipped with a product
Hilbert basis `TauCeti.piHilbertBasis b`. Each subset $u \subseteq \iota$ defines the closed
ANOVA subspace `MeasureTheory.anovaSubmodule` spanned by product basis elements whose frequency
support equals $u$, and the ANOVA term `MeasureTheory.anovaTerm` is the orthogonal projection onto
that subspace. When the zeroth coordinate basis modes are almost everywhere equal to $1$, every
ANOVA term admits a measurable representative depending only on the coordinates in $u$, and the
probabilistic variance decomposes cleanly across nonempty subsets into global sensitivity indices.
When paired with the Hilbert-basis Wiener space `MeasureTheory.wienerSubmodule`, ANOVA terms and
truncations preserve Wiener membership, decompose the Wiener norm additively, and admit pointwise
coordinate-independent continuous representatives.

## Main declarations

* `Function.coeffSupp`: the `Finset` of coordinates where a multi-index is nonzero.
* `MeasureTheory.anovaSubmodule`, `MeasureTheory.anovaTerm`, `MeasureTheory.anovaTrunc`: closed
  ANOVA subspaces, orthogonal projection operators onto interaction subsets, and truncated ANOVA
  operators.
* `MeasureTheory.repr_anovaTerm`, `MeasureTheory.inner_anovaTerm_eq_zero_of_ne`,
  `MeasureTheory.hasSum_anovaTerm`, `MeasureTheory.norm_sq_anovaTerm_eq_tsum`,
  `MeasureTheory.sum_anovaTerm_eq`, `MeasureTheory.sum_norm_sq_anovaTerm_eq`,
  `MeasureTheory.eq_anovaTerm_of_sum_eq`, `MeasureTheory.norm_sq_sub_anovaTrunc`: basis-coordinate
  characterization, pairwise orthogonality, Parseval decomposition, and uniqueness of the ANOVA
  decomposition.
* `MeasureTheory.piHilbertBasis_zero_ae_one`,
  `MeasureTheory.coeFn_piHilbertBasis_mem_range_compMeasurePreserving`,
  `MeasureTheory.exists_dependsOn_coeFn_anovaTerm`,
  `MeasureTheory.exists_dependsOn_coeFn_anovaTrunc`: coordinate-independence representatives via
  measure-preserving coordinate projections and `DependsOn`.
* `MeasureTheory.probMean`, `MeasureTheory.probVariance`,
  `MeasureTheory.globalSensitivityIndex`: expectation, variance, and guarded global sensitivity
  indices on probability `L²` spaces and product ANOVA decompositions.
* `MeasureTheory.mem_wienerSubmodule_anovaTerm`, `MeasureTheory.wienerNorm_anovaTerm_eq_tsum`,
  `MeasureTheory.sum_wienerNorm_anovaTerm_eq`, `MeasureTheory.mem_wienerSubmodule_anovaTrunc`,
  `MeasureTheory.wienerNorm_anovaTrunc_eq`, `MeasureTheory.piContinuousMap`,
  `MeasureTheory.dependsOn_wienerContinuousRep_anovaTerm`,
  `MeasureTheory.dependsOn_wienerContinuousRep_anovaTrunc`,
  `MeasureTheory.piHilbertBasis_eq_toLp_piContinuousMap`,
  `MeasureTheory.wienerContinuousRep_anovaTerm_ae_eq`,
  `MeasureTheory.wienerContinuousRep_anovaTrunc_ae_eq`: Wiener–ANOVA norm additivity and continuous
  coordinate-independent representatives.

## References

* Daniel Potts, Pascal Schröter, *ANOVA approximation with mixed tensor product basis on
  scattered points*, arXiv:2306.09174 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Function

section CoeffSupp

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]

/-- The finite set of coordinates where a dependent multi-index `k : ∀ i, κ i` is nonzero. -/
def coeffSupp (k : ∀ i, κ i) : Finset ι :=
  Finset.univ.filter fun i ↦ k i ≠ 0

/-- Defining equation for `Function.coeffSupp`. -/
theorem coeffSupp_def (k : ∀ i, κ i) :
    coeffSupp k = Finset.univ.filter fun i ↦ k i ≠ 0 := by
  unfold coeffSupp
  rfl

@[simp, grind =]
theorem mem_coeffSupp_iff (k : ∀ i, κ i) (i : ι) :
    i ∈ coeffSupp k ↔ k i ≠ 0 := by
  simp [coeffSupp_def]

@[simp]
theorem coe_coeffSupp (k : ∀ i, κ i) :
    (coeffSupp k : Set ι) = {i | k i ≠ 0} := by
  ext i
  simp

@[simp]
theorem coeffSupp_zero : coeffSupp (0 : ∀ i, κ i) = ∅ := by
  ext i
  simp

@[simp, grind =]
theorem coeffSupp_eq_empty_iff (k : ∀ i, κ i) :
    coeffSupp k = ∅ ↔ k = 0 := by
  simp [Finset.ext_iff, funext_iff]

/-- A multi-index with nonempty coordinate support is nonzero. -/
theorem ne_zero_of_coeffSupp_ne_empty {k : ∀ i, κ i} (hk : coeffSupp k ≠ ∅) : k ≠ 0 :=
  fun h ↦ hk (by simp [h])

/-- A multi-index has full coordinate support if and only if every entry is nonzero. -/
theorem coeffSupp_eq_univ_iff (k : ∀ i, κ i) :
    coeffSupp k = Finset.univ ↔ ∀ i, k i ≠ 0 := by
  simp [Finset.ext_iff]

end CoeffSupp

end Function

namespace MeasureTheory

section AnovaDecomposition

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
  {κ : ι → Type*} [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i)))

/-- The closed ANOVA subspace of `L²(Measure.pi μ)` spanned by product basis elements whose
multi-index coordinate support equals `u`. -/
noncomputable def anovaSubmodule (u : Finset ι) : Submodule ℂ (Lp ℂ 2 (Measure.pi μ)) :=
  (Submodule.span ℂ
    {v | ∃ k : ∀ i, κ i,
      Function.coeffSupp k = u ∧ v = TauCeti.piHilbertBasis b k}).topologicalClosure

/-- Defining equation for `MeasureTheory.anovaSubmodule`. -/
theorem anovaSubmodule_def (u : Finset ι) :
    anovaSubmodule μ b u =
      (Submodule.span ℂ
        {v | ∃ k : ∀ i, κ i,
          Function.coeffSupp k = u ∧ v = TauCeti.piHilbertBasis b k}).topologicalClosure := by
  unfold anovaSubmodule
  rfl

/-- Every ANOVA subspace `anovaSubmodule μ b u` is closed in `L²(Measure.pi μ)`. -/
theorem isClosed_anovaSubmodule (u : Finset ι) :
    IsClosed (anovaSubmodule μ b u : Set (Lp ℂ 2 (Measure.pi μ))) := by
  rw [anovaSubmodule_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Every ANOVA subspace admits an orthogonal projection. -/
instance instHasOrthogonalProjectionAnovaSubmodule (u : Finset ι) :
    (anovaSubmodule μ b u).HasOrthogonalProjection :=
  have : CompleteSpace (anovaSubmodule μ b u) :=
    (isClosed_anovaSubmodule μ b u).completeSpace_coe
  .ofCompleteSpace _

/-- The `u`-th ANOVA term operator on `L²(Measure.pi μ)`, defined as the orthogonal projection
onto `anovaSubmodule μ b u`. -/
noncomputable def anovaTerm (u : Finset ι) :
    Lp ℂ 2 (Measure.pi μ) →L[ℂ] Lp ℂ 2 (Measure.pi μ) :=
  (anovaSubmodule μ b u).starProjection

/-- Defining equation for `MeasureTheory.anovaTerm`. -/
theorem anovaTerm_def (u : Finset ι) :
    anovaTerm μ b u = (anovaSubmodule μ b u).starProjection := by
  unfold anovaTerm
  rfl

/-- Any product basis vector with coordinate support `u` lies in `anovaSubmodule μ b u`. -/
theorem mem_anovaSubmodule_piHilbertBasis_of_coeffSupp {u : Finset ι} {k : ∀ i, κ i}
    (hk : Function.coeffSupp k = u) :
    TauCeti.piHilbertBasis b k ∈ anovaSubmodule μ b u := by
  rw [anovaSubmodule_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- Any product basis vector whose coordinate support differs from `u` is orthogonal to
`anovaSubmodule μ b u`. -/
theorem piHilbertBasis_mem_orthogonal_anovaSubmodule_of_coeffSupp_ne {u : Finset ι} {k : ∀ i, κ i}
    (hk : Function.coeffSupp k ≠ u) :
    TauCeti.piHilbertBasis b k ∈ (anovaSubmodule μ b u)ᗮ := by
  classical
  rw [anovaSubmodule_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction (p := fun v _ ↦ ⟪v, TauCeti.piHilbertBasis b k⟫_ℂ = 0)
    ?_ (inner_zero_left _)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
  rintro _ ⟨k', hk', rfl⟩
  have hne : k' ≠ k := fun h ↦ hk (h ▸ hk')
  rw [orthonormal_iff_ite.mp (TauCeti.piHilbertBasis b).orthonormal k' k]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

@[simp]
theorem anovaTerm_mem_anovaSubmodule (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTerm μ b u f ∈ anovaSubmodule μ b u := by
  rw [anovaTerm_def]
  exact (anovaSubmodule μ b u).starProjection_apply_mem f

/-- Every vector in `anovaSubmodule μ b u` is fixed by `anovaTerm μ b u`. -/
theorem anovaTerm_eq_self_of_mem {u : Finset ι} {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ anovaSubmodule μ b u) :
    anovaTerm μ b u f = f := by
  rw [anovaTerm_def]
  exact (anovaSubmodule μ b u).starProjection_eq_self_iff.mpr hf

/-- `anovaTerm μ b u` fixes a product basis vector whose coordinate support equals `u`. -/
theorem anovaTerm_piHilbertBasis_of_coeffSupp_eq {u : Finset ι} {k : ∀ i, κ i}
    (hk : Function.coeffSupp k = u) :
    anovaTerm μ b u (TauCeti.piHilbertBasis b k) = TauCeti.piHilbertBasis b k :=
  anovaTerm_eq_self_of_mem μ b (mem_anovaSubmodule_piHilbertBasis_of_coeffSupp μ b hk)

/-- `anovaTerm μ b u` annihilates a product basis vector whose coordinate support differs from
`u`. -/
theorem anovaTerm_piHilbertBasis_of_coeffSupp_ne {u : Finset ι} {k : ∀ i, κ i}
    (hk : Function.coeffSupp k ≠ u) :
    anovaTerm μ b u (TauCeti.piHilbertBasis b k) = 0 := by
  rw [anovaTerm_def]
  exact (anovaSubmodule μ b u).starProjection_apply_eq_zero_iff.mpr
    (piHilbertBasis_mem_orthogonal_anovaSubmodule_of_coeffSupp_ne μ b hk)

/-- Action of `anovaTerm μ b u` on a product Hilbert basis vector. -/
theorem anovaTerm_piHilbertBasis_eq_ite [DecidableEq ι] (u : Finset ι) (k : ∀ i, κ i) :
    anovaTerm μ b u (TauCeti.piHilbertBasis b k) =
      if Function.coeffSupp k = u then TauCeti.piHilbertBasis b k else 0 := by
  split_ifs with hk
  · exact anovaTerm_piHilbertBasis_of_coeffSupp_eq μ b hk
  · exact anovaTerm_piHilbertBasis_of_coeffSupp_ne μ b hk

/-- Coordinates of `anovaTerm μ b u f` agree with those of `f` on multi-indices of support `u`. -/
theorem repr_anovaTerm_of_coeffSupp_eq {u : Finset ι} (f : Lp ℂ 2 (Measure.pi μ))
    {k : ∀ i, κ i} (hk : Function.coeffSupp k = u) :
    (TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k =
      (TauCeti.piHilbertBasis b).repr f k := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, anovaTerm_def,
    ← (anovaSubmodule μ b u).inner_starProjection_left_eq_right, ← anovaTerm_def,
    anovaTerm_piHilbertBasis_of_coeffSupp_eq μ b hk]

/-- Coordinates of `anovaTerm μ b u f` vanish on multi-indices whose support differs from `u`. -/
theorem repr_anovaTerm_of_coeffSupp_ne {u : Finset ι} (f : Lp ℂ 2 (Measure.pi μ))
    {k : ∀ i, κ i} (hk : Function.coeffSupp k ≠ u) :
    (TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k = 0 := by
  rw [HilbertBasis.repr_apply_apply, anovaTerm_def,
    ← (anovaSubmodule μ b u).inner_starProjection_left_eq_right, ← anovaTerm_def,
    anovaTerm_piHilbertBasis_of_coeffSupp_ne μ b hk, inner_zero_left]

/-- **Basis-coordinate formula for ANOVA terms.** The `k`-th product-basis coordinate of
`anovaTerm μ b u f` equals that of `f` when `coeffSupp k = u` and `0` otherwise. -/
@[simp, grind =]
theorem repr_anovaTerm [DecidableEq ι] (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ))
    (k : ∀ i, κ i) :
    (TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k =
      if Function.coeffSupp k = u then (TauCeti.piHilbertBasis b).repr f k else 0 := by
  split_ifs with hk
  · exact repr_anovaTerm_of_coeffSupp_eq μ b f hk
  · exact repr_anovaTerm_of_coeffSupp_ne μ b f hk

/-- Each ANOVA projection operator is idempotent. -/
@[simp]
theorem anovaTerm_idem (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTerm μ b u (anovaTerm μ b u f) = anovaTerm μ b u f :=
  anovaTerm_eq_self_of_mem μ b (anovaTerm_mem_anovaSubmodule μ b u f)

/-- Distinct ANOVA projections compose to zero. -/
theorem anovaTerm_comp_anovaTerm_of_ne {u v : Finset ι} (huv : u ≠ v)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTerm μ b u (anovaTerm μ b v f) = 0 := by
  classical
  refine (TauCeti.piHilbertBasis b).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [repr_anovaTerm, map_zero, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with hku
  · exact repr_anovaTerm_of_coeffSupp_ne μ b f (fun hkv ↦ huv (hku.symm.trans hkv))
  · rfl

/-- Distinct ANOVA submodules are pairwise orthogonal. -/
theorem anovaSubmodule_orthogonal_of_ne {u v : Finset ι} (huv : u ≠ v) :
    anovaSubmodule μ b u ⟂ anovaSubmodule μ b v := by
  intro f hf g hg
  rw [← anovaTerm_eq_self_of_mem μ b hf, ← anovaTerm_eq_self_of_mem μ b hg, anovaTerm_def μ b v,
    (anovaSubmodule μ b v).inner_starProjection_left_eq_right, ← anovaTerm_def,
    anovaTerm_comp_anovaTerm_of_ne μ b huv.symm, inner_zero_right]

/-- Distinct ANOVA terms of any two `L²` functions are orthogonal. -/
theorem inner_anovaTerm_eq_zero_of_ne {u v : Finset ι} (huv : u ≠ v)
    (f g : Lp ℂ 2 (Measure.pi μ)) :
    inner ℂ (anovaTerm μ b u f) (anovaTerm μ b v g) = 0 :=
  (anovaSubmodule_orthogonal_of_ne μ b huv).inner_eq
    (anovaTerm_mem_anovaSubmodule μ b u f) (anovaTerm_mem_anovaSubmodule μ b v g)

/-- **Series expansion of an ANOVA term.** `anovaTerm μ b u f` is the unconditional `L²` sum of
the product basis expansion of `f` restricted to multi-indices with coordinate support `u`. -/
theorem hasSum_anovaTerm (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    HasSum
      (fun k : {k : ∀ i, κ i // Function.coeffSupp k = u} ↦
        (TauCeti.piHilbertBasis b).repr f k.val • TauCeti.piHilbertBasis b k.val)
      (anovaTerm μ b u f) := by
  have hfull := (TauCeti.piHilbertBasis b).hasSum_repr (anovaTerm μ b u f)
  have hsub :
      Function.support
        (fun k : ∀ i, κ i ↦
          (TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k •
            TauCeti.piHilbertBasis b k) ⊆
        {k : ∀ i, κ i | Function.coeffSupp k = u} := by
    intro k hk
    by_contra hne
    apply hk
    simp [repr_anovaTerm_of_coeffSupp_ne μ b f hne]
  have hres := (hasSum_subtype_iff_of_support_subset hsub).mpr hfull
  refine hres.congr_fun fun k ↦ ?_
  simp [repr_anovaTerm_of_coeffSupp_eq μ b f k.property]

/-- **Parseval identity for a single ANOVA term.** -/
theorem norm_sq_anovaTerm_eq_tsum (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    ‖anovaTerm μ b u f‖ ^ 2 =
      ∑' k : {k : ∀ i, κ i // Function.coeffSupp k = u},
        ‖(TauCeti.piHilbertBasis b).repr f k.val‖ ^ 2 := by
  have hparseval :
      HasSum
        (fun k : ∀ i, κ i ↦ ‖(TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k‖ ^ 2)
        (‖anovaTerm μ b u f‖ ^ 2) := by
    simpa only [HilbertBasis.repr_apply_apply] using
      (TauCeti.piHilbertBasis b).hasSum_norm_inner_sq (anovaTerm μ b u f)
  have hsub :
      Function.support
        (fun k : ∀ i, κ i ↦ ‖(TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k‖ ^ 2) ⊆
        {k : ∀ i, κ i | Function.coeffSupp k = u} := by
    intro k hk
    by_contra hne
    apply hk
    simp [repr_anovaTerm_of_coeffSupp_ne μ b f hne]
  have hres := (hasSum_subtype_iff_of_support_subset hsub).mpr hparseval
  refine hres.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  simp [repr_anovaTerm_of_coeffSupp_eq μ b f k.property]

/-- **Orthogonal ANOVA decomposition.** Every `f ∈ L²(Measure.pi μ)` is the finite sum of its
ANOVA terms over all subsets `u : Finset ι`. -/
theorem sum_anovaTerm_eq (f : Lp ℂ 2 (Measure.pi μ)) :
    ∑ u : Finset ι, anovaTerm μ b u f = f := by
  classical
  refine (TauCeti.piHilbertBasis b).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single (Function.coeffSupp k)]
  · exact repr_anovaTerm_of_coeffSupp_eq μ b f rfl
  · intro u _ hu
    exact repr_anovaTerm_of_coeffSupp_ne μ b f (Ne.symm hu)
  · intro hk
    exact absurd (Finset.mem_univ _) hk

private theorem norm_sq_sum_of_inner_eq_zero {E ι' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι') (g : ι' → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (g i) (g j) = 0) :
    ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hinner : inner ℂ (g a) (∑ i ∈ s, g i) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s)
          i (Finset.mem_insert_of_mem hi) fun hia ↦ ha (hia ▸ hi)
      have hsq : ‖g a + ∑ i ∈ s, g i‖ ^ 2 = ‖g a‖ ^ 2 + ‖∑ i ∈ s, g i‖ ^ 2 := by
        simpa only [sq] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g a) (∑ i ∈ s, g i) hinner
      rw [hsq, ih fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- **Pythagorean decomposition of `L²` norm across ANOVA terms.** -/
theorem sum_norm_sq_anovaTerm_eq (f : Lp ℂ 2 (Measure.pi μ)) :
    ∑ u : Finset ι, ‖anovaTerm μ b u f‖ ^ 2 = ‖f‖ ^ 2 := by
  calc
    ∑ u : Finset ι, ‖anovaTerm μ b u f‖ ^ 2
        = ‖∑ u : Finset ι, anovaTerm μ b u f‖ ^ 2 :=
          (norm_sq_sum_of_inner_eq_zero Finset.univ (fun u ↦ anovaTerm μ b u f)
            fun u _ v _ huv ↦ inner_anovaTerm_eq_zero_of_ne μ b huv f f).symm
    _ = ‖f‖ ^ 2 := by rw [sum_anovaTerm_eq μ b f]

/-- **Uniqueness of the ANOVA decomposition.** If a family `h u ∈ anovaSubmodule μ b u` sums to
`f`, then each `h u` equals `anovaTerm μ b u f`. -/
theorem eq_anovaTerm_of_sum_eq {f : Lp ℂ 2 (Measure.pi μ)}
    {h : Finset ι → Lp ℂ 2 (Measure.pi μ)}
    (hmem : ∀ u, h u ∈ anovaSubmodule μ b u)
    (hsum : ∑ u : Finset ι, h u = f) (u : Finset ι) :
    h u = anovaTerm μ b u f := by
  classical
  have happly : anovaTerm μ b u (∑ v : Finset ι, h v) = anovaTerm μ b u f :=
    congrArg (anovaTerm μ b u) hsum
  rw [map_sum, Finset.sum_eq_single u] at happly
  · rw [anovaTerm_eq_self_of_mem μ b (hmem u)] at happly
    exact happly
  · intro v _ hvu
    rw [← anovaTerm_eq_self_of_mem μ b (hmem v),
      anovaTerm_comp_anovaTerm_of_ne μ b hvu.symm]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The truncated ANOVA operator keeping only interaction subsets `u ∈ U`. -/
noncomputable def anovaTrunc (U : Finset (Finset ι)) :
    Lp ℂ 2 (Measure.pi μ) →L[ℂ] Lp ℂ 2 (Measure.pi μ) :=
  ∑ u ∈ U, anovaTerm μ b u

/-- Defining equation for `MeasureTheory.anovaTrunc`. -/
theorem anovaTrunc_def (U : Finset (Finset ι)) :
    anovaTrunc μ b U = ∑ u ∈ U, anovaTerm μ b u := by
  unfold anovaTrunc
  rfl

/-- Evaluation of the truncated ANOVA operator as a finite sum of ANOVA terms. -/
@[simp]
theorem anovaTrunc_apply (U : Finset (Finset ι)) (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTrunc μ b U f = ∑ u ∈ U, anovaTerm μ b u f := by
  simp [anovaTrunc_def]

/-- **Basis-coordinate formula for truncated ANOVA approximations.** -/
theorem repr_anovaTrunc [DecidableEq ι] (U : Finset (Finset ι)) (f : Lp ℂ 2 (Measure.pi μ))
    (k : ∀ i, κ i) :
    (TauCeti.piHilbertBasis b).repr (anovaTrunc μ b U f) k =
      if Function.coeffSupp k ∈ U then (TauCeti.piHilbertBasis b).repr f k else 0 := by
  rw [anovaTrunc_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [repr_anovaTerm]
  split_ifs with hk
  · rw [Finset.sum_eq_single (Function.coeffSupp k)]
    · simp
    · intro u _ huk
      simp [huk.symm]
    · intro hnot
      exact absurd hk hnot
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu) hk

/-- Squared `L²` norm of a truncated ANOVA approximation. -/
theorem norm_sq_anovaTrunc (U : Finset (Finset ι)) (f : Lp ℂ 2 (Measure.pi μ)) :
    ‖anovaTrunc μ b U f‖ ^ 2 = ∑ u ∈ U, ‖anovaTerm μ b u f‖ ^ 2 := by
  rw [anovaTrunc_apply]
  exact norm_sq_sum_of_inner_eq_zero U (fun u ↦ anovaTerm μ b u f)
    fun u _ v _ huv ↦ inner_anovaTerm_eq_zero_of_ne μ b huv f f

/-- **Squared `L²` truncation error.** The squared error `‖f - anovaTrunc μ b U f‖²` equals
`‖f‖² - ∑ u ∈ U, ‖anovaTerm μ b u f‖²`. -/
theorem norm_sq_sub_anovaTrunc (U : Finset (Finset ι)) (f : Lp ℂ 2 (Measure.pi μ)) :
    ‖f - anovaTrunc μ b U f‖ ^ 2 = ‖f‖ ^ 2 - ∑ u ∈ U, ‖anovaTerm μ b u f‖ ^ 2 := by
  classical
  have hsub :
      f - anovaTrunc μ b U f = ∑ u ∈ Finset.univ \ U, anovaTerm μ b u f := by
    rw [anovaTrunc_apply]
    nth_rw 1 [← sum_anovaTerm_eq μ b f]
    rw [← Finset.sum_sdiff (Finset.subset_univ U), add_sub_cancel_right]
  have horth : inner ℂ (anovaTrunc μ b U f) (f - anovaTrunc μ b U f) = 0 := by
    rw [hsub, anovaTrunc_apply, sum_inner]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have huv : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
    exact inner_anovaTerm_eq_zero_of_ne μ b huv f f
  have hpyth :
      ‖f‖ ^ 2 = ‖anovaTrunc μ b U f‖ ^ 2 + ‖f - anovaTrunc μ b U f‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel (anovaTrunc μ b U f) f]
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (anovaTrunc μ b U f) (f - anovaTrunc μ b U f) horth
  linarith [norm_sq_anovaTrunc μ b U f]

/-- Squared `L²` truncation error expressed as the sum of omitted ANOVA term energies. -/
theorem norm_sq_sub_anovaTrunc_eq_sum_compl [DecidableEq ι] (U : Finset (Finset ι))
    (f : Lp ℂ 2 (Measure.pi μ)) :
    ‖f - anovaTrunc μ b U f‖ ^ 2 = ∑ u ∈ Uᶜ, ‖anovaTerm μ b u f‖ ^ 2 := by
  rw [norm_sq_sub_anovaTrunc, ← sum_norm_sq_anovaTerm_eq μ b f,
    ← Finset.sum_compl_add_sum U fun u ↦ ‖anovaTerm μ b u f‖ ^ 2, add_sub_cancel_right]

end AnovaDecomposition

section CoordinateIndependence

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
  {κ : ι → Type*} [∀ i, Zero (κ i)]
  (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i)))

/-- If every coordinatewise zeroth basis function is a.e. equal to `1`, then the zeroth vector
of `TauCeti.piHilbertBasis b` is a.e. equal to `1` on the product space. -/
theorem piHilbertBasis_zero_ae_one (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1) :
    ∀ᵐ x ∂Measure.pi μ, TauCeti.piHilbertBasis b 0 x = 1 := by
  have hae : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, b i 0 (x i) = 1 :=
    ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval μ i).tendsto_ae (hb0 i)
  filter_upwards [TauCeti.coeFn_piHilbertBasis b 0, hae] with x hx hx1
  rw [hx]
  exact Finset.prod_eq_one fun i _ ↦ hx1 i

variable [∀ i, DecidableEq (κ i)]

/-- **Product basis factorization along coordinate projections.** If `hb0` holds and
`coeffSupp k ⊆ u`, then `TauCeti.piHilbertBasis b k` belongs to the range of `L²` pullback along
the restriction `x ↦ (x i)_{i ∈ u}`. -/
theorem coeFn_piHilbertBasis_mem_range_compMeasurePreserving
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {u : Finset ι} {k : ∀ i, κ i} (hk : Function.coeffSupp k ⊆ u) :
    TauCeti.piHilbertBasis b k ∈
      LinearMap.range
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
          (fun x : ∀ i, α i ↦ fun i : {i // i ∈ u} ↦ x i.val)
          (TauCeti.measurePreserving_pi_comp_embedding μ
            ⟨Subtype.val, Subtype.val_injective⟩)).toLinearMap := by
  classical
  let proj : (∀ i, α i) → ∀ i : {i // i ∈ u}, α i.val := fun x i ↦ x i.val
  have hmp :
      MeasurePreserving proj (Measure.pi μ) (Measure.pi fun i : {i // i ∈ u} ↦ μ i.val) :=
    TauCeti.measurePreserving_pi_comp_embedding μ ⟨Subtype.val, Subtype.val_injective⟩
  let fsub : ∀ i : {i // i ∈ u}, Lp ℂ 2 (μ i.val) := fun i ↦ b i.val (k i.val)
  let v : Lp ℂ 2 (Measure.pi fun i : {i // i ∈ u} ↦ μ i.val) := TauCeti.L2piMul fsub
  refine ⟨v, ?_⟩
  change Lp.compMeasurePreservingₗᵢ ℂ proj hmp v = TauCeti.piHilbertBasis b k
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  refine Lp.ext ?_
  have hae0 : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, i ∉ u → b i (k i) (x i) = 1 := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ u
    · exact ae_of_all _ fun _ hni ↦ absurd hi hni
    · have hki : k i = 0 := by
        by_contra hk0
        exact hi (hk ((Function.mem_coeffSupp_iff k i).mpr hk0))
      have hbi : ∀ᵐ x ∂Measure.pi μ, b i 0 (x i) = 1 :=
        (Measure.quasiMeasurePreserving_eval μ i).tendsto_ae (hb0 i)
      filter_upwards [hbi] with x hx _
      simpa [hki] using hx
  filter_upwards [Lp.coeFn_compMeasurePreserving v hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (TauCeti.coeFn_L2piMul fsub),
    TauCeti.coeFn_piHilbertBasis b k, hae0] with x hx1 hx2 hx3 hx0
  rw [hx1, hx2, hx3]
  dsimp only [Function.comp_apply, proj, fsub]
  have hprod : ∏ i : {i // i ∈ u}, b i.val (k i.val) (x i.val) = ∏ i ∈ u, b i (k i) (x i) :=
    Finset.prod_coe_sort u fun i ↦ b i (k i) (x i)
  rw [hprod]
  exact Finset.prod_subset (Finset.subset_univ u) fun i _ hni ↦ hx0 i hni

private theorem mem_range_compMeasurePreserving_of_mem_anovaSubmodule
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {u : Finset ι} {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ anovaSubmodule μ b u) :
    f ∈
      LinearMap.range
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
          (fun x : ∀ i, α i ↦ fun i : {i // i ∈ u} ↦ x i.val)
          (TauCeti.measurePreserving_pi_comp_embedding μ
            ⟨Subtype.val, Subtype.val_injective⟩)).toLinearMap := by
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun x : ∀ i, α i ↦ fun i : {i // i ∈ u} ↦ x i.val)
    (TauCeti.measurePreserving_pi_comp_embedding μ ⟨Subtype.val, Subtype.val_injective⟩)
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set (Lp ℂ 2 (Measure.pi μ))) := by
    have hset : (LinearMap.range T.toLinearMap : Set (Lp ℂ 2 (Measure.pi μ))) = Set.range ⇑T := by
      ext y
      simp
    rw [hset]
    exact T.isometry.isClosedEmbedding.isClosed_range
  have hle : anovaSubmodule μ b u ≤ LinearMap.range T.toLinearMap := by
    rw [anovaSubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact coeFn_piHilbertBasis_mem_range_compMeasurePreserving μ b hb0 (hk ▸ Finset.Subset.rfl)
  exact hle hf

/-- Every vector in `anovaSubmodule μ b u` admits a measurable representative depending only on
the coordinates in `u`. -/
theorem exists_dependsOn_coeFn_of_mem_anovaSubmodule
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {u : Finset ι} {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ anovaSubmodule μ b u) :
    ∃ g : (∀ i, α i) → ℂ,
      Measurable g ∧ g =ᵐ[Measure.pi μ] ⇑f ∧ DependsOn g (u : Set ι) := by
  let proj : (∀ i, α i) → ∀ i : {i // i ∈ u}, α i.val := fun x i ↦ x i.val
  have hmp :
      MeasurePreserving proj (Measure.pi μ) (Measure.pi fun i : {i // i ∈ u} ↦ μ i.val) :=
    TauCeti.measurePreserving_pi_comp_embedding μ ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨v, hv⟩ := mem_range_compMeasurePreserving_of_mem_anovaSubmodule μ b hb0 hf
  let v₀ : (∀ i : {i // i ∈ u}, α i.val) → ℂ := (Lp.aestronglyMeasurable v).mk v
  refine ⟨v₀ ∘ proj, (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.comp
    hmp.measurable, ?_, ?_⟩
  · have hv' : Lp.compMeasurePreserving proj hmp v = f := by
      rw [← Lp.compMeasurePreservingₗᵢ_apply ℂ hmp v]
      exact hv
    have hae : (⇑v ∘ proj) =ᵐ[Measure.pi μ] ⇑f := by
      filter_upwards [Lp.coeFn_compMeasurePreserving v hmp] with x hx
      rw [← hv', hx]
    exact (hmp.quasiMeasurePreserving.ae_eq_comp
      (Lp.aestronglyMeasurable v).ae_eq_mk.symm).trans hae
  · intro x y hxy
    have hproj : proj x = proj y := funext fun i ↦ hxy i.val i.property
    simp [Function.comp_apply, hproj]

/-- **Coordinate independence of ANOVA terms.** Under `hb0`, `anovaTerm μ b u f` admits a
measurable representative depending only on the variables in `u`. -/
theorem exists_dependsOn_coeFn_anovaTerm
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    ∃ g : (∀ i, α i) → ℂ,
      Measurable g ∧ g =ᵐ[Measure.pi μ] ⇑(anovaTerm μ b u f) ∧ DependsOn g (u : Set ι) :=
  exists_dependsOn_coeFn_of_mem_anovaSubmodule μ b hb0 (anovaTerm_mem_anovaSubmodule μ b u f)

/-- **Coordinate independence of truncated ANOVA approximations.** Under `hb0`,
`anovaTrunc μ b U f` admits a measurable representative depending only on `⋃ u ∈ U, (u : Set ι)`. -/
theorem exists_dependsOn_coeFn_anovaTrunc
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (U : Finset (Finset ι)) (f : Lp ℂ 2 (Measure.pi μ)) :
    ∃ g : (∀ i, α i) → ℂ,
      Measurable g ∧ g =ᵐ[Measure.pi μ] ⇑(anovaTrunc μ b U f) ∧
        DependsOn g (⋃ u ∈ U, (u : Set ι)) := by
  choose g hmeas hae hdep using fun u : Finset ι ↦
    exists_dependsOn_coeFn_anovaTerm μ b hb0 u f
  refine ⟨fun x ↦ ∑ u ∈ U, g u x, Finset.measurable_sum U fun u _ ↦ hmeas u, ?_, ?_⟩
  · have hsum : ⇑(anovaTrunc μ b U f) =ᵐ[Measure.pi μ]
        fun x ↦ ∑ u ∈ U, (anovaTerm μ b u f) x := by
      rw [anovaTrunc_apply]
      clear hmeas hae hdep g
      classical
      induction U using Finset.induction with
      | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi μ)] with x hx
          rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
      | @insert u U hu ih =>
          rw [Finset.sum_insert hu]
          filter_upwards [Lp.coeFn_add (anovaTerm μ b u f) (∑ v ∈ U, anovaTerm μ b v f),
            ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2, Finset.sum_insert hu]
    filter_upwards [hsum, ae_all_iff.mpr fun u ↦ hae u] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun u _ ↦ hx2 u
  · intro x y hxy
    refine Finset.sum_congr rfl fun u hu ↦ hdep u ?_
    intro i hi
    exact hxy i (Set.mem_biUnion hu hi)

end CoordinateIndependence

section ProbMeanVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expectation of an `L²` function with respect to a probability measure. -/
@[nolint unusedArguments]
noncomputable def probMean (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) : ℂ :=
  ∫ x, f x ∂ν

/-- Defining equation for `MeasureTheory.probMean`. -/
theorem probMean_def (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    probMean ν f = ∫ x, f x ∂ν := by
  unfold probMean
  rfl

/-- On a probability space, `probMean ν f` equals the `L²` inner product with the constant
function `1`. -/
theorem inner_const_one_eq_probMean (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    inner ℂ (Lp.const 2 ν (1 : ℂ)) f = probMean ν f := by
  rw [← indicatorConstLp_univ, L2.inner_indicatorConstLp_one .univ (measure_ne_top ν _) f,
    Measure.restrict_univ, probMean_def]

@[simp]
theorem probMean_add (ν : Measure Ω) [IsProbabilityMeasure ν] (f g : Lp ℂ 2 ν) :
    probMean ν (f + g) = probMean ν f + probMean ν g := by
  simp_rw [← inner_const_one_eq_probMean, inner_add_right]

@[simp]
theorem probMean_smul (ν : Measure Ω) [IsProbabilityMeasure ν] (c : ℂ) (f : Lp ℂ 2 ν) :
    probMean ν (c • f) = c * probMean ν f := by
  simp_rw [← inner_const_one_eq_probMean, inner_smul_right]

@[simp]
theorem probMean_sub (ν : Measure Ω) [IsProbabilityMeasure ν] (f g : Lp ℂ 2 ν) :
    probMean ν (f - g) = probMean ν f - probMean ν g := by
  simp_rw [← inner_const_one_eq_probMean, inner_sub_right]

@[simp]
theorem probMean_neg (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    probMean ν (-f) = -probMean ν f := by
  simp_rw [← inner_const_one_eq_probMean, inner_neg_right]

@[simp]
theorem probMean_zero (ν : Measure Ω) [IsProbabilityMeasure ν] : probMean ν 0 = 0 := by
  simp [← inner_const_one_eq_probMean]

/-- The expectation of a constant `L²` function equals that constant. -/
@[simp]
theorem probMean_const (ν : Measure Ω) [IsProbabilityMeasure ν] (c : ℂ) :
    probMean ν (Lp.const 2 ν c) = c := by
  rw [probMean_def]
  calc
    ∫ x, (Lp.const 2 ν c) x ∂ν = ∫ _ : Ω, c ∂ν :=
      integral_congr_ae (Lp.coeFn_const 2 ν c)
    _ = c := by simp

/-- Variance of an `L²` function with respect to a probability measure. -/
noncomputable def probVariance (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) : ℝ :=
  ∫ x, ‖f x - probMean ν f‖ ^ 2 ∂ν

/-- Defining equation for `MeasureTheory.probVariance`. -/
theorem probVariance_def (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    probVariance ν f = ∫ x, ‖f x - probMean ν f‖ ^ 2 ∂ν := by
  unfold probVariance
  rfl

private theorem norm_sq_Lp_eq_integral (ν : Measure Ω) (g : Lp ℂ 2 ν) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have hre : ‖g‖ ^ 2 = (inner ℂ g g).re := norm_sq_eq_re_inner (𝕜 := ℂ) g
  rw [hre, L2.inner_def]
  have hid : (fun x ↦ inner ℂ (g x) (g x)) = fun x ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g x)).trans (by norm_cast)
  rw [hid, integral_complex_ofReal, Complex.ofReal_re]

/-- `probVariance ν f` equals the squared `L²` distance from `f` to its mean. -/
theorem probVariance_eq_norm_sq_sub_const (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Lp ℂ 2 ν) :
    probVariance ν f = ‖f - Lp.const 2 ν (probMean ν f)‖ ^ 2 := by
  rw [probVariance_def, norm_sq_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 ν (probMean ν f)),
    Lp.coeFn_const 2 ν (probMean ν f)] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, Function.const_apply]

/-- Variance is always nonnegative. -/
theorem probVariance_nonneg (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    0 ≤ probVariance ν f := by
  rw [probVariance_eq_norm_sq_sub_const]
  exact sq_nonneg _

/-- **Bias-variance identity.** `probVariance ν f = ‖f‖² - ‖probMean ν f‖²`. -/
theorem probVariance_eq_norm_sq_sub_norm_probMean_sq (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Lp ℂ 2 ν) :
    probVariance ν f = ‖f‖ ^ 2 - ‖probMean ν f‖ ^ 2 := by
  have horth :
      inner ℂ (Lp.const 2 ν (probMean ν f)) (f - Lp.const 2 ν (probMean ν f)) = 0 := by
    have hc : Lp.const 2 ν (probMean ν f) = probMean ν f • Lp.const 2 ν (1 : ℂ) := by
      change (Lp.constₗ 2 ν ℂ) (probMean ν f) = probMean ν f • (Lp.constₗ 2 ν ℂ) 1
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hc, inner_smul_left, inner_sub_right, inner_const_one_eq_probMean,
      inner_const_one_eq_probMean, probMean_smul, probMean_const, mul_one, sub_self, mul_zero]
  have hpyth :
      ‖f‖ ^ 2 = ‖Lp.const 2 ν (probMean ν f)‖ ^ 2 + ‖f - Lp.const 2 ν (probMean ν f)‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel (Lp.const 2 ν (probMean ν f)) f]
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (Lp.const 2 ν (probMean ν f)) (f - Lp.const 2 ν (probMean ν f)) horth
  have hnorm_const : ‖Lp.const 2 ν (probMean ν f)‖ = ‖probMean ν f‖ := by
    rw [Lp.norm_const' 2 ν (probMean ν f) two_ne_zero ENNReal.ofNat_ne_top]
    simp
  rw [probVariance_eq_norm_sq_sub_const, hpyth, hnorm_const]
  ring

@[simp]
theorem probVariance_const (ν : Measure Ω) [IsProbabilityMeasure ν] (c : ℂ) :
    probVariance ν (Lp.const 2 ν c) = 0 := by
  rw [probVariance_eq_norm_sq_sub_const, probMean_const, sub_self, norm_zero, sq, mul_zero]

@[simp]
theorem probVariance_zero (ν : Measure Ω) [IsProbabilityMeasure ν] : probVariance ν 0 = 0 := by
  rw [probVariance_eq_norm_sq_sub_const, probMean_zero, map_zero, sub_self, norm_zero, sq, mul_zero]

end ProbMeanVariance

section ProductAnovaVariance

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
  {κ : ι → Type*} [∀ i, Zero (κ i)]
  (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i)))

/-- Under `hb0`, the zeroth vector of `TauCeti.piHilbertBasis b` equals the `L²` constant `1`. -/
theorem piHilbertBasis_zero_eq_const_one (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1) :
    TauCeti.piHilbertBasis b 0 = Lp.const 2 (Measure.pi μ) (1 : ℂ) := by
  refine Lp.ext ?_
  filter_upwards [piHilbertBasis_zero_ae_one μ b hb0,
    Lp.coeFn_const 2 (Measure.pi μ) (1 : ℂ)] with x hx1 hx2
  rw [hx1, hx2, Function.const_apply]

/-- **Expectation as the zeroth basis coordinate.** Under `hb0`, the zeroth coordinate of `f` in
`TauCeti.piHilbertBasis b` equals `probMean (Measure.pi μ) f`. -/
theorem repr_piHilbertBasis_zero_eq_probMean (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    (TauCeti.piHilbertBasis b).repr f 0 = probMean (Measure.pi μ) f := by
  rw [HilbertBasis.repr_apply_apply, piHilbertBasis_zero_eq_const_one μ b hb0,
    inner_const_one_eq_probMean]

/-- **Parseval formula for variance.** Under `hb0`, `probVariance (Measure.pi μ) f` equals the
sum of squared basis coordinates over all nonzero multi-indices `k ≠ 0`. -/
theorem probVariance_eq_tsum_ne_zero (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    probVariance (Measure.pi μ) f =
      ∑' k : {k : ∀ i, κ i // k ≠ 0}, ‖(TauCeti.piHilbertBasis b).repr f k.val‖ ^ 2 := by
  have hsum :
      HasSum (fun k : ∀ i, κ i ↦ ‖(TauCeti.piHilbertBasis b).repr f k‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [HilbertBasis.repr_apply_apply] using
      (TauCeti.piHilbertBasis b).hasSum_norm_inner_sq f
  have hsplit := hsum.summable.sum_add_tsum_compl (s := ({0} : Finset (∀ i, κ i)))
  rw [Finset.sum_singleton, hsum.tsum_eq] at hsplit
  have hvar :
      probVariance (Measure.pi μ) f =
        ‖f‖ ^ 2 - ‖(TauCeti.piHilbertBasis b).repr f 0‖ ^ 2 := by
    rw [probVariance_eq_norm_sq_sub_norm_probMean_sq, repr_piHilbertBasis_zero_eq_probMean μ b hb0]
  have heq :
      (∑' x : ↑(({0} : Finset (∀ i, κ i)) : Set (∀ i, κ i))ᶜ,
          ‖(TauCeti.piHilbertBasis b).repr f x.val‖ ^ 2) =
        ∑' k : {k : ∀ i, κ i // k ≠ 0}, ‖(TauCeti.piHilbertBasis b).repr f k.val‖ ^ 2 := by
    let e : {k : ∀ i, κ i // k ≠ 0} ≃ ↑(({0} : Finset (∀ i, κ i)) : Set (∀ i, κ i))ᶜ :=
      { toFun := fun k ↦ ⟨k.val, by simp [k.property]⟩
        invFun := fun k ↦ ⟨k.val, by simpa using k.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.tsum_eq fun k ↦ ‖(TauCeti.piHilbertBasis b).repr f k.val‖ ^ 2).symm
  linarith

variable [∀ i, DecidableEq (κ i)]

/-- **Zero-mean property of non-constant ANOVA terms.** Every ANOVA term `anovaTerm μ b u f` with
`u ≠ ∅` has zero expectation. -/
theorem probMean_anovaTerm_of_ne_empty (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {u : Finset ι} (hu : u ≠ ∅) (f : Lp ℂ 2 (Measure.pi μ)) :
    probMean (Measure.pi μ) (anovaTerm μ b u f) = 0 := by
  rw [← repr_piHilbertBasis_zero_eq_probMean μ b hb0]
  exact repr_anovaTerm_of_coeffSupp_ne μ b f (by simpa [Function.coeffSupp_zero] using hu.symm)

/-- **Empty-subset ANOVA term.** Under `hb0`, `anovaTerm μ b ∅ f` equals the constant mean
multiple of the zeroth basis vector. -/
theorem anovaTerm_empty_eq (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTerm μ b ∅ f = probMean (Measure.pi μ) f • TauCeti.piHilbertBasis b 0 := by
  classical
  refine (TauCeti.piHilbertBasis b).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [map_smul, repr_anovaTerm]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.coeffSupp_eq_empty_iff]
  split_ifs with hk
  · subst hk
    rw [repr_piHilbertBasis_zero_eq_probMean μ b hb0,
      HilbertBasis.repr_self, lp.single_apply_self, mul_one]
  · rw [HilbertBasis.repr_self, lp.single_apply_ne 2 0 1 hk, mul_zero]

/-- Under `hb0`, `anovaTerm μ b ∅ f` is the constant `L²` function `probMean (Measure.pi μ) f`. -/
theorem anovaTerm_empty_eq_const (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    anovaTerm μ b ∅ f = Lp.const 2 (Measure.pi μ) (probMean (Measure.pi μ) f) := by
  rw [anovaTerm_empty_eq μ b hb0 f, piHilbertBasis_zero_eq_const_one μ b hb0]
  change probMean (Measure.pi μ) f • (Lp.constₗ 2 (Measure.pi μ) ℂ) 1 =
    (Lp.constₗ 2 (Measure.pi μ) ℂ) (probMean (Measure.pi μ) f)
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The empty-subset ANOVA term has variance zero. -/
@[simp]
theorem probVariance_anovaTerm_empty (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    probVariance (Measure.pi μ) (anovaTerm μ b ∅ f) = 0 := by
  rw [anovaTerm_empty_eq_const μ b hb0 f, probVariance_const]

/-- **Variance of a non-constant ANOVA term.** For `u ≠ ∅`, the variance of `anovaTerm μ b u f`
equals its squared `L²` norm. -/
theorem probVariance_anovaTerm_of_ne_empty (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {u : Finset ι} (hu : u ≠ ∅) (f : Lp ℂ 2 (Measure.pi μ)) :
    probVariance (Measure.pi μ) (anovaTerm μ b u f) = ‖anovaTerm μ b u f‖ ^ 2 := by
  rw [probVariance_eq_norm_sq_sub_norm_probMean_sq,
    probMean_anovaTerm_of_ne_empty μ b hb0 hu f, norm_zero]
  ring

/-- **ANOVA variance decomposition (all subsets).** Under `hb0`, the variances of all ANOVA
terms sum to `probVariance (Measure.pi μ) f`. -/
theorem sum_probVariance_anovaTerm_eq (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    ∑ u : Finset ι, probVariance (Measure.pi μ) (anovaTerm μ b u f) =
      probVariance (Measure.pi μ) f := by
  classical
  have hsum :
      ∑ u : Finset ι, probVariance (Measure.pi μ) (anovaTerm μ b u f) =
        ∑ u ∈ Finset.univ.erase ∅, ‖anovaTerm μ b u f‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
      probVariance_anovaTerm_empty μ b hb0 f, zero_add]
    refine Finset.sum_congr rfl fun u hu ↦
      probVariance_anovaTerm_of_ne_empty μ b hb0 (Finset.ne_of_mem_erase hu) f
  have hnorm0 : ‖anovaTerm μ b ∅ f‖ ^ 2 = ‖probMean (Measure.pi μ) f‖ ^ 2 := by
    rw [anovaTerm_empty_eq_const μ b hb0 f,
      Lp.norm_const' 2 (Measure.pi μ) _ two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : Finset ι ↦ ‖anovaTerm μ b u f‖ ^ 2) (Finset.mem_univ ∅)
  rw [sum_norm_sq_anovaTerm_eq μ b f, hnorm0] at hsplit
  rw [hsum, probVariance_eq_norm_sq_sub_norm_probMean_sq]
  linarith

/-- **ANOVA variance decomposition (nonempty subsets).** Under `hb0`, the variances of the
ANOVA terms for `u ≠ ∅` sum to `probVariance (Measure.pi μ) f`. -/
theorem sum_erase_empty_probVariance_anovaTerm_eq [DecidableEq ι]
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1) (f : Lp ℂ 2 (Measure.pi μ)) :
    ∑ u ∈ Finset.univ.erase ∅, probVariance (Measure.pi μ) (anovaTerm μ b u f) =
      probVariance (Measure.pi μ) f := by
  rw [← sum_probVariance_anovaTerm_eq μ b hb0 f,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
    probVariance_anovaTerm_empty μ b hb0 f, zero_add]

/-- Analytic global sensitivity index `ρ(u, f) = σ²(f_u) / σ²(f)` of subset `u`, guarded to `0`
when `probVariance (Measure.pi μ) f = 0`. -/
noncomputable def globalSensitivityIndex (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) : ℝ :=
  if probVariance (Measure.pi μ) f = 0 then 0
  else probVariance (Measure.pi μ) (anovaTerm μ b u f) / probVariance (Measure.pi μ) f

/-- Defining equation for `MeasureTheory.globalSensitivityIndex`. -/
theorem globalSensitivityIndex_def (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    globalSensitivityIndex μ b u f =
      if probVariance (Measure.pi μ) f = 0 then 0
      else probVariance (Measure.pi μ) (anovaTerm μ b u f) / probVariance (Measure.pi μ) f := by
  unfold globalSensitivityIndex
  rfl

/-- Every global sensitivity index is nonnegative. -/
theorem globalSensitivityIndex_nonneg (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    0 ≤ globalSensitivityIndex μ b u f := by
  rw [globalSensitivityIndex_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (probVariance_nonneg (Measure.pi μ) (anovaTerm μ b u f))
      (probVariance_nonneg (Measure.pi μ) f)

/-- Under `hb0`, every global sensitivity index is at most `1`. -/
theorem globalSensitivityIndex_le_one (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    globalSensitivityIndex μ b u f ≤ 1 := by
  rw [globalSensitivityIndex_def]
  split_ifs with h0
  · norm_num
  · have hpos : 0 < probVariance (Measure.pi μ) f :=
      lt_of_le_of_ne (probVariance_nonneg (Measure.pi μ) f) (Ne.symm h0)
    refine (div_le_one hpos).mpr ?_
    rw [← sum_probVariance_anovaTerm_eq μ b hb0 f]
    exact Finset.single_le_sum
      (fun v _ ↦ probVariance_nonneg (Measure.pi μ) (anovaTerm μ b v f)) (Finset.mem_univ u)

/-- The global sensitivity index of the empty coordinate subset is `0`. -/
@[simp]
theorem globalSensitivityIndex_empty (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    (f : Lp ℂ 2 (Measure.pi μ)) :
    globalSensitivityIndex μ b ∅ f = 0 := by
  rw [globalSensitivityIndex_def, probVariance_anovaTerm_empty μ b hb0 f, zero_div, ite_self]

/-- Under `hb0` and positive total variance, the global sensitivity indices over all subsets sum
to `1`. -/
theorem sum_globalSensitivityIndex_univ_eq_one (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1)
    {f : Lp ℂ 2 (Measure.pi μ)} (hf : 0 < probVariance (Measure.pi μ) f) :
    ∑ u : Finset ι, globalSensitivityIndex μ b u f = 1 := by
  have hne : probVariance (Measure.pi μ) f ≠ 0 := ne_of_gt hf
  simp_rw [globalSensitivityIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ← Finset.sum_div, sum_probVariance_anovaTerm_eq μ b hb0 f]
  exact div_self hne

/-- **Normalization of global sensitivity indices.** Under `hb0` and positive total variance, the
global sensitivity indices over nonempty coordinate subsets sum to `1`. -/
theorem sum_globalSensitivityIndex_eq_one [DecidableEq ι]
    (hb0 : ∀ i, ∀ᵐ x ∂μ i, b i 0 x = 1) {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : 0 < probVariance (Measure.pi μ) f) :
    ∑ u ∈ Finset.univ.erase ∅, globalSensitivityIndex μ b u f = 1 := by
  rw [← sum_globalSensitivityIndex_univ_eq_one μ b hb0 hf,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
    globalSensitivityIndex_empty μ b hb0 f, zero_add]

end ProductAnovaVariance

section WienerAnovaBridge

section WienerAnovaNorms

variable {ι : Type*} [Fintype ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
  {κ : ι → Type*} [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i)))

/-- Every ANOVA term of a function in the product Hilbert-basis Wiener space belongs to the Wiener
space. -/
theorem mem_wienerSubmodule_anovaTerm {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) (u : Finset ι) :
    anovaTerm μ b u f ∈ wienerSubmodule (TauCeti.piHilbertBasis b) := by
  classical
  rw [mem_wienerSubmodule_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [repr_anovaTerm]
  split_ifs
  · exact le_rfl
  · simp

/-- Wiener norm of a single ANOVA term as a subtype sum over `coeffSupp k = u`. -/
theorem wienerNorm_anovaTerm_eq_tsum (u : Finset ι) (f : Lp ℂ 2 (Measure.pi μ)) :
    wienerNorm (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) =
      ∑' k : {k : ∀ i, κ i // Function.coeffSupp k = u},
        ‖(TauCeti.piHilbertBasis b).repr f k.val‖ := by
  classical
  rw [wienerNorm_def]
  have hind :
      (fun k : ∀ i, κ i ↦ ‖(TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k‖) =
        {k : ∀ i, κ i | Function.coeffSupp k = u}.indicator
          (fun k ↦ ‖(TauCeti.piHilbertBasis b).repr f k‖) := by
    ext k
    by_cases hku : Function.coeffSupp k = u <;> simp [repr_anovaTerm, hku]
  rw [hind]
  exact (tsum_subtype {k : ∀ i, κ i | Function.coeffSupp k = u}
    fun k ↦ ‖(TauCeti.piHilbertBasis b).repr f k‖).symm

/-- Monotonicity of the Wiener norm under orthogonal projection onto an ANOVA subspace. -/
theorem wienerNorm_anovaTerm_le {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) (u : Finset ι) :
    wienerNorm (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) ≤
      wienerNorm (TauCeti.piHilbertBasis b) f := by
  classical
  rw [wienerNorm_def, wienerNorm_def]
  refine ((mem_wienerSubmodule_iff _ _).mp
    (mem_wienerSubmodule_anovaTerm μ b hf u)).tsum_le_tsum (fun k ↦ ?_)
    ((mem_wienerSubmodule_iff _ _).mp hf)
  rw [repr_anovaTerm]
  split_ifs
  · exact le_rfl
  · simp

/-- **Additivity of the Wiener norm across ANOVA terms.** For `f` in the product Wiener space,
the Wiener norms of its ANOVA terms sum to `wienerNorm (TauCeti.piHilbertBasis b) f`. -/
theorem sum_wienerNorm_anovaTerm_eq {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) :
    ∑ u : Finset ι, wienerNorm (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) =
      wienerNorm (TauCeti.piHilbertBasis b) f := by
  classical
  have hsum : ∀ u : Finset ι,
      Summable fun k : ∀ i, κ i ↦
        ‖(TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k‖ :=
    fun u ↦ (mem_wienerSubmodule_iff _ _).mp (mem_wienerSubmodule_anovaTerm μ b hf u)
  simp_rw [wienerNorm_def]
  rw [← Summable.tsum_finsetSum fun u _ ↦ hsum u]
  refine tsum_congr fun k ↦ ?_
  simp_rw [repr_anovaTerm]
  rw [Finset.sum_eq_single (Function.coeffSupp k)]
  · simp
  · intro u _ hu
    simp [hu.symm]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

/-- Every truncated ANOVA approximation of a function in the product Wiener space stays in the
product Wiener space. -/
theorem mem_wienerSubmodule_anovaTrunc {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) (U : Finset (Finset ι)) :
    anovaTrunc μ b U f ∈ wienerSubmodule (TauCeti.piHilbertBasis b) := by
  rw [anovaTrunc_apply]
  exact Submodule.sum_mem _ fun u _ ↦ mem_wienerSubmodule_anovaTerm μ b hf u

/-- Exact Wiener norm of a truncated ANOVA approximation as the sum of retained ANOVA term
Wiener norms. -/
theorem wienerNorm_anovaTrunc_eq {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) (U : Finset (Finset ι)) :
    wienerNorm (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) =
      ∑ u ∈ U, wienerNorm (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) := by
  classical
  have hsum : ∀ u ∈ U,
      Summable fun k : ∀ i, κ i ↦
        ‖(TauCeti.piHilbertBasis b).repr (anovaTerm μ b u f) k‖ :=
    fun u _ ↦ (mem_wienerSubmodule_iff _ _).mp (mem_wienerSubmodule_anovaTerm μ b hf u)
  simp_rw [wienerNorm_def]
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun k ↦ ?_
  rw [repr_anovaTrunc]
  simp_rw [repr_anovaTerm]
  split_ifs with hk
  · rw [Finset.sum_eq_single (Function.coeffSupp k)]
    · simp
    · intro u _ huk
      simp [huk.symm]
    · intro hnot
      exact absurd hk hnot
  · refine (norm_zero (E := ℂ)).trans (Finset.sum_eq_zero fun u hu ↦ ?_).symm
    have hne : Function.coeffSupp k ≠ u := fun h ↦ hk (h ▸ hu)
    simp [hne]

/-- Truncating the ANOVA decomposition does not increase the Wiener norm. -/
theorem wienerNorm_anovaTrunc_le {f : Lp ℂ 2 (Measure.pi μ)}
    (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b)) (U : Finset (Finset ι)) :
    wienerNorm (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) ≤
      wienerNorm (TauCeti.piHilbertBasis b) f := by
  classical
  rw [wienerNorm_anovaTrunc_eq μ b hf U, ← sum_wienerNorm_anovaTerm_eq μ b hf]
  exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ wienerNorm_nonneg _ _

end WienerAnovaNorms

section WienerContinuousAnova

section ContinuousModeProduct

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  {κ : ι → Type*}

/-- Product continuous function `x ↦ ∏ i, φ i (k i) (x i)` associated to coordinatewise
continuous mode functions `φ`. -/
noncomputable def piContinuousMap (φ : ∀ i, κ i → C(α i, ℂ)) (k : ∀ i, κ i) :
    C(∀ i, α i, ℂ) :=
  ∏ i, (φ i (k i)).comp ⟨fun x ↦ x i, continuous_apply i⟩

/-- Defining equation for `MeasureTheory.piContinuousMap`. -/
theorem piContinuousMap_def (φ : ∀ i, κ i → C(α i, ℂ)) (k : ∀ i, κ i) :
    ⇑(piContinuousMap φ k) = fun x ↦ ∏ i, φ i (k i) (x i) := by
  ext x
  unfold piContinuousMap
  simp

@[simp, grind =]
theorem piContinuousMap_apply (φ : ∀ i, κ i → C(α i, ℂ)) (k : ∀ i, κ i) (x : ∀ i, α i) :
    piContinuousMap φ k x = ∏ i, φ i (k i) (x i) := by
  rw [piContinuousMap_def]

/-- If `φ i 0 = 1` for every coordinate and `coeffSupp k ⊆ u`, then `piContinuousMap φ k`
depends only on the coordinates in `u`. -/
theorem dependsOn_piContinuousMap [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
    {φ : ∀ i, κ i → C(α i, ℂ)} (hb0φ : ∀ i, φ i 0 = 1)
    {u : Finset ι} {k : ∀ i, κ i} (hk : Function.coeffSupp k ⊆ u) :
    DependsOn (piContinuousMap φ k : (∀ i, α i) → ℂ) (u : Set ι) := by
  classical
  intro x y hxy
  simp only [piContinuousMap_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ u
  · rw [hxy i hi]
  · have hki : k i = 0 := by
      by_contra hk0
      exact hi (hk ((Function.mem_coeffSupp_iff k i).mpr hk0))
    simp [hki, hb0φ i]

end ContinuousModeProduct

section WienerContinuousDependsOn

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  [∀ i, CompactSpace (α i)] [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
  [∀ i, SigmaFinite (μ i)] {κ : ι → Type*} [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i))) (φ : ∀ i, κ i → C(α i, ℂ))

/-- **Coordinate independence of continuous ANOVA representatives.** For `f` in the product
Wiener space, the continuous representative of `anovaTerm μ b u f` depends pointwise only on the
coordinates in `u`. -/
theorem dependsOn_wienerContinuousRep_anovaTerm
    (hb0φ : ∀ i, φ i 0 = 1) {M : ℝ} (hM : ∀ k, ‖piContinuousMap φ k‖ ≤ M)
    {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b))
    (u : Finset ι) :
    DependsOn
      (wienerContinuousRep (TauCeti.piHilbertBasis b) (piContinuousMap φ)
        (anovaTerm μ b u f) : (∀ i, α i) → ℂ)
      (u : Set ι) := by
  classical
  intro x y hxy
  have hsum :
      Summable (fun k ↦ basisCoeff (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) k •
        piContinuousMap φ k) :=
    summable_basisCoeff_smul_continuousMap (TauCeti.piHilbertBasis b) (piContinuousMap φ) hM
      (mem_wienerSubmodule_anovaTerm μ b hf u)
  rw [wienerContinuousRep_def]
  have hevalX :
      (∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) k •
        piContinuousMap φ k) x =
        ∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) k *
          piContinuousMap φ k x := by
    simpa only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using (ContinuousMap.evalCLM ℂ (M := ℂ) x).map_tsum hsum
  have hevalY :
      (∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) k •
        piContinuousMap φ k) y =
        ∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTerm μ b u f) k *
          piContinuousMap φ k y := by
    simpa only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using (ContinuousMap.evalCLM ℂ (M := ℂ) y).map_tsum hsum
  rw [hevalX, hevalY]
  refine tsum_congr fun k ↦ ?_
  by_cases hku : Function.coeffSupp k = u
  · rw [dependsOn_piContinuousMap hb0φ hku.le hxy]
  · simp [basisCoeff_apply, repr_anovaTerm_of_coeffSupp_ne μ b f hku]

/-- **Coordinate independence of continuous truncated ANOVA representatives.** For `f` in the
product Wiener space, the continuous representative of `anovaTrunc μ b U f` depends pointwise only
on `⋃ u ∈ U, (u : Set ι)`. -/
theorem dependsOn_wienerContinuousRep_anovaTrunc
    (hb0φ : ∀ i, φ i 0 = 1) {M : ℝ} (hM : ∀ k, ‖piContinuousMap φ k‖ ≤ M)
    {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b))
    (U : Finset (Finset ι)) :
    DependsOn
      (wienerContinuousRep (TauCeti.piHilbertBasis b) (piContinuousMap φ)
        (anovaTrunc μ b U f) : (∀ i, α i) → ℂ)
      (⋃ u ∈ U, (u : Set ι)) := by
  classical
  intro x y hxy
  have hsum :
      Summable (fun k ↦ basisCoeff (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) k •
        piContinuousMap φ k) :=
    summable_basisCoeff_smul_continuousMap (TauCeti.piHilbertBasis b) (piContinuousMap φ) hM
      (mem_wienerSubmodule_anovaTrunc μ b hf U)
  rw [wienerContinuousRep_def]
  have hevalX :
      (∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) k •
        piContinuousMap φ k) x =
        ∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) k *
          piContinuousMap φ k x := by
    simpa only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using (ContinuousMap.evalCLM ℂ (M := ℂ) x).map_tsum hsum
  have hevalY :
      (∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) k •
        piContinuousMap φ k) y =
        ∑' k, basisCoeff (TauCeti.piHilbertBasis b) (anovaTrunc μ b U f) k *
          piContinuousMap φ k y := by
    simpa only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using (ContinuousMap.evalCLM ℂ (M := ℂ) y).map_tsum hsum
  rw [hevalX, hevalY]
  refine tsum_congr fun k ↦ ?_
  rw [basisCoeff_apply, repr_anovaTrunc]
  split_ifs with hk
  · rw [dependsOn_piContinuousMap hb0φ (u := Function.coeffSupp k) Finset.Subset.rfl
      fun i hi ↦ hxy i (Set.mem_biUnion hk hi)]
  · simp

end WienerContinuousDependsOn

section WienerContinuousLp

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  [∀ i, CompactSpace (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)]
  [BorelSpace (∀ i, α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
  {κ : ι → Type*}

/-- Identification of `TauCeti.piHilbertBasis b k` with the `L²` class of `piContinuousMap φ k`. -/
theorem piHilbertBasis_eq_toLp_piContinuousMap
    (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i))) (φ : ∀ i, κ i → C(α i, ℂ))
    (hφ : ∀ i k, b i k = ContinuousMap.toLp 2 (μ i) ℂ (φ i k)) (k : ∀ i, κ i) :
    TauCeti.piHilbertBasis b k =
      ContinuousMap.toLp 2 (Measure.pi μ) ℂ (piContinuousMap φ k) := by
  refine Lp.ext ?_
  have hcomp : ∀ i, (fun x : ∀ j, α j ↦ b i (k i) (x i)) =ᵐ[Measure.pi μ]
      fun x : ∀ j, α j ↦ φ i (k i) (x i) := by
    intro i
    have hi : (b i (k i) : α i → ℂ) =ᵐ[μ i] φ i (k i) := by
      rw [hφ i (k i)]
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ i) (φ i (k i))
    exact (Measure.quasiMeasurePreserving_eval μ i).tendsto_ae hi
  filter_upwards [TauCeti.coeFn_piHilbertBasis b k,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (Measure.pi μ) (piContinuousMap φ k),
    ae_all_iff.mpr hcomp] with x hx1 hx2 hx3
  rw [hx1, hx2, piContinuousMap_apply]
  exact Finset.prod_congr rfl fun i _ ↦ hx3 i

/-- For `f` in the product Wiener space, `wienerContinuousRep` of `anovaTerm μ b u f` represents
`anovaTerm μ b u f` almost everywhere. -/
theorem wienerContinuousRep_anovaTerm_ae_eq
    [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i))) (φ : ∀ i, κ i → C(α i, ℂ))
    (hφ : ∀ i k, b i k = ContinuousMap.toLp 2 (μ i) ℂ (φ i k))
    {M : ℝ} (hM : ∀ k, ‖piContinuousMap φ k‖ ≤ M)
    {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b))
    (u : Finset ι) :
    (wienerContinuousRep (TauCeti.piHilbertBasis b) (piContinuousMap φ)
      (anovaTerm μ b u f) : (∀ i, α i) → ℂ) =ᵐ[Measure.pi μ] anovaTerm μ b u f :=
  wienerContinuousRep_ae_eq (TauCeti.piHilbertBasis b) (piContinuousMap φ)
    (piHilbertBasis_eq_toLp_piContinuousMap μ b φ hφ) hM
    (mem_wienerSubmodule_anovaTerm μ b hf u)

/-- For `f` in the product Wiener space, `wienerContinuousRep` of `anovaTrunc μ b U f` represents
`anovaTrunc μ b U f` almost everywhere. -/
theorem wienerContinuousRep_anovaTrunc_ae_eq
    [∀ i, Zero (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ i))) (φ : ∀ i, κ i → C(α i, ℂ))
    (hφ : ∀ i k, b i k = ContinuousMap.toLp 2 (μ i) ℂ (φ i k))
    {M : ℝ} (hM : ∀ k, ‖piContinuousMap φ k‖ ≤ M)
    {f : Lp ℂ 2 (Measure.pi μ)} (hf : f ∈ wienerSubmodule (TauCeti.piHilbertBasis b))
    (U : Finset (Finset ι)) :
    (wienerContinuousRep (TauCeti.piHilbertBasis b) (piContinuousMap φ)
      (anovaTrunc μ b U f) : (∀ i, α i) → ℂ) =ᵐ[Measure.pi μ] anovaTrunc μ b U f :=
  wienerContinuousRep_ae_eq (TauCeti.piHilbertBasis b) (piContinuousMap φ)
    (piHilbertBasis_eq_toLp_piContinuousMap μ b φ hφ) hM
    (mem_wienerSubmodule_anovaTrunc μ b hf U)

end WienerContinuousLp

end WienerContinuousAnova

end WienerAnovaBridge

end MeasureTheory

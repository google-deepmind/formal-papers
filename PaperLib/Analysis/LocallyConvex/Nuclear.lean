/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.Normed.Operator.Nuclear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Factorization
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Nuclear Operators, Schwartz Spaces, and Nuclear Locally Convex Spaces

Banach-space nuclear operator bridges (unit-ball series characterization, compactness, and
domination of `p`-summing norms by the nuclear gauge) together with Grothendieck's classes of
Schwartz (`IsSchwartzSpace`) and nuclear (`IsNuclearSpace`) locally convex spaces defined via
local Banach completions `Seminorm.LocalCompletion` and linking maps `Seminorm.localLinkingOfLe`.

## Main declarations

- `TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum`,
  `TauCeti.mem_nuclearOperators_iff_exists_memℓp_one_hasSum`: unit-ball `ℓ¹` series
  characterization of Banach-space nuclear operators.
- `TauCeti.isCompactOperator_of_mem_nuclearOperators`: every nuclear operator into a Banach space
  is compact.
- `TauCeti.summingENorm_le_nuclearGauge`, `TauCeti.mem_absolutelySummingOperators_of_mem_nuclear`:
  the `p`-summing gauge is dominated by `TauCeti.nuclearGauge` for every `1 ≤ p`.
- `TauCeti.id_mem_nuclearOperators_of_finiteDimensional`,
  `TauCeti.id_mem_nuclearOperators_euclideanSpace_fin_two`,
  `TauCeti.not_id_mem_nuclearOperators_lp_two`: finite-dimensional nuclearity and separation
  witnesses for Banach-space nuclear operators.
- `IsSchwartzSpace`, `IsNuclearSpace`, `isSchwartzSpace_iff_exists_smul`,
  `isNuclearSpace_iff_exists_smul`, `IsNuclearSpace.toIsSchwartzSpace`: Schwartz and nuclear
  locally convex spaces, `p ≤ C • q` linking equivalences, and nuclear-implies-Schwartz.
- `IsSchwartzSpace.of_withSeminorms`, `IsNuclearSpace.of_withSeminorms`,
  `IsSchwartzSpace.of_continuousLinearEquiv`, `ContinuousLinearEquiv.isSchwartzSpace_iff`,
  `IsNuclearSpace.of_continuousLinearEquiv`, `ContinuousLinearEquiv.isNuclearSpace_iff`:
  generating-family criteria and topological isomorphism invariance.
- `IsNuclearSpace.exists_isHilbert_between`: every continuous seminorm on a nuclear space is
  dominated by a continuous Hilbert seminorm (via Pietsch `2`-summing factorization).
- `IsSchwartzSpace.finiteDimensional_of_normed`, `IsNuclearSpace.finiteDimensional_of_normed`:
  every normed Schwartz or nuclear space is finite-dimensional.
- `IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded`: every closed von Neumann bounded subset
  of a complete polynormable Schwartz space (in particular any nuclear Fréchet space) is compact.
- `IsNuclearSpace.of_finiteDimensional`, `IsNuclearSpace.submodule`,
  `isNuclearSpace_euclideanSpace_fin_two`, `isSchwartzSpace_euclideanSpace_fin_two`,
  `not_isSchwartzSpace_lp_two`, `not_isNuclearSpace_lp_two`: finite-dimensional and subspace
  permanence and separation witnesses.
- `PaperLib.exists_seminorm_bound_bilinear`, `PaperLib.exists_seminorm_le_of_uniformEquicontinuous`,
  `PaperLib.IsFrechetSpace.exists_seminorm_le_of_continuousOn_isCompact`: Fréchet bilinear seminorm
  domination (without symmetry) and uniform Banach–Steinhaus seminorm domination on compact sets.
- `PaperLib.IsSchwartzSpace.separableSpace_localCompletion`,
  `PaperLib.IsNuclearSpace.exists_hilbert_nuclear_pair`: local separability of Schwartz spaces
  and separable Hilbert–nuclear seminorm pairs.
- `PaperLib.summable_norm_sq_of_mem_nuclearOperators`, `PaperLib.localCompletionToStrongDual`,
  `PaperLib.localCompletionToStrongDual_apply`, `PaperLib.localCompletionToStrongDual_injective`:
  square-summability of nuclear operators along arbitrary orthonormal families and injective
  continuous linear dual maps from local Hilbert completions.

All new `PaperLib` declarations are proved under standard Lean axioms.

## References

* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires* (1955),
  Mem. Amer. Math. Soc. **16**, 1–140.
* A. Pietsch, *Nuclear Locally Convex Spaces* (1972), Springer-Verlag,
  DOI `10.1007/978-3-642-87665-3`.
* H. H. Schaefer, *Topological Vector Spaces* (1971), Springer-Verlag,
  DOI `10.1007/978-1-4684-9928-5`.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels* (1967), Academic Press.
* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ENNReal NNReal Uniformity

/-! ### Banach-space nuclear operator bridges -/

namespace TauCeti

section NuclearBridges

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Unit-ball series characterization of nuclear operators**: a continuous linear operator
`T : E →L[𝕜] F` into a Banach space `F` is nuclear if and only if there exist a scalar sequence
`a : ℕ → 𝕜` with `∑ ‖a n‖ < ∞` and unit-ball sequences `u : ℕ → StrongDual 𝕜 E` (`‖u n‖ ≤ 1`),
`y : ℕ → F` (`‖y n‖ ≤ 1`) such that `T x = ∑ n, a n • u n x • y n` for every `x : E`. -/
theorem mem_nuclearOperators_iff_exists_unit_hasSum {T : E →L[𝕜] F} :
    T ∈ nuclearOperators 𝕜 E F ↔
      ∃ (a : ℕ → 𝕜) (u : ℕ → StrongDual 𝕜 E) (y : ℕ → F),
        Summable (fun n ↦ ‖a n‖) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
          ∀ x, HasSum (fun n ↦ a n • u n x • y n) (T x) := by
  rw [mem_nuclearOperators_iff_exists_hasSum]
  constructor
  · rintro ⟨f, y, hfy, hT⟩
    let a : ℕ → 𝕜 := fun n ↦ ((‖f n‖ * ‖y n‖ : ℝ) : 𝕜)
    let u : ℕ → StrongDual 𝕜 E := fun n ↦ ((‖f n‖⁻¹ : ℝ) : 𝕜) • f n
    let z : ℕ → F := fun n ↦ ((‖y n‖⁻¹ : ℝ) : 𝕜) • y n
    refine ⟨a, u, z, ?_, ?_, ?_, ?_⟩
    · refine hfy.congr fun n ↦ ?_
      simp [a]
    · intro n
      by_cases hf : ‖f n‖ = 0
      · simp [u, hf]
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ hf]
    · intro n
      by_cases hy : ‖y n‖ = 0
      · simp [z, hy]
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ hy]
    · intro x
      refine (hT x).congr_fun fun n ↦ ?_
      by_cases hf : f n = 0
      · simp [a, u, hf]
      · by_cases hy : y n = 0
        · simp [a, z, hy]
        · have hf' : ‖f n‖ ≠ 0 := norm_ne_zero_iff.2 hf
          have hy' : ‖y n‖ ≠ 0 := norm_ne_zero_iff.2 hy
          simp only [a, u, z, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
          congr 1
          calc
            ((‖f n‖ * ‖y n‖ : ℝ) : 𝕜) *
                (((‖f n‖⁻¹ : ℝ) : 𝕜) * f n x * ((‖y n‖⁻¹ : ℝ) : 𝕜))
              = (((‖f n‖ * ‖f n‖⁻¹) * (‖y n‖ * ‖y n‖⁻¹) : ℝ) : 𝕜) * f n x := by
                push_cast
                ring
            _ = f n x := by
                rw [mul_inv_cancel₀ hf', mul_inv_cancel₀ hy', mul_one, RCLike.ofReal_one, one_mul]
  · rintro ⟨a, u, y, ha, hu, hy, hT⟩
    refine ⟨fun n ↦ a n • u n, y, ?_, ?_⟩
    · refine ha.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [norm_smul, mul_assoc]
      calc
        ‖a n‖ * (‖u n‖ * ‖y n‖) ≤ ‖a n‖ * (1 * 1) := by
          gcongr
          · exact hu n
          · exact hy n
        _ = ‖a n‖ := by ring
    · intro x
      refine (hT x).congr_fun fun n ↦ ?_
      simp [smul_smul]

/-- Variant of `mem_nuclearOperators_iff_exists_unit_hasSum` stated with `Memℓp a 1`. -/
theorem mem_nuclearOperators_iff_exists_memℓp_one_hasSum {T : E →L[𝕜] F} :
    T ∈ nuclearOperators 𝕜 E F ↔
      ∃ (a : ℕ → 𝕜) (u : ℕ → StrongDual 𝕜 E) (y : ℕ → F),
        Memℓp a 1 ∧ (∀ n, ‖u n‖ ≤ 1) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
          ∀ x, HasSum (fun n ↦ a n • u n x • y n) (T x) := by
  rw [mem_nuclearOperators_iff_exists_unit_hasSum]
  refine exists_congr fun a ↦ exists_congr fun u ↦ exists_congr fun y ↦ ?_
  have hmem : Memℓp a 1 ↔ Summable (fun n ↦ ‖a n‖) := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp
  rw [hmem]

omit [CompleteSpace F] in
private theorem hasFiniteRange_smulRight (f : StrongDual 𝕜 E) (y : F) :
    ((f.smulRight y : E →L[𝕜] F) : E →ₗ[𝕜] F).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  have hle : LinearMap.range ((f.smulRight y : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤ Submodule.span 𝕜 {y} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (f x) (Submodule.subset_span (Set.mem_singleton y))
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {y}) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton y)
  have hfg : (Submodule.span 𝕜 {y}).FG := Submodule.fg_span_singleton y
  have hsub : Submodule.FG ((LinearMap.range ((f.smulRight y : E →L[𝕜] F) : E →ₗ[𝕜] F)).comap
      (Submodule.span 𝕜 {y}).subtype) :=
    IsNoetherian.noetherian _
  have hmap : ((LinearMap.range ((f.smulRight y : E →L[𝕜] F) : E →ₗ[𝕜] F)).comap
      (Submodule.span 𝕜 {y}).subtype).map (Submodule.span 𝕜 {y}).subtype =
      LinearMap.range ((f.smulRight y : E →L[𝕜] F) : E →ₗ[𝕜] F) :=
    Submodule.map_comap_eq_self (by simpa using hle)
  rw [← hmap]
  exact hsub.map _

/-- Every nuclear operator from a normed space `E` into a Banach space `F` over `[RCLike 𝕜]`
is a compact operator. -/
theorem isCompactOperator_of_mem_nuclearOperators {T : E →L[𝕜] F}
    (hT : T ∈ nuclearOperators 𝕜 E F) : IsCompactOperator T := by
  obtain ⟨f, y, hsum, -, -⟩ :=
    exists_hasSum_smulRight_of_nuclearGauge_lt (nuclearGauge_lt_top_iff.2 hT)
  refine isCompactOperator_of_tendsto (f := T)
    (F := fun s : Finset ℕ ↦ ∑ n ∈ s, (f n).smulRight (y n)) hsum ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  have hfin : (((∑ n ∈ s, (f n).smulRight (y n) : E →L[𝕜] F) : E →ₗ[𝕜] F)).HasFiniteRange := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, ContinuousLinearMap.toLinearMap_add]
      exact (hasFiniteRange_smulRight (f a) (y a)).add ih
  exact hfin.isCompactOperator

/-- For every `1 ≤ p ≤ ∞` and continuous linear map `T : E →L[𝕜] F` into a Banach space `F`,
the `p`-summing gauge is dominated by the nuclear gauge: `π_p(T) ≤ ν(T)`. -/
theorem summingENorm_le_nuclearGauge (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    T.summingENorm p ≤ nuclearGauge 𝕜 E F T := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨f, y, hsum, -, hcost⟩ := exists_hasSum_smulRight_of_nuclearGauge_lt hc
  have hle : T.summingENorm p ≤ ∑' n, ‖f n‖ₑ * ‖y n‖ₑ := by
    have hclosed : IsClosed {S : E →L[𝕜] F | S.summingENorm p ≤ ∑' n, ‖f n‖ₑ * ‖y n‖ₑ} :=
      (ContinuousLinearMap.lowerSemicontinuous_summingENorm (p := p)).isClosed_preimage _
    refine hclosed.mem_of_tendsto hsum (Filter.Eventually.of_forall fun s ↦ ?_)
    have hfin : (∑ n ∈ s, (f n).smulRight (y n)).summingENorm p ≤
        ∑ n ∈ s, ‖f n‖ₑ * ‖y n‖ₑ := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (ContinuousLinearMap.summingENorm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.summingENorm_smulRight_le (f a) (y a)) ih)
    exact hfin.trans (sum_le_tsum s)
  exact hle.trans_lt hcost

/-- Every nuclear operator into a Banach space is absolutely `p`-summing for every `1 ≤ p`. -/
theorem mem_absolutelySummingOperators_of_mem_nuclear (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : E →L[𝕜] F}
    (hT : T ∈ nuclearOperators 𝕜 E F) : T ∈ absolutelySummingOperators 𝕜 p E F :=
  mem_absolutelySummingOperators.2
    ((summingENorm_le_nuclearGauge p T).trans_lt (nuclearGauge_lt_top_iff.2 hT))

/-- The identity operator on any finite-dimensional Banach space over `[RCLike 𝕜]` is nuclear. -/
theorem id_mem_nuclearOperators_of_finiteDimensional [FiniteDimensional 𝕜 F] :
    ContinuousLinearMap.id 𝕜 F ∈ nuclearOperators 𝕜 F F := by
  let b := Module.finBasis 𝕜 F
  have hsum : ∑ i, (b.coord i).toContinuousLinearMap.smulRight (b i) =
      ContinuousLinearMap.id 𝕜 F := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ContinuousLinearMap.id_apply]
    exact b.sum_repr x
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ ↦ smulRight_mem_nuclearOperators _ _

end NuclearBridges

section NuclearWitnesses

/-- Positive nontrivial witness: `EuclideanSpace 𝕜 (Fin 2)` has a nuclear identity operator. -/
theorem id_mem_nuclearOperators_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)) ∈
        nuclearOperators 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, id_mem_nuclearOperators_of_finiteDimensional (𝕜 := 𝕜)
    (F := EuclideanSpace 𝕜 (Fin 2))⟩

private theorem not_finiteDimensional_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) :=
    lp.linearIndependent_single_one
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

/-- Negative nontrivial witness: the identity operator on `lp (fun _ : ℕ ↦ 𝕜) 2` is neither
compact nor nuclear. -/
theorem not_id_mem_nuclearOperators_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ∉
        nuclearOperators 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    refine ⟨⟨0, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1, fun h ↦ ?_⟩⟩
    have h0 := congr_arg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z 0) h
    simp [lp.single_apply] at h0
  have hnc : ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun h ↦
    not_finiteDimensional_lp_two 𝕜 (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) h)
  exact ⟨hnt, hnc, fun h ↦ hnc (isCompactOperator_of_mem_nuclearOperators h)⟩

end NuclearWitnesses

end TauCeti

/-! ### Schwartz and nuclear locally convex spaces -/

section LocallyConvexClasses

/-- A topological vector space `E` over a nontrivially normed field `𝕜` is a **Schwartz space**
(`IsSchwartzSpace 𝕜 E`) if for every continuous seminorm `p` on `E` there exists a continuous
seminorm `q ≥ p` such that the canonical linking contraction `J_{p, q} : q.LocalCompletion →L[𝕜]
p.LocalCompletion` is a compact operator. -/
@[mk_iff]
class IsSchwartzSpace (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every continuous seminorm `p` is dominated by a continuous seminorm `q ≥ p` with compact
  local linking map `q.LocalCompletion →L[𝕜] p.LocalCompletion`. -/
  exists_le_isCompactOperator :
    ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
        IsCompactOperator (Seminorm.localLinkingOfLe hpq)

/-- A topological vector space `E` over a nontrivially normed field `𝕜` is a **nuclear space**
(`IsNuclearSpace 𝕜 E`) if for every continuous seminorm `p` on `E` there exists a continuous
seminorm `q ≥ p` such that the canonical linking contraction `J_{p, q} : q.LocalCompletion →L[𝕜]
p.LocalCompletion` is a nuclear operator between Banach spaces. -/
@[mk_iff]
class IsNuclearSpace (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every continuous seminorm `p` is dominated by a continuous seminorm `q ≥ p` with nuclear
  local linking map `q.LocalCompletion →L[𝕜] p.LocalCompletion`. -/
  exists_le_mem_nuclearOperators :
    ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
        Seminorm.localLinkingOfLe hpq ∈
          TauCeti.nuclearOperators 𝕜 q.LocalCompletion p.LocalCompletion

section SeminormHelpers

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

private theorem seminorm_le_inv_smul_smul {q : Seminorm 𝕜 E} {C : ℝ≥0} (hC : C ≠ 0) :
    q ≤ C⁻¹ • (C • q) := fun x ↦ by
  change q x ≤ (C⁻¹ : ℝ) * ((C : ℝ) * q x)
  rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hC), one_mul]

/-- Helper equivalence between `(C • q).LocalCompletion` and `q.LocalCompletion` when `C ≠ 0`. -/
private noncomputable def localCompletionSmulEquiv {q : Seminorm 𝕜 E} {C : ℝ≥0} (hC : C ≠ 0) :
    (C • q).LocalCompletion ≃L[𝕜] q.LocalCompletion :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (Seminorm.localLinking (p := q) (q := C • q) (C := C⁻¹) (seminorm_le_inv_smul_smul hC))
    (Seminorm.localLinking (p := C • q) (q := q) (C := C) le_rfl)
    (by
      have h := Seminorm.localLinking_comp (p := q) (q := C • q) (r := q)
        (C₁ := C⁻¹) (C₂ := C) (C₃ := 1) (seminorm_le_inv_smul_smul hC) le_rfl (by simp)
      simpa only [Seminorm.localLinking_id] using h)
    (by
      have h := Seminorm.localLinking_comp (p := C • q) (q := q) (r := C • q)
        (C₁ := C) (C₂ := C⁻¹) (C₃ := 1) le_rfl (seminorm_le_inv_smul_smul hC) (by simp)
      simpa only [Seminorm.localLinking_id] using h)

private theorem seminorm_smul_le_smul {p q : Seminorm 𝕜 E} (C : ℝ≥0) (h : p ≤ q) :
    C • p ≤ C • q := fun x ↦ mul_le_mul_of_nonneg_left (h x) C.coe_nonneg

end SeminormHelpers

section EquivalencesAndImplications

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Characterization of `IsSchwartzSpace 𝕜 E` via scaled linking maps `p ≤ C • q`. -/
theorem isSchwartzSpace_iff_exists_smul :
    IsSchwartzSpace 𝕜 E ↔
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (C : ℝ≥0) (hpq : p ≤ C • q),
          IsCompactOperator (Seminorm.localLinking hpq) := by
  rw [isSchwartzSpace_iff]
  constructor
  · intro h p hp
    obtain ⟨q, hq, hpq, hcomp⟩ := h p hp
    exact ⟨q, hq, 1, by simpa only [one_smul] using hpq, hcomp⟩
  · intro h p hp
    obtain ⟨q, hq, C, hpq, hcomp⟩ := h p hp
    by_cases hC : C = 0
    · subst hC
      have hp0 : p = 0 := by
        ext x
        exact le_antisymm (by simpa using hpq x) (apply_nonneg p x)
      refine ⟨p, hp, le_rfl, ?_⟩
      have : Subsingleton p.LocalCompletion := by
        refine ⟨fun x y ↦ ?_⟩
        rw [← sub_eq_zero, ← norm_eq_zero]
        have hzero : ∀ z : p.LocalCompletion, ‖z‖ = 0 := fun z ↦ by
          induction z using p.localCompletionInduction with
          | hclosed => exact isClosed_eq continuous_norm continuous_const
          | ih a => simp [hp0]
        exact hzero (x - y)
      exact isCompactOperator_of_locallyCompactSpace_dom _
    · refine ⟨C • q, hq.const_smul (C : ℝ), hpq, ?_⟩
      have hfac : Seminorm.localLinkingOfLe hpq =
          (Seminorm.localLinking hpq).comp (localCompletionSmulEquiv hC).toContinuousLinearMap :=
        (Seminorm.localLinking_comp hpq (seminorm_le_inv_smul_smul hC)
          (by simpa only [one_smul] using hpq)).symm
      rw [hfac]
      exact hcomp.comp_clm _

/-- Characterization of `IsNuclearSpace 𝕜 E` via scaled linking maps `p ≤ C • q`. -/
theorem isNuclearSpace_iff_exists_smul :
    IsNuclearSpace 𝕜 E ↔
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (C : ℝ≥0) (hpq : p ≤ C • q),
          Seminorm.localLinking hpq ∈
            TauCeti.nuclearOperators 𝕜 q.LocalCompletion p.LocalCompletion := by
  rw [isNuclearSpace_iff]
  constructor
  · intro h p hp
    obtain ⟨q, hq, hpq, hnuc⟩ := h p hp
    exact ⟨q, hq, 1, by simpa only [one_smul] using hpq, hnuc⟩
  · intro h p hp
    obtain ⟨q, hq, C, hpq, hnuc⟩ := h p hp
    by_cases hC : C = 0
    · subst hC
      have hp0 : p = 0 := by
        ext x
        exact le_antisymm (by simpa using hpq x) (apply_nonneg p x)
      refine ⟨p, hp, le_rfl, ?_⟩
      have hzero : Seminorm.localLinkingOfLe (le_refl p) = 0 := by
        ext x
        induction x using p.localCompletionInduction with
        | hclosed => exact isClosed_eq (Seminorm.localLinkingOfLe _).continuous continuous_const
        | ih a => simp [hp0]
      rw [hzero]
      exact Submodule.zero_mem _
    · refine ⟨C • q, hq.const_smul (C : ℝ), hpq, ?_⟩
      have hfac : Seminorm.localLinkingOfLe hpq =
          (Seminorm.localLinking hpq).comp (localCompletionSmulEquiv hC).toContinuousLinearMap :=
        (Seminorm.localLinking_comp hpq (seminorm_le_inv_smul_smul hC)
          (by simpa only [one_smul] using hpq)).symm
      rw [hfac]
      exact TauCeti.comp_right_mem_nuclearOperators hnuc _

/-- A directed generating seminorm family `f` whose members satisfy the Schwartz linking condition
implies `IsSchwartzSpace 𝕜 E`. -/
theorem IsSchwartzSpace.of_withSeminorms {ι : Type*} [Nonempty ι] {f : SeminormFamily 𝕜 E ι}
    (hf : WithSeminorms f) (hdir : Directed (· ≤ ·) f)
    (h : ∀ i, ∃ (j : ι) (C : ℝ≥0) (hij : f i ≤ C • f j),
      IsCompactOperator (Seminorm.localLinking hij)) : IsSchwartzSpace 𝕜 E := by
  rw [isSchwartzSpace_iff_exists_smul]
  intro p hp
  obtain ⟨s, C₁, -, hp_le⟩ := Seminorm.bound_of_continuous hf p hp
  obtain ⟨i, hi⟩ := hdir.finset_le s
  have hpi : p ≤ C₁ • f i :=
    hp_le.trans (seminorm_smul_le_smul C₁ (Finset.sup_le fun k hk ↦ hi k hk))
  obtain ⟨j, C₂, hij, hcomp⟩ := h i
  have hpj : p ≤ (C₁ * C₂) • f j :=
    hpi.trans (by rw [mul_smul]; exact seminorm_smul_le_smul C₁ hij)
  refine ⟨f j, hf.continuous_seminorm j, C₁ * C₂, hpj, ?_⟩
  have hfac : Seminorm.localLinking hpj =
      (Seminorm.localLinking hpi).comp (Seminorm.localLinking hij) :=
    (Seminorm.localLinking_comp hpi hij hpj).symm
  rw [hfac, ContinuousLinearMap.coe_comp]
  exact hcomp.clm_comp (Seminorm.localLinking hpi)

/-- A directed generating seminorm family `f` whose members satisfy the nuclear linking condition
implies `IsNuclearSpace 𝕜 E`. -/
theorem IsNuclearSpace.of_withSeminorms {ι : Type*} [Nonempty ι] {f : SeminormFamily 𝕜 E ι}
    (hf : WithSeminorms f) (hdir : Directed (· ≤ ·) f)
    (h : ∀ i, ∃ (j : ι) (C : ℝ≥0) (hij : f i ≤ C • f j),
      Seminorm.localLinking hij ∈
        TauCeti.nuclearOperators 𝕜 (f j).LocalCompletion (f i).LocalCompletion) :
    IsNuclearSpace 𝕜 E := by
  rw [isNuclearSpace_iff_exists_smul]
  intro p hp
  obtain ⟨s, C₁, -, hp_le⟩ := Seminorm.bound_of_continuous hf p hp
  obtain ⟨i, hi⟩ := hdir.finset_le s
  have hpi : p ≤ C₁ • f i :=
    hp_le.trans (seminorm_smul_le_smul C₁ (Finset.sup_le fun k hk ↦ hi k hk))
  obtain ⟨j, C₂, hij, hnuc⟩ := h i
  have hpj : p ≤ (C₁ * C₂) • f j :=
    hpi.trans (by rw [mul_smul]; exact seminorm_smul_le_smul C₁ hij)
  refine ⟨f j, hf.continuous_seminorm j, C₁ * C₂, hpj, ?_⟩
  have hfac : Seminorm.localLinking hpj =
      (Seminorm.localLinking hpi).comp (Seminorm.localLinking hij) :=
    (Seminorm.localLinking_comp hpi hij hpj).symm
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ hnuc

end EquivalencesAndImplications

/-- Every nuclear space over `[RCLike 𝕜]` is a Schwartz space. -/
theorem IsNuclearSpace.toIsSchwartzSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [h : IsNuclearSpace 𝕜 E] : IsSchwartzSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hpq, hnuc⟩ := h.exists_le_mem_nuclearOperators p hp
  exact ⟨q, hq, hpq, TauCeti.isCompactOperator_of_mem_nuclearOperators hnuc⟩

section EquivInvariance

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Continuous linear equivalence between local completions induced by a linear equivalence
`e : E ≃ₗ[𝕜] F` and a seminorm `p : Seminorm 𝕜 F`. -/
private noncomputable def localCompletionCompEquiv (e : E ≃ₗ[𝕜] F) (p : Seminorm 𝕜 F) :
    (p.comp e.toLinearMap).LocalCompletion ≃L[𝕜] p.LocalCompletion :=
  let fwd : (p.comp e.toLinearMap).LocalCompletion →L[𝕜] p.LocalCompletion :=
    (p.comp e.toLinearMap).localCompletionLift (p.toLocalCompletion.comp e.toLinearMap) 1 fun x ↦ by
      simp
  let inv : p.LocalCompletion →L[𝕜] (p.comp e.toLinearMap).LocalCompletion :=
    p.localCompletionLift ((p.comp e.toLinearMap).toLocalCompletion.comp e.symm.toLinearMap) 1
      fun y ↦ by simp
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (by
      ext y
      induction y using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (fwd.continuous.comp inv.continuous) continuous_id
      | ih b => simp [fwd, inv])
    (by
      ext x
      induction x using (p.comp e.toLinearMap).localCompletionInduction with
      | hclosed => exact isClosed_eq (inv.continuous.comp fwd.continuous) continuous_id
      | ih a => simp [fwd, inv])

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem localLinkingOfLe_comp_equiv (e : E ≃ₗ[𝕜] F) {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hpq : p.comp e.symm.toLinearMap ≤ q) :
    Seminorm.localLinkingOfLe (p := p) (q := q.comp e.toLinearMap)
        (fun x ↦ by simpa using hpq (e x)) =
      (localCompletionCompEquiv e.symm p).toContinuousLinearMap.comp
        ((Seminorm.localLinkingOfLe hpq).comp
          (localCompletionCompEquiv e q).toContinuousLinearMap) := by
  ext x
  induction x using (q.comp e.toLinearMap).localCompletionInduction with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp [localCompletionCompEquiv]

/-- The Schwartz property transfers along a continuous linear equivalence. -/
theorem IsSchwartzSpace.of_continuousLinearEquiv [h : IsSchwartzSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    IsSchwartzSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp e.symm.toLinearMap
  have hpF : Continuous pF := hp.comp e.symm.continuous
  obtain ⟨qF, hqF, hpqF, hcomp⟩ := h.exists_le_isCompactOperator pF hpF
  let q : Seminorm 𝕜 E := qF.comp e.toLinearMap
  have hq : Continuous q := hqF.comp e.continuous
  have hpq : p ≤ q := fun x ↦ by simpa [pF, q] using hpqF (e x)
  refine ⟨q, hq, hpq, ?_⟩
  rw [localLinkingOfLe_comp_equiv e.toLinearEquiv hpqF]
  rw [ContinuousLinearMap.coe_comp]
  exact (hcomp.comp_clm _).clm_comp _

/-- A continuous linear equivalence preserves `IsSchwartzSpace`. -/
theorem ContinuousLinearEquiv.isSchwartzSpace_iff (e : E ≃L[𝕜] F) :
    IsSchwartzSpace 𝕜 E ↔ IsSchwartzSpace 𝕜 F :=
  ⟨fun _ ↦ IsSchwartzSpace.of_continuousLinearEquiv e.symm,
    fun _ ↦ IsSchwartzSpace.of_continuousLinearEquiv e⟩

/-- The nuclearity property transfers along a continuous linear equivalence. -/
theorem IsNuclearSpace.of_continuousLinearEquiv [h : IsNuclearSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    IsNuclearSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp e.symm.toLinearMap
  have hpF : Continuous pF := hp.comp e.symm.continuous
  obtain ⟨qF, hqF, hpqF, hnuc⟩ := h.exists_le_mem_nuclearOperators pF hpF
  let q : Seminorm 𝕜 E := qF.comp e.toLinearMap
  have hq : Continuous q := hqF.comp e.continuous
  have hpq : p ≤ q := fun x ↦ by simpa [pF, q] using hpqF (e x)
  refine ⟨q, hq, hpq, ?_⟩
  rw [localLinkingOfLe_comp_equiv e.toLinearEquiv hpqF]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

/-- A continuous linear equivalence preserves `IsNuclearSpace`. -/
theorem ContinuousLinearEquiv.isNuclearSpace_iff (e : E ≃L[𝕜] F) :
    IsNuclearSpace 𝕜 E ↔ IsNuclearSpace 𝕜 F :=
  ⟨fun _ ↦ IsNuclearSpace.of_continuousLinearEquiv e.symm,
    fun _ ↦ IsNuclearSpace.of_continuousLinearEquiv e⟩

end EquivInvariance

/-! ### Hilbert seminorm domination, normed nuclear spaces, and Montel compactness -/

section StructuralTheorems

/-- Helper: pullback of an inner-product-space norm is a Hilbert seminorm. -/
private theorem isHilbert_normSeminorm_comp {𝕜 E H : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (f : E →ₗ[𝕜] H) :
    ((normSeminorm 𝕜 H).comp f).IsHilbert := fun x y ↦ by
  change ‖f (x + y)‖ * ‖f (x + y)‖ + ‖f (x - y)‖ * ‖f (x - y)‖ =
    2 * (‖f x‖ * ‖f x‖ + ‖f y‖ * ‖f y‖)
  rw [map_add, map_sub]
  exact parallelogram_law_with_norm_mul 𝕜 (f x) (f y)

/-- **Hilbert seminorm domination in nuclear spaces**: on any nuclear topological vector space
over `[RCLike 𝕜]`, every continuous seminorm `p` is dominated by a continuous Hilbert seminorm
`h` (`p ≤ h` and `h.IsHilbert`). -/
theorem IsNuclearSpace.exists_isHilbert_between {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [h : IsNuclearSpace 𝕜 E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ hq : Seminorm 𝕜 E, Continuous hq ∧ hq.IsHilbert ∧ p ≤ hq := by
  obtain ⟨q, hq_cont, hpq, hnuc⟩ := h.exists_le_mem_nuclearOperators p hp
  have hsum2 : (Seminorm.localLinkingOfLe hpq).summingENorm 2 < ∞ :=
    TauCeti.mem_absolutelySummingOperators.1
      (TauCeti.mem_absolutelySummingOperators_of_mem_nuclear 2 hnuc)
  let C : ℝ := ((Seminorm.localLinkingOfLe hpq).summingENorm 2).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hleC : (Seminorm.localLinkingOfLe hpq).summingENorm 2 ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_toReal hsum2.ne]
  let : MeasurableSpace (WeakDual 𝕜 q.LocalCompletion) := borel (WeakDual 𝕜 q.LocalCompletion)
  have : BorelSpace (WeakDual 𝕜 q.LocalCompletion) := ⟨rfl⟩
  obtain ⟨ν, hprob, -, hdom⟩ :=
    (ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_norm_le_mul_norm_evalLp
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top hC0).1 hleC
  let j : q.LocalCompletion →L[𝕜] MeasureTheory.Lp 𝕜 2 ν := WeakDual.evalLp 2 ν
  let f : E →ₗ[𝕜] MeasureTheory.Lp 𝕜 2 ν :=
    ((C : 𝕜) • j).toLinearMap.comp q.toLocalCompletion
  let hsem : Seminorm 𝕜 E := (normSeminorm 𝕜 (MeasureTheory.Lp 𝕜 2 ν)).comp f
  let CNN : ℝ≥0 := ⟨C, hC0⟩
  have hf_le : hsem ≤ CNN • q := fun x ↦ by
    change ‖((C : 𝕜) • j) (q.toLocalCompletion x)‖ ≤ C * q x
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hC0]
    calc
      C * ‖j (q.toLocalCompletion x)‖ ≤ C * (‖j‖ * ‖q.toLocalCompletion x‖) := by
        gcongr
        exact j.le_opNorm _
      _ ≤ C * (1 * q x) := by
        rw [Seminorm.norm_toLocalCompletion]
        gcongr
        exact WeakDual.norm_evalLp_le ν
      _ = C * q x := by ring
  refine ⟨hsem, ?_, ?_, ?_⟩
  · exact Seminorm.continuous_of_le (hq_cont.const_smul (CNN : ℝ)) hf_le
  · exact isHilbert_normSeminorm_comp f
  · intro x
    change p x ≤ ‖((C : 𝕜) • j) (q.toLocalCompletion x)‖
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hC0]
    have hpx := hdom (q.toLocalCompletion x)
    rwa [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
      Seminorm.norm_toLocalCompletion] at hpx

/-- Every normed Schwartz space over `[RCLike 𝕜]` is finite-dimensional. -/
theorem IsSchwartzSpace.finiteDimensional_of_normed {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [h : IsSchwartzSpace 𝕜 E] :
    FiniteDimensional 𝕜 E := by
  let p : Seminorm 𝕜 E := normSeminorm 𝕜 E
  obtain ⟨q, hq_cont, hpq, hcomp⟩ := h.exists_le_isCompactOperator p continuous_norm
  obtain ⟨C, -, hqC⟩ := Seminorm.bound_of_continuous_normedSpace q hq_cont
  let iQ : E →L[𝕜] q.LocalCompletion :=
    q.toLocalCompletion.mkContinuous C fun x ↦ by
      rw [Seminorm.norm_toLocalCompletion]
      exact hqC x
  have hisom : Isometry (p.toLocalCompletion : E → p.LocalCompletion) :=
    AddMonoidHomClass.isometry_of_norm p.toLocalCompletion fun x ↦ by simp [p]
  let e : UniformSpace.Completion E ≃L[𝕜] p.LocalCompletion :=
    let f : E →L[𝕜] p.LocalCompletion :=
      p.toLocalCompletion.mkContinuous 1 fun x ↦ by simp [p]
    let g : p.LocalCompletion →L[𝕜] UniformSpace.Completion E :=
      p.localCompletionLift (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)).toLinearMap 1
        fun x ↦ by simp [p]
    ContinuousLinearEquiv.ofContinuousLinearMap f.fromCompletion g
      (by
        ext y
        induction y using p.localCompletionInduction with
        | hclosed => exact isClosed_eq (f.fromCompletion.continuous.comp g.continuous) continuous_id
        | ih a => simp [f, g, ContinuousLinearMap.fromCompletion_apply_coe])
      (by
        ext x
        induction x using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (g.continuous.comp f.fromCompletion.continuous) continuous_id
        | ih a => simp [f, g, ContinuousLinearMap.fromCompletion_apply_coe])
  have hcomp_id : IsCompactOperator (ContinuousLinearMap.id 𝕜 p.LocalCompletion) := by
    have hcomp_eq : ContinuousLinearMap.id 𝕜 p.LocalCompletion =
        (Seminorm.localLinkingOfLe hpq).comp
          (iQ.fromCompletion.comp e.symm.toContinuousLinearMap) := by
      ext x
      induction x using p.localCompletionInduction with
      | hclosed => exact isClosed_eq continuous_id (by fun_prop)
      | ih a => simp [e, iQ, ContinuousLinearMap.fromCompletion_apply_coe]
    rw [hcomp_eq]
    exact hcomp.comp_clm _
  have : FiniteDimensional 𝕜 p.LocalCompletion :=
    FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hcomp_id
  exact FiniteDimensional.of_injective p.toLocalCompletion hisom.injective

/-- Every normed nuclear space over `[RCLike 𝕜]` is finite-dimensional. -/
theorem IsNuclearSpace.finiteDimensional_of_normed {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    FiniteDimensional 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  IsSchwartzSpace.finiteDimensional_of_normed

/-- **Montel property of complete Schwartz spaces**: in a complete polynormable uniform Schwartz
space (in particular, in every nuclear Fréchet space), every closed von Neumann bounded subset
is compact. -/
theorem IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [CompleteSpace E] [h : IsSchwartzSpace 𝕜 E]
    {K : Set E} (hK_closed : IsClosed K) (hK_bdd : Bornology.IsVonNBounded 𝕜 K) :
    IsCompact K := by
  refine TotallyBounded.isCompact_of_isClosed ?_ hK_closed
  have hbasis_nhds : (𝓝 (0 : E)).HasBasis (fun p : Seminorm 𝕜 E ↦ Continuous p)
      (fun p ↦ p.ball 0 1) :=
    PolynormableSpace.hasBasis_zero_ball 𝕜 E
  have hbasis_unif : (𝓤 E).HasBasis (fun p : Seminorm 𝕜 E ↦ Continuous p)
      (fun p ↦ {xy : E × E | xy.2 - xy.1 ∈ p.ball 0 1}) := by
    rw [uniformity_eq_comap_nhds_zero E]
    exact hbasis_nhds.comap _
  rw [hbasis_unif.totallyBounded_iff]
  intro p hp
  obtain ⟨q, hq, hpq, hcomp⟩ := h.exists_le_isCompactOperator p hp
  have hq_bdd : ∃ R > 0, ∀ x ∈ K, q x < R :=
    (PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.1 hK_bdd ⟨q, hq⟩
  obtain ⟨R, hR_pos, hR⟩ := hq_bdd
  have htot : TotallyBounded (p.toLocalCompletion '' K) := by
    refine (hcomp.totallyBounded_image_closedBall R).subset ?_
    rintro _ ⟨x, hxK, rfl⟩
    refine ⟨q.toLocalCompletion x, ?_, Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x⟩
    rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion]
    exact (hR x hxK).le
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded htot 1 one_pos
  choose g hgK hg_eq using fun y : t ↦ ht_sub y.property
  have : Finite t := ht_fin.to_subtype
  refine ⟨Set.range g, Set.finite_range g, fun x hxK ↦ ?_⟩
  have hx_mem : p.toLocalCompletion x ∈ p.toLocalCompletion '' K := ⟨x, hxK, rfl⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.1 (hcover hx_mem)
  refine Set.mem_iUnion₂.2 ⟨g ⟨z, hzt⟩, ⟨⟨z, hzt⟩, rfl⟩, ?_⟩
  change g ⟨z, hzt⟩ - x ∈ p.ball 0 1
  rw [Seminorm.mem_ball_zero]
  rw [Metric.mem_ball, dist_eq_norm] at hxz
  have hgx : p.toLocalCompletion (g ⟨z, hzt⟩) = z := hg_eq ⟨z, hzt⟩
  have hnorm : p (g ⟨z, hzt⟩ - x) = ‖p.toLocalCompletion x - z‖ := by
    rw [← Seminorm.norm_toLocalCompletion p, map_sub, hgx, norm_sub_rev]
  rwa [hnorm]

/-- Every finite-dimensional topological vector space over `[RCLike 𝕜]` is nuclear. -/
theorem IsNuclearSpace.of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [FiniteDimensional 𝕜 E] :
    IsNuclearSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ⟨p, hp, le_rfl, ?_⟩⟩
  rw [Seminorm.localLinkingOfLe_refl]
  have hsub : LinearMap.range p.toLocalCompletion = ⊤ := by
    have : FiniteDimensional 𝕜 (LinearMap.range p.toLocalCompletion) :=
      Module.Finite.range p.toLocalCompletion
    have hclosed : IsClosed (LinearMap.range p.toLocalCompletion : Set p.LocalCompletion) :=
      Submodule.isClosed_of_finiteDimensional _
    have hdense : Dense (LinearMap.range p.toLocalCompletion : Set p.LocalCompletion) :=
      p.denseRange_toLocalCompletion
    have hset : (LinearMap.range p.toLocalCompletion : Set p.LocalCompletion) = Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    exact Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      change x ∈ (LinearMap.range p.toLocalCompletion : Set p.LocalCompletion)
      rw [hset]
      trivial⟩
  have hsurj : Function.Surjective p.toLocalCompletion := LinearMap.range_eq_top.1 hsub
  have : FiniteDimensional 𝕜 p.LocalCompletion :=
    Module.Finite.of_surjective p.toLocalCompletion hsurj
  exact TauCeti.id_mem_nuclearOperators_of_finiteDimensional

/-- Every linear subspace of a nuclear locally convex space over `[RCLike 𝕜]` (with the subspace
topology) is nuclear. -/
theorem IsNuclearSpace.submodule {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] [h : IsNuclearSpace 𝕜 E] (S : Submodule 𝕜 E) :
    IsNuclearSpace 𝕜 S := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨pE, hpE_cont, hp_le⟩ :=
    Seminorm.exists_le_comp_of_isInducing hp (f := S.subtype) Topology.IsInducing.subtypeVal
  obtain ⟨hE, hhE_cont, hhE_hilb, hpE_le_hE⟩ := h.exists_isHilbert_between hpE_cont
  obtain ⟨qE, hqE_cont, hhE_le_qE, hnuc⟩ := h.exists_le_mem_nuclearOperators hE hhE_cont
  let q : Seminorm 𝕜 S := qE.comp S.subtype
  have hq_cont : Continuous q := hqE_cont.comp continuous_subtypeVal
  have hpq : p ≤ q := fun x ↦ (hp_le x).trans ((hpE_le_hE x).trans (hhE_le_qE x))
  refine ⟨q, hq_cont, hpq, ?_⟩
  -- Factor `localLinkingOfLe hpq : q.LocalCompletion →L[𝕜] p.LocalCompletion` through
  -- `localLinkingOfLe hhE_le_qE : qE.LocalCompletion →L[𝕜] hE.LocalCompletion` using the
  -- orthogonal projection onto the closed range of `hS.LocalCompletion →ₗᵢ hE.LocalCompletion`.
  let : InnerProductSpace 𝕜 hE.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hhE_hilb
  let ιQ : q.LocalCompletion →L[𝕜] qE.LocalCompletion :=
    q.localCompletionLift (qE.toLocalCompletion.comp S.subtype) 1 fun x ↦ by simp [q]
  let hS : Seminorm 𝕜 S := hE.comp S.subtype
  let ιH : hS.LocalCompletion →ₗᵢ[𝕜] hE.LocalCompletion :=
    let f : hS.LocalCompletion →L[𝕜] hE.LocalCompletion :=
      hS.localCompletionLift (hE.toLocalCompletion.comp S.subtype) 1 fun x ↦ by simp [hS]
    { toLinearMap := f.toLinearMap
      norm_map' := fun x ↦ by
        induction x using hS.localCompletionInduction with
        | hclosed => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
        | ih a => simp [f, hS] }
  let K : Submodule 𝕜 hE.LocalCompletion := LinearMap.range ιH.toLinearMap
  have hK_closed : IsClosed (K : Set hE.LocalCompletion) :=
    ιH.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let ιHK : hS.LocalCompletion →ₗᵢ[𝕜] K :=
    { toLinearMap := ιH.toLinearMap.codRestrict K fun x ↦ LinearMap.mem_range_self _ x
      norm_map' := fun x ↦ ιH.norm_map x }
  let eK : hS.LocalCompletion ≃ₗᵢ[𝕜] K :=
    LinearIsometryEquiv.ofSurjective ιHK fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let rH : hE.LocalCompletion →L[𝕜] hS.LocalCompletion :=
    eK.symm.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let jP : hS.LocalCompletion →L[𝕜] p.LocalCompletion :=
    Seminorm.localLinkingOfLe (p := p) (q := hS) fun x ↦ (hp_le x).trans (hpE_le_hE x)
  have hfac : Seminorm.localLinkingOfLe hpq =
      (jP.comp rH).comp ((Seminorm.localLinkingOfLe hhE_le_qE).comp ιQ) := by
    ext x
    induction x using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      have hιHa : ιH (hS.toLocalCompletion a) = hE.toLocalCompletion (a : E) := by
        simp [ιH]
      have hmem : hE.toLocalCompletion (a : E) ∈ K := ⟨hS.toLocalCompletion a, hιHa⟩
      have hproj : K.orthogonalProjectionOnto (hE.toLocalCompletion (a : E)) =
          ⟨hE.toLocalCompletion (a : E), hmem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨hE.toLocalCompletion (a : E), hmem⟩
      have heK : eK (hS.toLocalCompletion a) = ⟨hE.toLocalCompletion (a : E), hmem⟩ := by
        ext
        exact hιHa
      have hrH : rH (hE.toLocalCompletion (a : E)) = hS.toLocalCompletion a := by
        change eK.symm.toLinearIsometry.toContinuousLinearMap
            (K.orthogonalProjectionOnto (hE.toLocalCompletion (a : E))) = hS.toLocalCompletion a
        rw [hproj, ← heK, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        ιQ, Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply,
        Submodule.coe_subtype, hrH, jP]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

/-- Positive nontrivial witness: `EuclideanSpace 𝕜 (Fin 2)` is nuclear over `[RCLike 𝕜]`. -/
theorem isNuclearSpace_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧ IsNuclearSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, IsNuclearSpace.of_finiteDimensional⟩

/-- Positive nontrivial witness: `EuclideanSpace 𝕜 (Fin 2)` is Schwartz over `[RCLike 𝕜]`. -/
theorem isSchwartzSpace_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧ IsSchwartzSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  let _ : IsNuclearSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := IsNuclearSpace.of_finiteDimensional
  ⟨inferInstance, IsNuclearSpace.toIsSchwartzSpace⟩

/-- Negative nontrivial witness: `lp (fun _ : ℕ ↦ 𝕜) 2` is nontrivial and not Schwartz. -/
theorem not_isSchwartzSpace_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) ∧ ¬ IsSchwartzSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ⟨(TauCeti.not_id_mem_nuclearOperators_lp_two 𝕜).1, fun h ↦
    let _ := h
    have hfin : FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
      IsSchwartzSpace.finiteDimensional_of_normed
    (TauCeti.not_id_mem_nuclearOperators_lp_two 𝕜).2.1
      ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜) (E := lp (fun _ : ℕ ↦ 𝕜) 2)).2 hfin)⟩

/-- Negative nontrivial witness: `lp (fun _ : ℕ ↦ 𝕜) 2` is nontrivial and not nuclear. -/
theorem not_isNuclearSpace_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) ∧ ¬ IsNuclearSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ⟨(TauCeti.not_id_mem_nuclearOperators_lp_two 𝕜).1, fun h ↦
    (not_isSchwartzSpace_lp_two 𝕜).2 (let _ := h; IsNuclearSpace.toIsSchwartzSpace)⟩

end StructuralTheorems

end LocallyConvexClasses

end

/-! ### Continuous bilinear bounds, equicontinuity, local separability, and dual maps -/

public section

open Filter Set Topology UniformSpace
open scoped ENNReal NNReal InnerProductSpace Uniformity

namespace PaperLib

section BilinearAndEquicontinuity

/-- **Seminorm bound for continuous bilinear maps on Fréchet spaces**: every continuous bilinear
map `B : E →L[𝕜] E →L[𝕜] F` from a Fréchet space `E` over `[RCLike 𝕜]` into a normed space `F`
(with no symmetry assumption) satisfies `‖B x y‖ ≤ p x * p y` for some continuous seminorm `p` on
`E`. -/
theorem exists_seminorm_bound_bilinear {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (B : E →L[𝕜] E →L[𝕜] F) :
    ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ x y : E, ‖B x y‖ ≤ p x * p y := by
  have hbaire : BaireSpace E := hF.baireSpace
  have hE_unif : IsUniformAddGroup E := hF.isUniformAddGroup
  obtain ⟨r, hr_mono, hr_ws⟩ := hF.exists_monotone_nat
  let U : ℕ → Set E := fun n ↦ {x : E | ∀ y : E, r n y ≤ 1 → ‖B x y‖ ≤ (n : ℝ)}
  have hU_closed : ∀ n : ℕ, IsClosed (U n) := fun n ↦ by
    have hU_eq : U n = ⋂ (y : E) (_ : r n y ≤ 1), {x : E | ‖B x y‖ ≤ (n : ℝ)} := by
      ext x
      simp [U]
    rw [hU_eq]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun x : E ↦ ‖B x y‖ :=
      continuous_norm.comp ((continuous_eval_const y).comp B.continuous)
    exact isClosed_le hcont continuous_const
  have hU_union : ⋃ n : ℕ, U n = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    let qx : Seminorm 𝕜 E := (normSeminorm 𝕜 F).comp (B x).toLinearMap
    have hqx_cont : Continuous qx := continuous_norm.comp (B x).continuous
    obtain ⟨s, C, -, hqx_le⟩ := Seminorm.bound_of_continuous hr_ws qx hqx_cont
    let k : ℕ := s.sup id
    have hsup_le : s.sup r ≤ r k := Finset.sup_le fun i hi ↦ hr_mono (Finset.le_sup (f := id) hi)
    let n : ℕ := max k ⌈(C : ℝ)⌉₊
    refine Set.mem_iUnion.2 ⟨n, fun y hy ↦ ?_⟩
    have hkn : k ≤ n := le_max_left k _
    have hCn : (C : ℝ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right k _)
    have hry : r k y ≤ 1 := (hr_mono hkn y).trans hy
    calc
      ‖B x y‖ = qx y := rfl
      _ ≤ (C : ℝ) * (s.sup r) y := hqx_le y
      _ ≤ (C : ℝ) * r k y := by
            gcongr
            exact hsup_le y
      _ ≤ (C : ℝ) * 1 := by gcongr
      _ = (C : ℝ) := mul_one _
      _ ≤ (n : ℝ) := hCn
  obtain ⟨n₀, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hU_closed hU_union
  have hx₀_mem : x₀ ∈ U n₀ := interior_subset hx₀
  have hnhds : {z : E | x₀ + z ∈ U n₀} ∈ 𝓝 (0 : E) := by
    have hmem : U n₀ ∈ 𝓝 x₀ :=
      mem_nhds_iff.2 ⟨interior (U n₀), interior_subset, isOpen_interior, hx₀⟩
    have hcont : Continuous fun z : E ↦ x₀ + z := continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hmem)
  obtain ⟨⟨s, δ⟩, hδ, hball⟩ := hr_ws.hasBasis_zero_ball.mem_iff.1 hnhds
  dsimp only at hδ hball
  let m₀ : ℕ := max n₀ (s.sup id)
  have hn0_le : n₀ ≤ m₀ := le_max_left _ _
  have hsup_le : s.sup r ≤ r m₀ :=
    Finset.sup_le fun i hi ↦ hr_mono ((Finset.le_sup (f := id) hi).trans (le_max_right n₀ _))
  have hbound : ∀ x y : E, r m₀ x < δ → r m₀ y ≤ 1 → ‖B x y‖ ≤ 2 * (n₀ : ℝ) := by
    intro x y hx hy
    have hx_ball : x ∈ (s.sup r).ball 0 δ := by
      rw [Seminorm.mem_ball_zero]
      exact (hsup_le x).trans_lt hx
    have hx0x : x₀ + x ∈ U n₀ := hball hx_ball
    have hy0 : r n₀ y ≤ 1 := (hr_mono hn0_le y).trans hy
    have h1 : ‖B (x₀ + x) y‖ ≤ (n₀ : ℝ) := hx0x y hy0
    have h2 : ‖B x₀ y‖ ≤ (n₀ : ℝ) := hx₀_mem y hy0
    have hsub : B x y = B (x₀ + x) y - B x₀ y := by
      rw [map_add, add_apply, add_sub_cancel_left]
    calc
      ‖B x y‖ = ‖B (x₀ + x) y - B x₀ y‖ := by rw [hsub]
      _ ≤ ‖B (x₀ + x) y‖ + ‖B x₀ y‖ := norm_sub_le _ _
      _ ≤ (n₀ : ℝ) + (n₀ : ℝ) := add_le_add h1 h2
      _ = 2 * (n₀ : ℝ) := by ring
  let M : ℝ := 4 * (n₀ : ℝ) / δ
  have hM_nonneg : 0 ≤ M := by positivity
  let K : ℝ := Real.sqrt M
  let KNN : ℝ≥0 := ⟨K, Real.sqrt_nonneg M⟩
  refine ⟨KNN • r m₀, (hr_ws.continuous_seminorm m₀).const_smul (KNN : ℝ), fun x y ↦ ?_⟩
  have hmain : ‖B x y‖ ≤ M * r m₀ x * r m₀ y := by
    have heps : ∀ ε : ℝ, 0 < ε → ‖B x y‖ ≤ M * (r m₀ x + ε) * (r m₀ y + ε) := by
      intro ε hε
      let a : ℝ := r m₀ x + ε
      let b : ℝ := r m₀ y + ε
      have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
      have hb : 0 < b := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
      let c₁ : ℝ := δ / (2 * a)
      let c₂ : ℝ := 1 / b
      have hc₁ : 0 < c₁ := div_pos hδ (mul_pos two_pos ha)
      have hc₂ : 0 < c₂ := one_div_pos.2 hb
      have hrx : r m₀ ((c₁ : 𝕜) • x) < δ := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc₁]
        calc
          c₁ * r m₀ x < c₁ * a := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hε) hc₁
          _ = δ / 2 := by simp [c₁]; field_simp
          _ < δ := half_lt_self hδ
      have hry : r m₀ ((c₂ : 𝕜) • y) ≤ 1 := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc₂]
        calc
          c₂ * r m₀ y ≤ c₂ * b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hc₂.le
          _ = 1 := by simp [c₂, hb.ne']
      have hscaled : ‖B ((c₁ : 𝕜) • x) ((c₂ : 𝕜) • y)‖ ≤ 2 * (n₀ : ℝ) := hbound _ _ hrx hry
      have hnorm : ‖B ((c₁ : 𝕜) • x) ((c₂ : 𝕜) • y)‖ = c₁ * c₂ * ‖B x y‖ := by
        rw [map_smul, map_smul B (c₁ : 𝕜) x, FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_smul,
          RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hc₂, abs_of_pos hc₁, mul_left_comm,
          ← mul_assoc]
      rw [hnorm] at hscaled
      have hc12 : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
      calc
        ‖B x y‖ = (c₁ * c₂)⁻¹ * (c₁ * c₂ * ‖B x y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc12.ne', one_mul]
        _ ≤ (c₁ * c₂)⁻¹ * (2 * (n₀ : ℝ)) := by gcongr
        _ = M * a * b := by
          simp only [M, c₁, c₂]
          field_simp
          ring
    have htend : Tendsto (fun ε : ℝ ↦ M * (r m₀ x + ε) * (r m₀ y + ε)) (𝓝[>] 0)
        (𝓝 (M * r m₀ x * r m₀ y)) := by
      have h0 : Continuous fun ε : ℝ ↦ M * (r m₀ x + ε) * (r m₀ y + ε) := by fun_prop
      have h1 : M * (r m₀ x + 0) * (r m₀ y + 0) = M * r m₀ x * r m₀ y := by ring
      simpa only [h1] using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ heps ε hε)
  change ‖B x y‖ ≤ (K * r m₀ x) * (K * r m₀ y)
  have hKK : K * K = M := Real.mul_self_sqrt hM_nonneg
  calc
    ‖B x y‖ ≤ M * r m₀ x * r m₀ y := hmain
    _ = (K * r m₀ x) * (K * r m₀ y) := by
          rw [← hKK]
          ring

/-- Every uniformly equicontinuous family `𝓕 : ι → E →L[𝕜] F` from a polynormable uniform
additive group `E` into a uniform additive group `F` over `[RCLike 𝕜]` is dominated on any
continuous seminorm `p₀` on `F` by a single continuous seminorm `p₁` on `E`. -/
theorem exists_seminorm_le_of_uniformEquicontinuous {ι 𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [PolynormableSpace 𝕜 E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    {𝓕 : ι → E →L[𝕜] F} (heq : UniformEquicontinuous (DFunLike.coe ∘ 𝓕))
    {p₀ : Seminorm 𝕜 F} (hp₀ : Continuous p₀) :
    ∃ p₁ : Seminorm 𝕜 E, Continuous p₁ ∧ ∀ (i : ι) (x : E), p₀ (𝓕 i x) ≤ p₁ x := by
  have hp0_ball : p₀.ball 0 1 ∈ 𝓝 (0 : F) := by
    rw [p₀.ball_zero_eq_preimage_ball]
    exact hp₀.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  have hent : {yy : F × F | yy.snd - yy.fst ∈ p₀.ball 0 1} ∈ 𝓤 F := by
    rw [uniformity_eq_comap_nhds_zero F]
    exact Filter.preimage_mem_comap hp0_ball
  have hv_ent : {xy : E × E | ∀ i : ι, (𝓕 i xy.fst, 𝓕 i xy.snd) ∈
      {yy : F × F | yy.snd - yy.fst ∈ p₀.ball 0 1}} ∈ 𝓤 E :=
    heq _ hent
  have hbasis_unif : (𝓤 E).HasBasis (fun p : Seminorm 𝕜 E ↦ Continuous p)
      (fun p ↦ {xy : E × E | xy.snd - xy.fst ∈ p.ball 0 1}) := by
    rw [uniformity_eq_comap_nhds_zero E]
    exact (PolynormableSpace.hasBasis_zero_ball 𝕜 E).comap _
  obtain ⟨p₁, hp₁, hp₁_sub⟩ := hbasis_unif.mem_iff.1 hv_ent
  refine ⟨p₁, hp₁, fun i x ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let a : ℝ := p₁ x + ε
  have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  let x' : E := ((a⁻¹ : ℝ) : 𝕜) • x
  have hx' : p₁ x' < 1 := by
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha)]
    calc
      a⁻¹ * p₁ x < a⁻¹ * a := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hε) (inv_pos.2 ha)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have h0x' : (0, x') ∈ {xy : E × E | xy.snd - xy.fst ∈ p₁.ball 0 1} := by
    simpa [Seminorm.mem_ball_zero] using hx'
  have hFx' := hp₁_sub h0x' i
  rw [Set.mem_ofPred_eq, map_zero, sub_zero, Seminorm.mem_ball_zero] at hFx'
  have hscal : p₀ (𝓕 i x') = a⁻¹ * p₀ (𝓕 i x) := by
    simp only [x', map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha)]
  rw [hscal] at hFx'
  have hmul := mul_lt_mul_of_pos_left hFx' ha
  rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_one] at hmul

/-- On a Fréchet space `E` over `[RCLike 𝕜]`, any family `S : α → E →L[𝕜] F` into a polynormable
uniform additive group `F` that is pointwise continuous on a compact set `K` is uniformly dominated
on `K` by a single continuous seminorm `p₁` on `E` (via `PolynormableSpace.banach_steinhaus`). -/
theorem IsFrechetSpace.exists_seminorm_le_of_continuousOn_isCompact {α 𝕜 E F : Type*} [RCLike 𝕜]
    [TopologicalSpace α]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace 𝕜 F]
    {K : Set α} (hK : IsCompact K) {S : α → E →L[𝕜] F}
    (hS : ∀ x : E, ContinuousOn (fun t ↦ S t x) K) {p₀ : Seminorm 𝕜 F} (hp₀ : Continuous p₀) :
    ∃ p₁ : Seminorm 𝕜 E, Continuous p₁ ∧ ∀ t ∈ K, ∀ x : E, p₀ (S t x) ≤ p₁ x := by
  have hE_unif : IsUniformAddGroup E := hF.isUniformAddGroup
  have hE_bar : BarrelledSpace 𝕜 E := hF.barrelledSpace
  have hE_smul : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  have hF_smul : ContinuousSMul 𝕜 F := PolynormableSpace.continuousSMul 𝕜 F
  let 𝓕 : K → E →L[𝕜] F := fun t ↦ S t.val
  have hbdd : ∀ x : E, Bornology.IsVonNBounded 𝕜 (Set.range fun t : K ↦ 𝓕 t x) := fun x ↦ by
    have hrange : (Set.range fun t : K ↦ 𝓕 t x) = (fun t : α ↦ S t x) '' K := by
      ext y
      simp [𝓕]
    rw [hrange]
    exact (hK.image_of_continuousOn (hS x)).isVonNBounded 𝕜
  have heq : UniformEquicontinuous (DFunLike.coe ∘ 𝓕) :=
    PolynormableSpace.banach_steinhaus hbdd
  obtain ⟨p₁, hp₁, hle⟩ := exists_seminorm_le_of_uniformEquicontinuous heq hp₀
  exact ⟨p₁, hp₁, fun t ht x ↦ hle ⟨t, ht⟩ x⟩

end BilinearAndEquicontinuity

section LocalSeparabilityAndDuality

/-- Every local Banach completion `p.LocalCompletion` of a Schwartz locally convex space over
`[RCLike 𝕜]` is separable. -/
theorem IsSchwartzSpace.separableSpace_localCompletion {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [h : IsSchwartzSpace 𝕜 E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    TopologicalSpace.SeparableSpace p.LocalCompletion := by
  obtain ⟨q, -, hpq, hcomp⟩ := h.exists_le_isCompactOperator p hp
  let K : ℕ → Set p.LocalCompletion := fun n ↦
    closure ((Seminorm.localLinkingOfLe hpq) '' Metric.closedBall 0 (n : ℝ))
  have hsep_K : ∀ n : ℕ, TopologicalSpace.IsSeparable (K n) := fun n ↦
    (hcomp.isCompact_closure_image_closedBall (n : ℝ)).isSeparable
  have hsep_U : TopologicalSpace.IsSeparable (⋃ n : ℕ, K n) :=
    TopologicalSpace.isSeparable_iUnion.2 hsep_K
  have hcov : Set.range (Seminorm.localLinkingOfLe hpq) ⊆ ⋃ n : ℕ, K n := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
    refine Set.mem_iUnion.2 ⟨n, subset_closure ⟨y, ?_, rfl⟩⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  have hcov_E : Set.range p.toLocalCompletion ⊆ ⋃ n : ℕ, K n := by
    rintro _ ⟨x, rfl⟩
    exact hcov ⟨q.toLocalCompletion x, Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x⟩
  have huniv : closure (⋃ n : ℕ, K n) = Set.univ :=
    Set.eq_univ_of_subset (closure_mono hcov_E) p.denseRange_toLocalCompletion.closure_range
  rw [← TopologicalSpace.isSeparable_univ_iff, ← huniv]
  exact hsep_U.closure

/-- For every continuous seminorm `p` on a nuclear locally convex space `E` over `[RCLike 𝕜]`,
there exist continuous Hilbert seminorms `p ≤ h₀ ≤ h₁` such that the linking contraction
`h₁.LocalCompletion →L[𝕜] h₀.LocalCompletion` is nuclear and `h₁.LocalCompletion` is
separable. -/
theorem IsNuclearSpace.exists_hilbert_nuclear_pair {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [hN : IsNuclearSpace 𝕜 E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ (h₀ h₁ : Seminorm 𝕜 E) (_ : Continuous h₀) (_ : Continuous h₁) (_ : p ≤ h₀)
      (hh01 : h₀ ≤ h₁), h₀.IsHilbert ∧ h₁.IsHilbert ∧
      Seminorm.localLinkingOfLe hh01 ∈
        TauCeti.nuclearOperators 𝕜 h₁.LocalCompletion h₀.LocalCompletion ∧
      TopologicalSpace.SeparableSpace h₁.LocalCompletion := by
  obtain ⟨h₀, hh₀_cont, hh₀_hilb, hp_h0⟩ := hN.exists_isHilbert_between hp
  obtain ⟨q, hq_cont, h0q, hnuc⟩ := hN.exists_le_mem_nuclearOperators h₀ hh₀_cont
  obtain ⟨h₁, hh₁_cont, hh₁_hilb, hq_h1⟩ := hN.exists_isHilbert_between hq_cont
  have hh01 : h₀ ≤ h₁ := h0q.trans hq_h1
  have hfac : Seminorm.localLinkingOfLe hh01 =
      (Seminorm.localLinkingOfLe h0q).comp (Seminorm.localLinkingOfLe hq_h1) :=
    (Seminorm.localLinkingOfLe_comp h0q hq_h1).symm
  have hh_nuc : Seminorm.localLinkingOfLe hh01 ∈
      TauCeti.nuclearOperators 𝕜 h₁.LocalCompletion h₀.LocalCompletion := by
    rw [hfac]
    exact TauCeti.comp_right_mem_nuclearOperators hnuc (Seminorm.localLinkingOfLe hq_h1)
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  exact ⟨h₀, h₁, hh₀_cont, hh₁_cont, hp_h0, hh01, hh₀_hilb, hh₁_hilb, hh_nuc,
    IsSchwartzSpace.separableSpace_localCompletion hh₁_cont⟩

/-- **Hilbert–Schmidt square-summability of nuclear operators**: if `J : H₁ →L[𝕜] H₀` is a nuclear
operator between Hilbert spaces over `[RCLike 𝕜]` and `v : ι → H₁` is any orthonormal family,
then `i ↦ ‖J (v i)‖ ^ 2` is summable. -/
theorem summable_norm_sq_of_mem_nuclearOperators {ι 𝕜 H₁ H₀ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
    {J : H₁ →L[𝕜] H₀} (hJ : J ∈ TauCeti.nuclearOperators 𝕜 H₁ H₀)
    {v : ι → H₁} (hv : Orthonormal 𝕜 v) :
    Summable (fun i : ι ↦ ‖J (v i)‖ ^ 2) := by
  obtain ⟨a, u, y, ha, hu, hy, hJsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hJ
  refine summable_of_sum_le (c := (∑' n : ℕ, ‖a n‖) ^ 2) (fun i ↦ sq_nonneg _) fun s ↦ ?_
  have huv_le : ∀ n : ℕ, ∀ i : ι, ‖u n (v i)‖ ≤ 1 := fun n i ↦
    calc
      ‖u n (v i)‖ ≤ ‖u n‖ * ‖v i‖ := (u n).le_opNorm (v i)
      _ ≤ 1 * 1 := by
        gcongr
        · exact hu n
        · exact (hv.left i).le
      _ = 1 := one_mul 1
  have hterm_sum : ∀ i : ι, Summable (fun n ↦ ‖a n • u n (v i) • y n‖) := fun i ↦ by
    refine ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, norm_smul]
    calc
      ‖a n‖ * (‖u n (v i)‖ * ‖y n‖) ≤ ‖a n‖ * (1 * 1) := by
        gcongr
        · exact huv_le n i
        · exact hy n
      _ = ‖a n‖ := by ring
  have hnorm_le : ∀ i : ι, ‖J (v i)‖ ≤ ∑' n, ‖a n‖ * ‖u n (v i)‖ := fun i ↦ by
    rw [← (hJsum (v i)).tsum_eq]
    refine (norm_tsum_le_tsum_norm (hterm_sum i)).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hterm_sum i) ?_
    · rw [norm_smul, norm_smul]
      calc
        ‖a n‖ * (‖u n (v i)‖ * ‖y n‖) ≤ ‖a n‖ * (‖u n (v i)‖ * 1) := by
          gcongr
          exact hy n
        _ = ‖a n‖ * ‖u n (v i)‖ := by ring
    · refine ha.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
      calc
        ‖a n‖ * ‖u n (v i)‖ ≤ ‖a n‖ * 1 := by gcongr; exact huv_le n i
        _ = ‖a n‖ := mul_one _
  have hcs : ∀ i : ι,
      (∑' n, ‖a n‖ * ‖u n (v i)‖) ^ 2 ≤
        (∑' n, ‖a n‖) * ∑' n, ‖a n‖ * ‖u n (v i)‖ ^ 2 := fun i ↦ by
    let f : ℕ → ℝ := fun n ↦ Real.sqrt ‖a n‖
    let g : ℕ → ℝ := fun n ↦ Real.sqrt ‖a n‖ * ‖u n (v i)‖
    have hfg_eq : (fun n ↦ ‖a n‖ * ‖u n (v i)‖) = (fun n ↦ f n * g n) := by
      ext n
      simp only [f, g]
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hf2 : (fun n ↦ f n ^ 2) = (fun n ↦ ‖a n‖) := by
      ext n
      simp [f, Real.sq_sqrt (norm_nonneg _)]
    have hg2 : (fun n ↦ g n ^ 2) = (fun n ↦ ‖a n‖ * ‖u n (v i)‖ ^ 2) := by
      ext n
      simp [g, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hsg2 : Summable (fun n ↦ g n ^ 2) := by
      rw [hg2]
      refine ha.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun n ↦ ?_
      calc
        ‖a n‖ * ‖u n (v i)‖ ^ 2 ≤ ‖a n‖ * 1 ^ 2 := by gcongr; exact huv_le n i
        _ = ‖a n‖ := by ring
    have hsfg : Summable (fun n ↦ f n * g n) := by
      rw [← hfg_eq]
      refine ha.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
      calc
        ‖a n‖ * ‖u n (v i)‖ ≤ ‖a n‖ * 1 := by gcongr; exact huv_le n i
        _ = ‖a n‖ := mul_one _
    rw [hfg_eq, ← hf2, ← hg2]
    refine le_of_tendsto (hsfg.hasSum.tendsto_sum_nat.pow 2) ?_
    refine Filter.Eventually.of_forall fun N ↦ ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g).trans ?_
    exact mul_le_mul
      ((hf2 ▸ ha).sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _))
      (hsg2.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hsq_le : ∀ i : ι,
      ‖J (v i)‖ ^ 2 ≤ (∑' n, ‖a n‖) * ∑' n, ‖a n‖ * ‖u n (v i)‖ ^ 2 := fun i ↦ by
    have hpow : ‖J (v i)‖ ^ 2 ≤ (∑' n, ‖a n‖ * ‖u n (v i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm_le i) 2
    exact hpow.trans (hcs i)
  have hterm2_sum : ∀ i : ι, Summable (fun n ↦ ‖a n‖ * ‖u n (v i)‖ ^ 2) := fun i ↦ by
    refine ha.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun n ↦ ?_
    calc
      ‖a n‖ * ‖u n (v i)‖ ^ 2 ≤ ‖a n‖ * 1 ^ 2 := by gcongr; exact huv_le n i
      _ = ‖a n‖ := by ring
  have hbes_bound : ∀ n : ℕ, ∑ i ∈ s, ‖u n (v i)‖ ^ 2 ≤ 1 := fun n ↦ by
    let w := (InnerProductSpace.toDual 𝕜 H₁).symm (u n)
    have hbes : ∑ i ∈ s, ‖u n (v i)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      calc
        ∑ i ∈ s, ‖u n (v i)‖ ^ 2 = ∑ i ∈ s, ‖⟪v i, w⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (E := H₁) (x := v i) (y := u n),
            norm_inner_symm]
        _ ≤ ‖w‖ ^ 2 := hv.sum_inner_products_le w
    have hw : ‖w‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hu n
    exact hbes.trans (by simpa using pow_le_pow_left₀ (norm_nonneg w) hw 2)
  have hsum_lhs : Summable fun n : ℕ ↦ ‖a n‖ * ∑ i ∈ s, ‖u n (v i)‖ ^ 2 := by
    refine ha.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun n ↦ ?_
    calc
      ‖a n‖ * ∑ i ∈ s, ‖u n (v i)‖ ^ 2 ≤ ‖a n‖ * 1 := by gcongr; exact hbes_bound n
      _ = ‖a n‖ := mul_one _
  calc
    ∑ i ∈ s, ‖J (v i)‖ ^ 2
        ≤ ∑ i ∈ s, (∑' n, ‖a n‖) * ∑' n, ‖a n‖ * ‖u n (v i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hsq_le i
    _ = (∑' n, ‖a n‖) * ∑ i ∈ s, ∑' n, ‖a n‖ * ‖u n (v i)‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (∑' n, ‖a n‖) * ∑' n, ∑ i ∈ s, ‖a n‖ * ‖u n (v i)‖ ^ 2 := by
          congr 1
          rw [Summable.tsum_finsetSum fun i _ ↦ hterm2_sum i]
    _ = (∑' n, ‖a n‖) * ∑' n, ‖a n‖ * ∑ i ∈ s, ‖u n (v i)‖ ^ 2 := by
          congr 1
          congr 1
          ext n
          rw [Finset.mul_sum]
    _ ≤ (∑' n, ‖a n‖) * ∑' n, ‖a n‖ := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun n ↦ ?_) hsum_lhs ha)
            (tsum_nonneg fun _ ↦ norm_nonneg _)
          calc
            ‖a n‖ * ∑ i ∈ s, ‖u n (v i)‖ ^ 2 ≤ ‖a n‖ * 1 := by gcongr; exact hbes_bound n
            _ = ‖a n‖ := mul_one _
    _ = (∑' n, ‖a n‖) ^ 2 := by ring

/-- Continuous linear injection `h₁.LocalCompletion →L[ℝ] StrongDual ℝ N` sending `z` to the
continuous linear functional `x ↦ ⟪z, h₁.toLocalCompletion x⟫_ℝ`. -/
noncomputable def localCompletionToStrongDual {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N]
    (h₁ : Seminorm ℝ N) (hh₁_cont : Continuous h₁) (hh₁ : h₁.IsHilbert) :
    h₁.LocalCompletion →L[ℝ] StrongDual ℝ N :=
  let _ : InnerProductSpace ℝ h₁.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hh₁
  let f : h₁.LocalCompletion →L[ℝ] StrongDual ℝ h₁.LocalCompletion :=
    (InnerProductSpace.toDual ℝ h₁.LocalCompletion).toLinearIsometry.toContinuousLinearMap
  let π : N →L[ℝ] h₁.LocalCompletion :=
    ⟨h₁.toLocalCompletion, h₁.continuous_toLocalCompletion hh₁_cont⟩
  (ContinuousLinearMap.precomp ℝ π).comp f

/-- Evaluation of `PaperLib.localCompletionToStrongDual` at `x : N`. -/
@[simp]
theorem localCompletionToStrongDual_apply {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N]
    (h₁ : Seminorm ℝ N) (hh₁_cont : Continuous h₁) (hh₁ : h₁.IsHilbert)
    (z : h₁.LocalCompletion) (x : N) :
    let _ : InnerProductSpace ℝ h₁.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hh₁
    localCompletionToStrongDual h₁ hh₁_cont hh₁ z x = ⟪z, h₁.toLocalCompletion x⟫_ℝ := by
  simp only [localCompletionToStrongDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_mk',
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    InnerProductSpace.toDual_apply_apply]

/-- The continuous linear map `PaperLib.localCompletionToStrongDual` is injective. -/
theorem localCompletionToStrongDual_injective {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N]
    (h₁ : Seminorm ℝ N) (hh₁_cont : Continuous h₁) (hh₁ : h₁.IsHilbert) :
    Function.Injective (localCompletionToStrongDual h₁ hh₁_cont hh₁) := by
  let _ : InnerProductSpace ℝ h₁.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hh₁
  intro z₁ z₂ hz
  have h_eq : ∀ w : h₁.LocalCompletion, ⟪z₁, w⟫_ℝ = ⟪z₂, w⟫_ℝ := fun w ↦ by
    have hcl : IsClosed {w : h₁.LocalCompletion | ⟪z₁, w⟫_ℝ = ⟪z₂, w⟫_ℝ} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    have hdense_eq : ∀ a : N, ⟪z₁, h₁.toLocalCompletion a⟫_ℝ = ⟪z₂, h₁.toLocalCompletion a⟫_ℝ :=
      fun a ↦ by
        have ha := DFunLike.congr_fun hz a
        simpa only [localCompletionToStrongDual_apply] using ha
    exact h₁.localCompletionInduction w hcl hdense_eq
  have hself : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_left, h_eq (z₁ - z₂), sub_self]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hself

end LocalSeparabilityAndDuality

section NonVacuityChecks

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ p : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)), Continuous p ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2), ‖innerSL ℝ x y‖ ≤ p x * p y :=
  let _ : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  ⟨inferInstance, exists_seminorm_bound_bilinear (innerSL ℝ)⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ p₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)), Continuous p₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
        normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) ((t • ContinuousLinearMap.id ℝ _) x) ≤ p₁ x :=
  let _ : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  ⟨inferInstance, IsFrechetSpace.exists_seminorm_le_of_continuousOn_isCompact
    (S := fun t : ℝ ↦ t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    isCompact_Icc (fun _ ↦ by fun_prop) continuous_norm⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    let _ : IsSchwartzSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      let _ : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.of_finiteDimensional
      IsNuclearSpace.toIsSchwartzSpace
    TopologicalSpace.SeparableSpace (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).LocalCompletion :=
  let _ : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.of_finiteDimensional
  let _ : IsSchwartzSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.toIsSchwartzSpace
  ⟨inferInstance, IsSchwartzSpace.separableSpace_localCompletion continuous_norm⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ (h₀ h₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : Continuous h₀) (_ : Continuous h₁)
      (_ : normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) ≤ h₀) (hh01 : h₀ ≤ h₁),
      h₀.IsHilbert ∧ h₁.IsHilbert ∧
      Seminorm.localLinkingOfLe hh01 ∈
        TauCeti.nuclearOperators ℝ h₁.LocalCompletion h₀.LocalCompletion ∧
      TopologicalSpace.SeparableSpace h₁.LocalCompletion :=
  let _ : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.of_finiteDimensional
  ⟨inferInstance, IsNuclearSpace.exists_hilbert_nuclear_pair continuous_norm⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    Summable (fun i : Fin 2 ↦
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2) :=
  ⟨inferInstance, summable_norm_sq_of_mem_nuclearOperators
    (TauCeti.id_mem_nuclearOperators_euclideanSpace_fin_two ℝ).right
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    Function.Injective (localCompletionToStrongDual
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) continuous_norm
      (fun x y ↦ parallelogram_law_with_norm_mul ℝ x y)) :=
  ⟨inferInstance, localCompletionToStrongDual_injective
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) continuous_norm
    (fun x y ↦ parallelogram_law_with_norm_mul ℝ x y)⟩

end NonVacuityChecks

end PaperLib

end


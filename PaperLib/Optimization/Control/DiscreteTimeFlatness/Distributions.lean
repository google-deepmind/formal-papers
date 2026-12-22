module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Pi

/-!
# Projectable Distributions and Discrete-Time Flatness Sequences

Foundational definitions and basic properties for constant-rank smooth distributions on normed
spaces, projectable vector fields and distributions under smooth state-transition maps
`f : ℝ^n × ℝ^m → ℝ^n`, largest projectable subdistributions, and the iterative geometric
distribution sequence `(E_k, D_k, Δ_k)` used to test forward-flatness of nonlinear discrete-time
control systems.

All results are proved under standard Lean axioms.

## Main declarations

- `Dynamics.DiscreteTime.IsSmoothDistributionOn`: smooth constant-rank distribution on an open set.
- `Dynamics.DiscreteTime.ProjectableVectorFieldOn`: smooth vector field projectable under `f`.
- `Dynamics.DiscreteTime.ProjectableDistributionOn`: smooth distribution spanned by projectable
  vector fields.
- `Dynamics.DiscreteTime.IsLargestProjectableSubdistOn`: maximal projectable subdistribution of
  an ambient distribution, with `IsLargestProjectableSubdistOn.mem_of_projectable`.
- `Dynamics.DiscreteTime.AlgorithmStep`: bundled sequence data `(E_k, D_k, Δ_k)` and ranks.
- `Dynamics.DiscreteTime.AlgorithmSequenceOn`: validity predicate for the forward-flatness
  distribution sequence, together with `AlgorithmSequenceOn.isSmoothDistributionOn_E`,
  `AlgorithmSequenceOn.E_mono`, `AlgorithmSequenceOn.Δ_mono`, `AlgorithmSequenceOn.dimE_mono`,
  `AlgorithmSequenceOn.dimE_le_add`, and `AlgorithmSequenceOn.dimE_le_of_stop`.

## References

* Johannes Schrotshamer, Bernd Kolar, Markus Schöberl, *Testing Backward-Flatness of Nonlinear
  Discrete-Time Systems*, arXiv:2602.08385 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics.DiscreteTime

open Filter Function Set Topology
open scoped ContDiff

/-- Globally framed smooth rank-`d` distribution `D` on an open set `U`, spanned by `d` pointwise
linearly independent smooth vector fields on `U`. -/
def IsSmoothDistributionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (D : E → Submodule ℝ E) (d : ℕ) : Prop :=
  IsOpen U ∧
    ∃ v : Fin d → E → E, (∀ i, ContDiffOn ℝ ∞ (v i) U) ∧
      ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
        D p = Submodule.span ℝ (Set.range (fun i ↦ v i p))

theorem isSmoothDistributionOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (D : E → Submodule ℝ E) (d : ℕ) :
    IsSmoothDistributionOn U D d ↔
      IsOpen U ∧
        ∃ v : Fin d → E → E, (∀ i, ContDiffOn ℝ ∞ (v i) U) ∧
          ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
            D p = Submodule.span ℝ (Set.range (fun i ↦ v i p)) :=
  Iff.rfl

/-- At every point `p ∈ U`, the fiber `D p` of a smooth rank-`d` distribution has dimension `d`. -/
theorem IsSmoothDistributionOn.finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {D : E → Submodule ℝ E} {d : ℕ}
    (hD : IsSmoothDistributionOn U D d) {p : E} (hp : p ∈ U) :
    Module.finrank ℝ (D p) = d := by
  obtain ⟨_, v, _, hv⟩ := hD
  obtain ⟨hli, hspan⟩ := hv p hp
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Smooth vector field `v` on `U ⊆ ℝ^n × ℝ^m` that is projectable under `f` onto a smooth
vector field `w = f_*(v)` on `V ⊆ ℝ^n`. -/
def ProjectableVectorFieldOn {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (v : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  ContDiffOn ℝ ∞ v U ∧
    ∃ w : (Fin n → ℝ) → (Fin n → ℝ), ContDiffOn ℝ ∞ w V ∧
      ∀ p ∈ U, f p.1 p.2 ∈ V ∧ fderiv ℝ f.uncurry p (v p) = w (f p.1 p.2)

theorem projectableVectorFieldOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (v : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) :
    ProjectableVectorFieldOn U V f v ↔
      ContDiffOn ℝ ∞ v U ∧
        ∃ w : (Fin n → ℝ) → (Fin n → ℝ), ContDiffOn ℝ ∞ w V ∧
          ∀ p ∈ U, f p.1 p.2 ∈ V ∧ fderiv ℝ f.uncurry p (v p) = w (f p.1 p.2) :=
  Iff.rfl

/-- Smooth rank-`d` distribution `D` on `U` admitting a basis of vector fields projectable under
`f` into `V`. -/
def ProjectableDistributionOn {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) : Prop :=
  IsOpen U ∧ IsOpen V ∧
    ∃ v : Fin d → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ),
      (∀ i, ProjectableVectorFieldOn U V f (v i)) ∧
      ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
        D p = Submodule.span ℝ (Set.range (fun i ↦ v i p))

theorem projectableDistributionOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) :
    ProjectableDistributionOn U V f D d ↔
      IsOpen U ∧ IsOpen V ∧
        ∃ v : Fin d → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ),
          (∀ i, ProjectableVectorFieldOn U V f (v i)) ∧
          ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
            D p = Submodule.span ℝ (Set.range (fun i ↦ v i p)) :=
  Iff.rfl

/-- Every projectable distribution on `(U, V)` is a smooth constant-rank distribution on `U`. -/
theorem ProjectableDistributionOn.isSmoothDistributionOn {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))}
    {d : ℕ} (hD : ProjectableDistributionOn U V f D d) :
    IsSmoothDistributionOn U D d := by
  obtain ⟨hU, _, v, hv_proj, hv_span⟩ := hD
  exact ⟨hU, v, fun i ↦ (hv_proj i).1, hv_span⟩

/-- `D` is the largest projectable subdistribution of `E` on `(U, V)` with respect to `f`. -/
def IsLargestProjectableSubdistOn {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (E D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) : Prop :=
  ProjectableDistributionOn U V f D d ∧
    (∀ p ∈ U, D p ≤ E p) ∧
    ∀ (U' : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V' : Set (Fin n → ℝ))
      (D' : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
      (d' : ℕ),
      U' ⊆ U → IsOpen U' → V' ⊆ V → IsOpen V' →
      ProjectableDistributionOn U' V' f D' d' →
      (∀ p ∈ U', D' p ≤ E p) →
      ∀ p ∈ U', D' p ≤ D p

theorem isLargestProjectableSubdistOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (E D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) :
    IsLargestProjectableSubdistOn U V f E D d ↔
      ProjectableDistributionOn U V f D d ∧
        (∀ p ∈ U, D p ≤ E p) ∧
        ∀ (U' : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V' : Set (Fin n → ℝ))
          (D' : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
          (d' : ℕ),
          U' ⊆ U → IsOpen U' → V' ⊆ V → IsOpen V' →
          ProjectableDistributionOn U' V' f D' d' →
          (∀ p ∈ U', D' p ≤ E p) →
          ∀ p ∈ U', D' p ≤ D p :=
  Iff.rfl

/-- Any projectable subdistribution `D' ≤ E` on `(U, V)` is contained fiberwise in the largest
projectable subdistribution `D`. -/
theorem IsLargestProjectableSubdistOn.le_of_projectable {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {E D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))}
    {d : ℕ} (h : IsLargestProjectableSubdistOn U V f E D d)
    {D' : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))}
    {d' : ℕ} (hD' : ProjectableDistributionOn U V f D' d')
    (hsub : ∀ p ∈ U, D' p ≤ E p) {p : (Fin n → ℝ) × (Fin m → ℝ)} (hp : p ∈ U) :
    D' p ≤ D p :=
  h.2.2 U V D' d' Subset.rfl hD'.1 Subset.rfl hD'.2.1 hD' hsub p hp

/-- Sequence of distributions `(E_k, D_k, Δ_k)` and ranks generated by the forward-flatness
test. -/
@[ext]
structure AlgorithmStep (n m : ℕ) where
  /-- Ambient distributions `E_k` on state-input space. -/
  E : ℕ → (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))
  /-- Largest projectable subdistributions `D_k ⊆ E_k`. -/
  D : ℕ → (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))
  /-- Pushforward distributions `Δ_k = f_*(D_{k-1})` on `ℝ^n` for `k ≥ 1` (`Δ 0` is unused by
  `AlgorithmSequenceOn`). -/
  Δ : ℕ → (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ)
  /-- Rank of `E_k`. -/
  dimE : ℕ → ℕ
  /-- Rank of `D_k`. -/
  dimD : ℕ → ℕ
  /-- Rank of `Δ_k` for `k ≥ 1` (`dimΔ 0` is unused by `AlgorithmSequenceOn`). -/
  dimΔ : ℕ → ℕ

/-- Validity of the forward-flatness distribution sequence `seq` on open sets `(U, V)` for `f`:
`E_0 = span {∂_{u^1}, …, ∂_{u^m}}`, `D_k` is the largest projectable subdistribution of `E_k`,
`Δ_{k+1} = f_*(D_k)` has rank `dimΔ (k + 1)`, and `E_{k+1} = π_*⁻¹(Δ_{k+1})` has rank
`dimΔ (k + 1) + m`. The index-`0` fields `seq.Δ 0` and `seq.dimΔ 0` are unconstrained by this
1-indexed pushforward recursion. -/
def AlgorithmSequenceOn {n m : ℕ} (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (seq : AlgorithmStep n m) : Prop :=
  IsOpen U ∧ IsOpen V ∧ (∀ p ∈ U, f p.1 p.2 ∈ V ∧ p.1 ∈ V) ∧
    seq.dimE 0 = m ∧
    (∀ p ∈ U, seq.E 0 p =
      Submodule.span ℝ (Set.range (fun j : Fin m ↦ ((0 : Fin n → ℝ), Pi.single j 1)))) ∧
    ∀ k : ℕ,
      IsLargestProjectableSubdistOn U V f (seq.E k) (seq.D k) (seq.dimD k) ∧
      IsSmoothDistributionOn V (seq.Δ (k + 1)) (seq.dimΔ (k + 1)) ∧
      (∀ p ∈ U, seq.Δ (k + 1) (f p.1 p.2) =
        Submodule.map (fderiv ℝ f.uncurry p : _ →ₗ[ℝ] _) (seq.D k p)) ∧
      seq.dimE (k + 1) = seq.dimΔ (k + 1) + m ∧
      (∀ p ∈ U, seq.E (k + 1) p =
        Submodule.comap (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ) : _ →ₗ[ℝ] _)
          (seq.Δ (k + 1) p.1))

theorem algorithmSequenceOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (seq : AlgorithmStep n m) :
    AlgorithmSequenceOn U V f seq ↔
      IsOpen U ∧ IsOpen V ∧ (∀ p ∈ U, f p.1 p.2 ∈ V ∧ p.1 ∈ V) ∧
        seq.dimE 0 = m ∧
        (∀ p ∈ U, seq.E 0 p =
          Submodule.span ℝ (Set.range (fun j : Fin m ↦ ((0 : Fin n → ℝ), Pi.single j 1)))) ∧
        ∀ k : ℕ,
          IsLargestProjectableSubdistOn U V f (seq.E k) (seq.D k) (seq.dimD k) ∧
          IsSmoothDistributionOn V (seq.Δ (k + 1)) (seq.dimΔ (k + 1)) ∧
          (∀ p ∈ U, seq.Δ (k + 1) (f p.1 p.2) =
            Submodule.map (fderiv ℝ f.uncurry p : _ →ₗ[ℝ] _) (seq.D k p)) ∧
          seq.dimE (k + 1) = seq.dimΔ (k + 1) + m ∧
          (∀ p ∈ U, seq.E (k + 1) p =
            Submodule.comap (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ) : _ →ₗ[ℝ] _)
              (seq.Δ (k + 1) p.1)) :=
  Iff.rfl

/-- Every distribution `seq.E k` in an `AlgorithmSequenceOn` is a smooth distribution of rank
`seq.dimE k` on `U`. -/
theorem AlgorithmSequenceOn.isSmoothDistributionOn_E {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq) (k : ℕ) :
    IsSmoothDistributionOn U (seq.E k) (seq.dimE k) := by
  obtain ⟨hU, _, hUV, hdim0, hE0, hstep⟩ := hseq
  cases k with
  | zero =>
    rw [hdim0]
    refine ⟨hU, fun j _ ↦ ((0 : Fin n → ℝ), Pi.single j 1), fun _ ↦ contDiffOn_const, ?_⟩
    intro p hp
    refine ⟨?_, hE0 p hp⟩
    have hli := Pi.linearIndependent_single_one (Fin m) ℝ
    refine hli.map' (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)) ?_
    ext p
    simp
  | succ k =>
    obtain ⟨_, ⟨_, w, hw_diff, hw_span⟩, _, hdimE, hE⟩ := hstep k
    rw [hdimE]
    let v : Fin (seq.dimΔ (k + 1) + m) →
        (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) :=
      Fin.addCases (fun i p ↦ (w i p.1, 0)) (fun j _ ↦ (0, Pi.single j 1))
    refine ⟨hU, v, fun idx ↦ ?_, fun p hp ↦ ?_⟩
    · refine Fin.addCases (motive := fun idx ↦ ContDiffOn ℝ ∞ (v idx) U)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simpa [v] using (hw_diff i |>.comp contDiffOn_fst fun q hq ↦ (hUV q hq).2).prodMk
          (contDiffOn_const (c := (0 : Fin m → ℝ)))
      · simpa [v] using contDiffOn_const (c := ((0 : Fin n → ℝ), Pi.single j 1))
    · obtain ⟨hw_li, hw_eq⟩ := hw_span p.1 (hUV p hp).2
      have hli : LinearIndependent ℝ (fun idx ↦ v idx p) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc_fst : ∑ i : Fin (seq.dimΔ (k + 1)), c (Fin.castAdd m i) • w i p.1 = 0 := by
          ext r
          have h := congrFun (congrArg Prod.fst hc) r
          simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.fst_sum] using h
        have hc_snd : ∑ j : Fin m, c (Fin.natAdd (seq.dimΔ (k + 1)) j) • Pi.single j (1 : ℝ) =
            0 := by
          ext r
          have h := congrFun (congrArg Prod.snd hc) r
          simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.snd_sum] using h
        have hcf := Fintype.linearIndependent_iff.mp hw_li _ hc_fst
        have hcs := Fintype.linearIndependent_iff.mp
          (Pi.linearIndependent_single_one (Fin m) ℝ) _ hc_snd
        intro idx
        refine Fin.addCases (fun i ↦ hcf i) (fun j ↦ hcs j) idx
      refine ⟨hli, ?_⟩
      rw [hE p hp, hw_eq]
      apply le_antisymm
      · rintro ⟨dx, du⟩ hmem
        simp only [Submodule.mem_comap] at hmem
        change dx ∈ Submodule.span ℝ (Set.range (fun i ↦ w i p.1)) at hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
        have hdu : ∑ j : Fin m, ((Pi.basisFun ℝ (Fin m)).repr du) j • Pi.single j (1 : ℝ) = du := by
          simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin m)).sum_repr du
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨Fin.addCases c (fun j ↦ ((Pi.basisFun ℝ (Fin m)).repr du) j), ?_⟩
        ext1
        · ext r
          have h := congrFun hc r
          simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.fst_sum] using h
        · ext r
          have h := congrFun hdu r
          simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.snd_sum] using h
      · rw [Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · simp only [v, Fin.addCases_left]
          exact Submodule.subset_span ⟨i, rfl⟩
        · simp [v, Fin.addCases_right]

private theorem eventually_linearIndependent_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {b : Fin d → E → E} {p₀ : E}
    (hb_cont : ∀ i, ContinuousAt (b i) p₀)
    (hb_li : LinearIndependent ℝ (fun i ↦ b i p₀)) :
    ∀ᶠ p in 𝓝 p₀, LinearIndependent ℝ (fun i ↦ b i p) := by
  let proj (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i
  let T : E → (Fin d → ℝ) →L[ℝ] E := fun p ↦ ∑ i : Fin d, (proj i).smulRight (b i p)
  have hT_apply : ∀ (p : E) (c : Fin d → ℝ), T p c = ∑ i : Fin d, c i • b i p := fun p c ↦
    by simp [T, proj]
  have hT_cont : ContinuousAt T p₀ := by
    have hsum : ∀ s : Finset (Fin d),
        ContinuousAt (fun p ↦ ∑ i ∈ s, (proj i).smulRight (b i p)) p₀ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons a s ha ih =>
        have h1 : ContinuousAt (fun p ↦ (proj a).smulRight (b a p)) p₀ :=
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Fin d → ℝ) E
            (proj a)).continuous.continuousAt.comp (hb_cont a)
        have heq : (fun p ↦ ∑ i ∈ s.cons a ha, (proj i).smulRight (b i p)) =
            (fun p ↦ (proj a).smulRight (b a p)) +
              (fun p ↦ ∑ i ∈ s, (proj i).smulRight (b i p)) :=
          funext fun p ↦ Finset.sum_cons ha
        rw [heq]
        exact h1.add ih
    exact hsum Finset.univ
  have hT_inj : Function.Injective (T p₀ : (Fin d → ℝ) →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hT_apply] at hc
    ext i
    exact Fintype.linearIndependent_iff.mp hb_li c hc i
  obtain ⟨L_lin, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective
    (T p₀ : (Fin d → ℝ) →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hT_inj)
  let L : E →L[ℝ] (Fin d → ℝ) := L_lin.toContinuousLinearMap
  let M : E → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun p ↦ L.comp (T p)
  have hM_cont : ContinuousAt M p₀ :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℝ) E (Fin d → ℝ) L).continuous.continuousAt.comp
      hT_cont
  have hM0 : M p₀ = (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
    ext c i
    exact congrFun (LinearMap.congr_fun hL_inv c) i
  have hnhds : { f' : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) |
      ∃ e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
        (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = f' } ∈ 𝓝 (M p₀) := by
    rw [hM0]
    exact (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).nhds
  filter_upwards [hM_cont.preimage_mem_nhds hnhds] with p ⟨e, he⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hMc : M p c = 0 := by
    change L (T p c) = 0
    rw [hT_apply, hc, map_zero]
  have hec : e c = 0 := by
    change (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) c = 0
    rw [he]
    exact hMc
  have hc0 : c = 0 := e.injective (by rw [hec, map_zero])
  intro i
  exact congrFun hc0 i

/-- Any smooth projectable vector field `v` on open `(U', V') ⊆ (U, V)` taking values in `E`
belongs pointwise to the largest projectable subdistribution `D` of `E`. -/
theorem IsLargestProjectableSubdistOn.mem_of_projectable {n m : ℕ}
    {U U' : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V V' : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {E D : (Fin n → ℝ) × (Fin m → ℝ) →
      Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))}
    {d : ℕ} (hlargest : IsLargestProjectableSubdistOn U V f E D d)
    (hU'sub : U' ⊆ U) (hU'open : IsOpen U') (hV'sub : V' ⊆ V) (hV'open : IsOpen V')
    {v : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (hv_proj : ProjectableVectorFieldOn U' V' f v)
    (hv_mem : ∀ p ∈ U', v p ∈ E p)
    {p₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hp₀ : p₀ ∈ U') :
    v p₀ ∈ D p₀ := by
  by_contra hnot
  obtain ⟨⟨_, _, b, hb_proj, hb_span⟩, hD_sub_E, hmax⟩ := hlargest
  let b' : Fin (d + 1) → (Fin n → ℝ) × (Fin m → ℝ) →
      (Fin n → ℝ) × (Fin m → ℝ) := Fin.snoc b v
  have hb'_li0 : LinearIndependent ℝ (fun i ↦ b' i p₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlast : c (Fin.last d) = 0 := by
      by_contra hne
      have hsum : (∑ i : Fin d, c i.castSucc • b i p₀) + c (Fin.last d) • v p₀ = 0 := by
        simpa [b', Fin.sum_univ_castSucc] using hc
      have hv_eq :
          v p₀ = -(c (Fin.last d))⁻¹ • ∑ i : Fin d, c i.castSucc • b i p₀ := by
        have h1 : c (Fin.last d) • v p₀ = -∑ i : Fin d, c i.castSucc • b i p₀ :=
          eq_neg_of_add_eq_zero_right hsum
        rw [← inv_smul_smul₀ hne (v p₀), h1, smul_neg, neg_smul]
      have hmemD : v p₀ ∈ D p₀ := by
        rw [hv_eq, (hb_span p₀ (hU'sub hp₀)).2]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact hnot hmemD
    have hsum0 : ∑ i : Fin d, c i.castSucc • b i p₀ = 0 := by
      have h1 : (∑ i : Fin d, c i.castSucc • b i p₀) + c (Fin.last d) • v p₀ = 0 := by
        simpa [b', Fin.sum_univ_castSucc] using hc
      simpa [hlast] using h1
    have hcast := Fintype.linearIndependent_iff.mp (hb_span p₀ (hU'sub hp₀)).1
      (fun i ↦ c i.castSucc) hsum0
    intro i
    exact Fin.lastCases hlast hcast i
  have hb'_cont : ∀ i, ContinuousAt (b' i) p₀ := fun i ↦
    Fin.lastCases
      (by simpa [b'] using hv_proj.1.continuousOn.continuousAt (hU'open.mem_nhds hp₀))
      (fun j ↦ by
        simpa [b'] using ((hb_proj j).1.mono hU'sub).continuousOn.continuousAt
          (hU'open.mem_nhds hp₀)) i
  have hli_ev := eventually_linearIndependent_of_continuousAt hb'_cont hb'_li0
  obtain ⟨U'', hU''_sub, hU''_open, hp₀_U''⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU'open.mem_nhds hp₀) hli_ev)
  let D' : (Fin n → ℝ) × (Fin m → ℝ) →
      Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun p ↦ Submodule.span ℝ (Set.range (fun i ↦ b' i p))
  have hD'_proj : ProjectableDistributionOn U'' V' f D' (d + 1) := by
    refine ⟨hU''_open, hV'open, b', fun i ↦ ?_, fun p hp ↦ ⟨(hU''_sub hp).2, rfl⟩⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · obtain ⟨hv_cd, wv, hwv_cd, hwv_eq⟩ := hv_proj
      simpa [b'] using show ProjectableVectorFieldOn U'' V' f v from
        ⟨hv_cd.mono (fun p hp ↦ (hU''_sub hp).1), wv, hwv_cd,
          fun p hp ↦ hwv_eq p (hU''_sub hp).1⟩
    · obtain ⟨hb_cd, wb, hwb_cd, hwb_eq⟩ := hb_proj j
      simpa [b'] using show ProjectableVectorFieldOn U'' V' f (b j) from
        ⟨hb_cd.mono (fun p hp ↦ hU'sub (hU''_sub hp).1), wb, hwb_cd.mono hV'sub,
          fun p hp ↦ ⟨(hv_proj.2.choose_spec.2 p (hU''_sub hp).1).1,
            (hwb_eq p (hU'sub (hU''_sub hp).1)).2⟩⟩
  have hD'_sub : ∀ p ∈ U'', D' p ≤ E p := fun p hp ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [b'] using hv_mem p (hU''_sub hp).1
    · have hmemD : b j p ∈ D p := by
        rw [(hb_span p (hU'sub (hU''_sub hp).1)).2]
        exact Submodule.subset_span ⟨j, rfl⟩
      simpa [b'] using hD_sub_E p (hU'sub (hU''_sub hp).1) hmemD
  have hle := hmax U'' V' D' (d + 1) (fun p hp ↦ hU'sub (hU''_sub hp).1) hU''_open
    hV'sub hV'open hD'_proj hD'_sub p₀ hp₀_U''
  exact hnot (hle (Submodule.subset_span ⟨Fin.last d, by simp [b']⟩))

private theorem algorithmSequenceOn_mono_step {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z)
    (hseq : AlgorithmSequenceOn U V f seq) {k : ℕ}
    (hE : ∀ p ∈ U, seq.E k p ≤ seq.E (k + 1) p) :
    (∀ p ∈ U, seq.D k p ≤ seq.D (k + 1) p) ∧
    (∀ z ∈ V, seq.Δ (k + 1) z ≤ seq.Δ (k + 2) z) ∧
    (∀ p ∈ U, seq.E (k + 1) p ≤ seq.E (k + 2) p) := by
  have hUV := hseq.2.2.1
  have hk := hseq.2.2.2.2.2 k
  have hk1 := hseq.2.2.2.2.2 (k + 1)
  have hD : ∀ p ∈ U, seq.D k p ≤ seq.D (k + 1) p := fun p hp ↦
    hk1.1.le_of_projectable hk.1.1 (fun q hq ↦ (hk.1.2.1 q hq).trans (hE q hq)) hp
  have hΔ : ∀ z ∈ V, seq.Δ (k + 1) z ≤ seq.Δ (k + 2) z := fun z hz ↦ by
    obtain ⟨p, hp, rfl⟩ := hVf z hz
    rw [hk.2.2.1 p hp, hk1.2.2.1 p hp]
    exact Submodule.map_mono (hD p hp)
  have hE1 : ∀ p ∈ U, seq.E (k + 1) p ≤ seq.E (k + 2) p := fun p hp ↦ by
    rw [hk.2.2.2.2 p hp, hk1.2.2.2.2 p hp]
    exact Submodule.comap_mono (hΔ p.1 (hUV p hp).2)
  exact ⟨hD, hΔ, hE1⟩

/-- The ambient distributions `seq.E k` of a valid forward-flatness sequence are nested:
`seq.E k p ≤ seq.E (k + 1) p` for all `k` and `p ∈ U`. -/
theorem AlgorithmSequenceOn.E_mono {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z) (k : ℕ) :
    ∀ p ∈ U, seq.E k p ≤ seq.E (k + 1) p := by
  induction k with
  | zero =>
    intro p hp
    rw [hseq.2.2.2.2.1 p hp, (hseq.2.2.2.2.2 0).2.2.2.2 p hp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (0 : Fin n → ℝ) ∈ seq.Δ 1 p.1
    exact Submodule.zero_mem _
  | succ k ih =>
    exact (algorithmSequenceOn_mono_step hVf hseq ih).2.2

/-- The pushforward distributions `seq.Δ (k + 1)` of a valid forward-flatness sequence are nested:
`seq.Δ (k + 1) z ≤ seq.Δ (k + 2) z` for all `k` and `z ∈ V`. -/
theorem AlgorithmSequenceOn.Δ_mono {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z) (k : ℕ) :
    ∀ z ∈ V, seq.Δ (k + 1) z ≤ seq.Δ (k + 2) z :=
  (algorithmSequenceOn_mono_step hVf hseq (hseq.E_mono hVf k)).2.1

/-- The rank sequence `seq.dimE` of a valid forward-flatness sequence on a nonempty domain `U` is
monotone nondecreasing. -/
theorem AlgorithmSequenceOn.dimE_mono {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq)
    {p₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hp₀ : p₀ ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z) :
    Monotone seq.dimE :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [← (hseq.isSmoothDistributionOn_E k).finrank_eq hp₀,
      ← (hseq.isSmoothDistributionOn_E (k + 1)).finrank_eq hp₀]
    exact Submodule.finrank_mono (hseq.E_mono hVf k p₀ hp₀)

/-- Every rank `seq.dimE k` of a valid forward-flatness sequence on a nonempty domain `U` is
bounded above by `n + m`. -/
theorem AlgorithmSequenceOn.dimE_le_add {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq)
    {p₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hp₀ : p₀ ∈ U) (k : ℕ) :
    seq.dimE k ≤ n + m := by
  rw [← (hseq.isSmoothDistributionOn_E k).finrank_eq hp₀]
  have hle := Submodule.finrank_le (seq.E k p₀)
  simpa [Module.finrank_prod, Module.finrank_fin_fun] using hle

private theorem algorithmSequenceOn_dimE_step_eq {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    {p₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hp₀ : p₀ ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z)
    (hseq : AlgorithmSequenceOn U V f seq) {k : ℕ}
    (heq : seq.dimE (k + 1) = seq.dimE k) :
    seq.dimE (k + 2) = seq.dimE (k + 1) := by
  have hE_eq : ∀ p ∈ U, seq.E (k + 1) p = seq.E k p := fun p hp ↦ by
    have hle := hseq.E_mono hVf k p hp
    have hfr : Module.finrank ℝ (seq.E k p) = Module.finrank ℝ (seq.E (k + 1) p) := by
      rw [(hseq.isSmoothDistributionOn_E k).finrank_eq hp,
        (hseq.isSmoothDistributionOn_E (k + 1)).finrank_eq hp, heq]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  have hD_eq : ∀ p ∈ U, seq.D (k + 1) p = seq.D k p := fun p hp ↦ by
    have hk := hseq.2.2.2.2.2 k
    have hk1 := hseq.2.2.2.2.2 (k + 1)
    apply le_antisymm
    · exact hk.1.le_of_projectable hk1.1.1
        (fun q hq ↦ (hk1.1.2.1 q hq).trans (hE_eq q hq).le) hp
    · exact (algorithmSequenceOn_mono_step hVf hseq (hseq.E_mono hVf k)).1 p hp
  have hΔ_eq : ∀ z ∈ V, seq.Δ (k + 2) z = seq.Δ (k + 1) z := fun z hz ↦ by
    obtain ⟨p, hp, rfl⟩ := hVf z hz
    rw [(hseq.2.2.2.2.2 (k + 1)).2.2.1 p hp, (hseq.2.2.2.2.2 k).2.2.1 p hp, hD_eq p hp]
  have hE2 : seq.E (k + 2) p₀ = seq.E (k + 1) p₀ := by
    rw [(hseq.2.2.2.2.2 (k + 1)).2.2.2.2 p₀ hp₀, (hseq.2.2.2.2.2 k).2.2.2.2 p₀ hp₀,
      hΔ_eq p₀.1 (hseq.2.2.1 p₀ hp₀).2]
  rw [← (hseq.isSmoothDistributionOn_E (k + 2)).finrank_eq hp₀,
    ← (hseq.isSmoothDistributionOn_E (k + 1)).finrank_eq hp₀, hE2]

/-- Once the rank sequence stabilizes (`seq.dimE kbar = seq.dimE (kbar - 1)` for `kbar ≥ 1`),
every `seq.dimE k` is bounded above by `seq.dimE (kbar - 1)`. -/
theorem AlgorithmSequenceOn.dimE_le_of_stop {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hseq : AlgorithmSequenceOn U V f seq)
    {p₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hp₀ : p₀ ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z) {kbar : ℕ} (hkbar : 1 ≤ kbar)
    (hstop : seq.dimE kbar = seq.dimE (kbar - 1)) (k : ℕ) :
    seq.dimE k ≤ seq.dimE (kbar - 1) := by
  have hmono := hseq.dimE_mono hp₀ hVf
  have hconst : ∀ j : ℕ, seq.dimE (kbar - 1 + j) = seq.dimE (kbar - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      cases j with
      | zero =>
        have hk : kbar - 1 + 1 = kbar := by omega
        rwa [hk]
      | succ j =>
        have hstep : seq.dimE (kbar - 1 + j + 1) = seq.dimE (kbar - 1 + j) := by
          have h0 : seq.dimE (kbar - 1 + j) = seq.dimE (kbar - 1) :=
            le_antisymm (ih ▸ hmono (by omega)) (hmono (by omega))
          rw [show kbar - 1 + j + 1 = kbar - 1 + (j + 1) by omega, ih, h0]
        have h2 := algorithmSequenceOn_dimE_step_eq hp₀ hVf hseq hstep
        have heq1 : kbar - 1 + (j + 2) = kbar - 1 + j + 2 := by omega
        have heq2 : kbar - 1 + j + 1 = kbar - 1 + (j + 1) := by omega
        rw [heq1, h2, heq2, ih]
  by_cases hle : k ≤ kbar - 1
  · exact hmono hle
  · have hk : k = kbar - 1 + (k - (kbar - 1)) := by omega
    rw [hk, hconst (k - (kbar - 1))]

end Dynamics.DiscreteTime

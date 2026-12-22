/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Non-Strict Neumann Counting, Convex Rellich Compactness, and Pólya's Conjecture

Layer 3 infrastructure extending `PaperLib.Analysis.Spectral.NeumannSpectrum`:

1. **Non-strict Neumann eigenvalue counting function (`TauCeti.PDE.neumannCountingLe`)**:
   defines `N^{N,\le}_\Omega(\lambda) = \#\{k \in \mathbb{N} : \mu_k(\Omega) \le \lambda\}`, proves
   finiteness, monotonicity, comparison with the strict counting function `neumannCounting`, the
   threshold equivalence `neumannEigenvalue Ω k ≤ lam ↔ k + 1 ≤ neumannCountingLe Ω lam`, the
   finite-volume `λ ≥ 0` lower bound `1 ≤ neumannCountingLe Ω lam`, the finite-dimensional test
   subspace bound `neumannCountingLe_ge_of_finrank`, and the general counting-to-eigenvalue
   inversion theorems (`neumannEigenvalue_le_of_countingLe_lower_bound`,
   `neumannCountingLe_linear_lower_bound_iff`).
2. **Rellich–Kondrachov compactness on bounded convex open sets (`1 ≤ n`)**:
   proves `TauCeti.PDE.isCompactOperator_valueL_of_convex` by combining quantitative convex
   Lipschitz regularity (`Convex.exists_isLipschitzDomainWith_image_of_isBounded`) with
   `TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith` via an orthogonal splitting
   linear isometry equivalence `EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ)`.
3. **Pólya's Conjecture for the Neumann Laplacian (canonical open conjecture)**:
   defines the (under standard Lean axioms) predicates `TauCeti.PDE.SatisfiesPolyaNeumann` and
   `TauCeti.PDE.PolyaNeumannConjecture`, their `_def`/`_iff` APIs, the two-dimensional
   counting and eigenvalue equivalence (`satisfiesPolyaNeumann_two_iff`,
   `satisfiesPolyaNeumann_two_iff_eigenvalue`), conditional eigenvalue upper bounds, and
   domain-authentic `[Nontrivial]` witnesses on the planar unit ball.

## Main declarations

* `TauCeti.PDE.neumannCountingLe`, `TauCeti.PDE.neumannCountingLe_def`,
  `TauCeti.PDE.finite_setOf_neumannEigenvalue_le`,
  `TauCeti.PDE.neumannCounting_le_neumannCountingLe`, `TauCeti.PDE.neumannCountingLe_mono`,
  `TauCeti.PDE.neumannEigenvalue_le_iff`, `TauCeti.PDE.one_le_neumannCountingLe_of_nonneg`,
  `TauCeti.PDE.neumannCountingLe_ge_of_finrank`,
  `TauCeti.PDE.neumannEigenvalue_le_of_countingLe_lower_bound`,
  `TauCeti.PDE.neumannCountingLe_linear_lower_bound_iff`.
* `TauCeti.PDE.isCompactOperator_valueL_of_convex`.
* `TauCeti.PDE.SatisfiesPolyaNeumann`, `TauCeti.PDE.PolyaNeumannConjecture`,
  `TauCeti.PDE.satisfiesPolyaNeumann_def`, `TauCeti.PDE.satisfiesPolyaNeumann_iff`,
  `TauCeti.PDE.polyaNeumannConjecture_def`, `TauCeti.PDE.polyaNeumannConjecture_iff`,
  `TauCeti.PDE.satisfiesPolyaNeumann_two_iff`,
  `TauCeti.PDE.satisfiesPolyaNeumann_two_iff_eigenvalue`,
  `TauCeti.PDE.neumannEigenvalue_le_of_polyaNeumannConjecture`.
* Witnesses: `TauCeti.PDE.isCompactOperator_valueL_ball`,
  `TauCeti.PDE.one_le_neumannCountingLe_unitBall_zero`,
  `TauCeti.PDE.neumannCounting_unitBall_zero`,
  `TauCeti.PDE.satisfiesPolyaNeumann_bot`.

## References

* N. Filonov, *On the P\'olya conjecture for the Neumann problem in planar convex domains*,
  arXiv:2309.01432 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Non-Strict Neumann Eigenvalue Counting Function -/

section NonStrictCounting

variable {n : ℕ}

/-- The non-strict variational Neumann eigenvalue counting function
`N^{N,\le}_Ω(λ) = #{k ∈ ℕ | μ_k(Ω) ≤ λ}`. -/
def neumannCountingLe (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) : ℕ :=
  ({k : ℕ | neumannEigenvalue Ω k ≤ lam}).ncard

/-- Definitional unfolding of `neumannCountingLe`. -/
theorem neumannCountingLe_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    neumannCountingLe Ω lam = ({k : ℕ | neumannEigenvalue Ω k ≤ lam}).ncard :=
  rfl

/-- Only finitely many Neumann eigenvalues lie at or below any threshold `λ`. -/
theorem finite_setOf_neumannEigenvalue_le (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    {k : ℕ | neumannEigenvalue Ω k ≤ lam}.Finite :=
  (finite_setOf_neumannEigenvalue_lt hn hne hK (lam + 1)).subset fun _ hk ↦
    lt_of_le_of_lt hk (lt_add_one lam)

/-- Monotone downward-closed finite subsets of `ℕ` are initial segments `Set.Iio N`. -/
private theorem setOf_le_eq_Iio_ncard {μ : ℕ → ℝ} {lam : ℝ} (hmono : Monotone μ)
    (hfin : {k : ℕ | μ k ≤ lam}.Finite) :
    {k : ℕ | μ k ≤ lam} = Set.Iio ({k : ℕ | μ k ≤ lam}.ncard) := by
  set S : Set ℕ := {k : ℕ | μ k ≤ lam}
  set N : ℕ := S.ncard
  have hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S := fun hab hb ↦ (hmono hab).trans hb
  have hmem_iff : ∀ k : ℕ, k ∈ S ↔ k < N := by
    intro k
    constructor
    · intro hk
      have hsub : Set.Iic k ⊆ S := fun j hj ↦ hdown hj hk
      have hcard := Set.ncard_le_ncard hsub hfin
      have hIic : (Set.Iic k).ncard = k + 1 := by
        rw [← Finset.coe_Iic k, Set.ncard_coe_finset, Nat.card_Iic]
      omega
    · intro hk
      by_contra hnot
      have hsub : S ⊆ Set.Iio k := fun j hj ↦ by
        by_contra hjk
        exact hnot (hdown (not_lt.mp hjk) hj)
      have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio k)
      have hIio : (Set.Iio k).ncard = k := by
        rw [← Finset.coe_range k, Set.ncard_coe_finset, Finset.card_range]
      omega
  ext k
  exact hmem_iff k

/-- Comparison between the strict and non-strict Neumann counting functions:
`N^N_Ω(λ) ≤ N^{N,\le}_Ω(λ)`. -/
theorem neumannCounting_le_neumannCountingLe (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    neumannCounting Ω lam ≤ neumannCountingLe Ω lam := by
  rw [neumannCounting_eq_ncard hn hne hK lam, neumannCountingLe_def]
  exact Set.ncard_le_ncard (fun _ (hk : neumannEigenvalue Ω _ < lam) ↦ hk.le)
    (finite_setOf_neumannEigenvalue_le hn hne hK lam)

/-- Monotonicity of the non-strict Neumann counting function in the spectral threshold `λ`. -/
theorem neumannCountingLe_mono (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    neumannCountingLe Ω lam₁ ≤ neumannCountingLe Ω lam₂ := by
  rw [neumannCountingLe_def, neumannCountingLe_def]
  exact Set.ncard_le_ncard (fun _ hk ↦ le_trans hk h)
    (finite_setOf_neumannEigenvalue_le hn hne hK lam₂)

/-- Equivalence `μ_k(Ω) ≤ λ ↔ k + 1 ≤ N^{N,\le}_Ω(λ)`. -/
theorem neumannEigenvalue_le_iff (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (k : ℕ) (lam : ℝ) :
    neumannEigenvalue Ω k ≤ lam ↔ k + 1 ≤ neumannCountingLe Ω lam := by
  rw [neumannCountingLe_def]
  set N : ℕ := ({j : ℕ | neumannEigenvalue Ω j ≤ lam}).ncard
  have hIio : {j : ℕ | neumannEigenvalue Ω j ≤ lam} = Set.Iio N :=
    setOf_le_eq_Iio_ncard (monotone_neumannEigenvalue hn hne hK)
      (finite_setOf_neumannEigenvalue_le hn hne hK lam)
  change k ∈ {j : ℕ | neumannEigenvalue Ω j ≤ lam} ↔ k + 1 ≤ N
  rw [hIio, Set.mem_Iio]
  omega

/-- On a nonempty finite-volume domain with compact `W^{1,2} ↪ L²` embedding,
`1 ≤ N^{N,\le}_Ω(λ)` for every `λ ≥ 0`. -/
theorem one_le_neumannCountingLe_of_nonneg (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    1 ≤ neumannCountingLe Ω lam := by
  rw [← neumannEigenvalue_le_iff hn hne hK 0 lam, neumannEigenvalue_zero_eq_zero hne hfin]
  exact hlam

/-- Variational lower bound for `neumannCountingLe` from a finite-dimensional test subspace on
which `‖∇u‖² ≤ λ ‖u‖²`. -/
theorem neumannCountingLe_ge_of_finrank (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} {W : Submodule ℝ (W1p volume Ω 2)} [Module.Finite ℝ W]
    (hW : ∀ u ∈ W, u ≠ 0 → ‖W1p.gradient u‖ ^ 2 ≤ lam * ‖W1p.value u‖ ^ 2) :
    Module.finrank ℝ W ≤ neumannCountingLe Ω lam := by
  by_cases h0 : Module.finrank ℝ W = 0
  · simp [h0]
  have hdim : Module.finrank ℝ W = (Module.finrank ℝ W - 1) + 1 := by omega
  have hle := neumannEigenvalue_le_of_finrank hdim hW
  rw [neumannEigenvalue_le_iff hn hne hK] at hle
  omega

/-- Counting-to-eigenvalue inversion: a power-law lower bound `c λ^α ≤ N^{N,\le}_Ω(λ)` for all
`λ ≥ 0` implies `μ_l(Ω) ≤ (l / c)^{1/α}` for every `l ∈ ℕ`. -/
theorem neumannEigenvalue_le_of_countingLe_lower_bound (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → c * lam ^ α ≤ (neumannCountingLe Ω lam : ℝ)) :
    ∀ l : ℕ, neumannEigenvalue Ω l ≤ ((l : ℝ) / c) ^ (1 / α) := by
  intro l
  set lam₀ : ℝ := ((l : ℝ) / c) ^ (1 / α)
  have hlam₀_nn : 0 ≤ lam₀ := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg l) hc.le) _
  have hlam₀_pow : c * lam₀ ^ α = (l : ℝ) := by
    have hpow : lam₀ ^ α = (l : ℝ) / c := by
      dsimp only [lam₀]
      rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg l) hc.le), one_div_mul_cancel hα.ne',
        Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ hc.ne']
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_pow : lam₀ ^ α < (lam₀ + ε) ^ α :=
    Real.rpow_lt_rpow hlam₀_nn (lt_add_of_pos_right lam₀ hε) hα
  have hlt_card : (l : ℝ) < (neumannCountingLe Ω (lam₀ + ε) : ℝ) := by
    calc (l : ℝ) = c * lam₀ ^ α := hlam₀_pow.symm
      _ < c * (lam₀ + ε) ^ α := mul_lt_mul_of_pos_left hlt_pow hc
      _ ≤ (neumannCountingLe Ω (lam₀ + ε) : ℝ) := hbd (lam₀ + ε) (by linarith)
  have hnat : l + 1 ≤ neumannCountingLe Ω (lam₀ + ε) := Nat.cast_lt.mp hlt_card
  exact (neumannEigenvalue_le_iff hn hne hK l (lam₀ + ε)).mpr hnat

/-- Equivalence between linear lower bounds on `neumannCountingLe` and linear upper bounds on
`neumannEigenvalue`: for `c > 0`,
`(∀ λ ≥ 0, c λ ≤ N^{N,\le}_Ω(λ)) ↔ (∀ l, μ_l(Ω) ≤ l / c)`. -/
theorem neumannCountingLe_linear_lower_bound_iff (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {c : ℝ} (hc : 0 < c) :
    (∀ lam : ℝ, 0 ≤ lam → c * lam ≤ (neumannCountingLe Ω lam : ℝ)) ↔
      (∀ l : ℕ, neumannEigenvalue Ω l ≤ (l : ℝ) / c) := by
  constructor
  · intro hbd l
    have h := neumannEigenvalue_le_of_countingLe_lower_bound hn hne hK hc one_pos
      (fun lam hlam ↦ by simpa only [Real.rpow_one] using hbd lam hlam) l
    simpa only [div_one, Real.rpow_one] using h
  · intro heig lam hlam
    set l : ℕ := Nat.floor (c * lam)
    have hfl : (l : ℝ) ≤ c * lam := Nat.floor_le (mul_nonneg hc.le hlam)
    have hdiv : (l : ℝ) / c ≤ lam := (div_le_iff₀ hc).mpr (by linarith)
    have hle : neumannEigenvalue Ω l ≤ lam := (heig l).trans hdiv
    have hcard : l + 1 ≤ neumannCountingLe Ω lam :=
      (neumannEigenvalue_le_iff hn hne hK l lam).mp hle
    have hlt : c * lam < (l : ℝ) + 1 := Nat.lt_floor_add_one (c * lam)
    have hcast : ((l + 1 : ℕ) : ℝ) ≤ (neumannCountingLe Ω lam : ℝ) := by exact_mod_cast hcard
    push_cast at hcast
    linarith

end NonStrictCounting

/-! ### Section 2: Rellich–Kondrachov Compactness on Bounded Convex Open Sets -/

section ConvexRellich

/-- **Rellich–Kondrachov compactness on bounded convex open sets**: for `1 ≤ n`, every bounded
convex open set `Ω ⊆ ℝ^n` has a compact Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_valueL_of_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  let ν : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let E := (ℝ ∙ ν)ᗮ
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (ℝ ∙ ν).orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm
        (LinearIsometryEquiv.refl ℝ E))
  let g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) := e.toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × E)) :=
    ⟨g '' (Ω : Set (EuclideanSpace ℝ (Fin n))), g.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hLD⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded hconv Ω.isOpen hb g
  have hK' : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω') (p := 2)) :=
    W1p.isCompactOperator_value_of_isLipschitzDomainWith hLD (g.lipschitzWith.isBounded_image hb)
  have hΩ'Ω : (Ω' : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    g.toEquiv.image_eq_preimage_symm _
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) :=
    (e.injective.preimage_image _).symm
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hΩΩ'] at h1
  let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL g.symm hΩ'Ω
  let pushLpL : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  have hfac : W1p.value (mu := volume) (Omega := Ω) (p := 2) =
      pushLpL.comp ((W1p.value (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
    ext1 u
    refine Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae g.symm hΩ'Ω u)]
      with x h1 h2
    change W1p.value u x = (Lp.compMeasurePreserving e hmp (W1p.value (pullL u)) : _ → ℝ) x
    rw [h1, Function.comp_apply, h2]
    change W1p.value u x = W1p.value u (g.symm (g x))
    rw [g.symm_apply_apply]
  rw [hfac]
  exact (hK'.comp_clm pullL).clm_comp pushLpL

end ConvexRellich

/-! ### Section 3: Pólya's Conjecture for the Neumann Laplacian -/

section PolyaConjecture

/-- Object-wise Pólya inequality for the Neumann Laplacian on an open subset `Ω ⊆ ℝ^d`:
for all `λ ≥ 0`, `N^{N,\le}_Ω(λ) ≥ L_{0, d} |Ω| λ^{d/2}`. -/
def SatisfiesPolyaNeumann {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
      lam ^ ((d : ℝ) / 2) ≤ (neumannCountingLe Ω lam : ℝ)

/-- Definitional unfolding of `SatisfiesPolyaNeumann`. -/
theorem satisfiesPolyaNeumann_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann Ω =
      (∀ lam : ℝ, 0 ≤ lam →
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2) ≤ (neumannCountingLe Ω lam : ℝ)) :=
  rfl

@[simp, grind =]
theorem satisfiesPolyaNeumann_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ lam : ℝ, 0 ≤ lam →
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2) ≤ (neumannCountingLe Ω lam : ℝ) :=
  Iff.rfl

/-- **Pólya's Conjecture for the Neumann Laplacian** in dimension `d`: every nonempty bounded open
set `Ω ⊆ ℝ^d` with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)` satisfies `SatisfiesPolyaNeumann Ω`. -/
def PolyaNeumannConjecture (d : ℕ) : Prop :=
  ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) →
    SatisfiesPolyaNeumann Ω

/-- Definitional unfolding of `PolyaNeumannConjecture`. -/
theorem polyaNeumannConjecture_def (d : ℕ) :
    PolyaNeumannConjecture d =
      (∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) →
        SatisfiesPolyaNeumann Ω) :=
  rfl

@[simp, grind =]
theorem polyaNeumannConjecture_iff (d : ℕ) :
    PolyaNeumannConjecture d ↔
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) →
        SatisfiesPolyaNeumann Ω :=
  Iff.rfl

/-- Planar specialization (`d = 2`) of `SatisfiesPolyaNeumann`:
`SatisfiesPolyaNeumann Ω ↔ ∀ λ ≥ 0, |Ω| λ / (4π) ≤ N^{N,\le}_Ω(λ)`. -/
theorem satisfiesPolyaNeumann_two_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ lam : ℝ, 0 ≤ lam →
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam / (4 * Real.pi) ≤
          (neumannCountingLe Ω lam : ℝ) := by
  rw [satisfiesPolyaNeumann_iff]
  refine forall₂_congr fun lam _ ↦ ?_
  rw [semiclassicalConst_zero_two, Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_one]
  ring_nf

/-- **Planar Pólya eigenvalue equivalence**: on a nonempty bounded open planar domain `Ω ⊆ ℝ²`
with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)`, `SatisfiesPolyaNeumann Ω` holds if and only if
`μ_l(Ω) ≤ 4π l / |Ω|` for every `l ∈ ℕ`. -/
theorem satisfiesPolyaNeumann_two_iff_eigenvalue {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ l : ℕ, neumannEigenvalue Ω l ≤
        4 * Real.pi * (l : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  set c : ℝ := V / (4 * Real.pi)
  have hc_pos : 0 < c := div_pos hV_pos (by positivity)
  rw [satisfiesPolyaNeumann_two_iff]
  have hlin : (∀ lam : ℝ, 0 ≤ lam → V * lam / (4 * Real.pi) ≤ (neumannCountingLe Ω lam : ℝ)) ↔
      (∀ lam : ℝ, 0 ≤ lam → c * lam ≤ (neumannCountingLe Ω lam : ℝ)) := by
    refine forall₂_congr fun lam _ ↦ ?_
    simp only [c, div_mul_eq_mul_div]
  rw [hlin, neumannCountingLe_linear_lower_bound_iff (by omega) hne hK hc_pos]
  refine forall_congr' fun l ↦ ?_
  have heq : (l : ℝ) / c = 4 * Real.pi * (l : ℝ) / V := by
    dsimp only [c]
    field_simp [hV_pos.ne', Real.pi_pos.ne']
  rw [heq]

/-- Conditional planar eigenvalue bound under `PolyaNeumannConjecture 2`: every nonempty bounded
open planar domain with compact `W^{1,2} ↪ L²` satisfies `μ_l(Ω) ≤ 4π l / |Ω|`. -/
theorem neumannEigenvalue_le_of_polyaNeumannConjecture (hP : PolyaNeumannConjecture 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (l : ℕ) :
    neumannEigenvalue Ω l ≤
      4 * Real.pi * (l : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  (satisfiesPolyaNeumann_two_iff_eigenvalue hne hb hK).mp (hP Ω hne hb hK) l

end PolyaConjecture

/-! ### Section 4: Domain-Authentic Witnesses -/

section Witnesses

/-- Positive witness: every open Euclidean ball in `ℝ^n` (`1 ≤ n`) has compact Sobolev embedding
`W^{1,2}(B(x₀, R)) ↪ L²(B(x₀, R))`. -/
theorem isCompactOperator_valueL_ball {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsCompactOperator (W1p.value (mu := volume)
      (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := 2)) :=
  isCompactOperator_valueL_of_convex hn (convex_ball x₀ R) isBounded_ball

/-- Active domain-authentic `[Nontrivial]` witness: on the planar unit ball `B(0, 1) ⊆ ℝ²`,
`N^{N,\le}_{B(0,1)}(0) ≥ 1`. -/
theorem one_le_neumannCountingLe_unitBall_zero :
    1 ≤ neumannCountingLe
      (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))
      0 :=
  one_le_neumannCountingLe_of_nonneg (by omega) ⟨0, mem_ball_self one_pos⟩
    isBounded_ball.measure_lt_top (isCompactOperator_valueL_ball (by omega) 0 1) le_rfl

/-- Strict-vs-nonstrict separation on the planar unit ball: `N^N_{B(0,1)}(0) = 0`, whereas
`N^{N,\le}_{B(0,1)}(0) ≥ 1`. -/
theorem neumannCounting_unitBall_zero :
    neumannCounting
      (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))
      0 = 0 := by
  have hne : ((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, mem_ball_self one_pos⟩
  have hK := isCompactOperator_valueL_ball (by omega : 1 ≤ 2) (0 : EuclideanSpace ℝ (Fin 2)) 1
  rw [neumannCounting_eq_ncard (by omega) hne hK 0]
  have h0 : {k : ℕ | neumannEigenvalue
      (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))
      k < 0} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact neumannEigenvalue_nonneg _ k
  rw [h0, Set.ncard_empty]

/-- Boundary witness: the empty open set trivially satisfies `SatisfiesPolyaNeumann`. -/
theorem satisfiesPolyaNeumann_bot {d : ℕ} :
    SatisfiesPolyaNeumann (⊥ : Opens (EuclideanSpace ℝ (Fin d))) := by
  intro lam _
  have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = 0 := by simp [Measure.real]
  rw [hv0, mul_zero, zero_mul]
  exact Nat.cast_nonneg _

end Witnesses

end TauCeti.PDE

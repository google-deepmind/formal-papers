/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.AbelianBuser
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Random Abelian Cayley Graphs: Character Spectral Gap, Irreducibility, and Alon–Roichman Bounds

Spectral gap, connectivity, and high-probability expansion theory for random symmetric Cayley
graphs on finite abelian groups (Alon–Roichman / Hermon–Olesker-Taylor):

1. **Abelian Cayley random-walk transition matrix**: `ProbabilityTheory.cayleyWalkMatrix S`
   defines $P_S(x, y) = |S|^{-1} \mathbf{1}_{y - x \in S}$ with symmetry, row-stochasticity,
   symmetric support, uniform reversibility/stationarity, and Markov kernel `cayleyWalkKernel`.
2. **Character-spectrum Poincaré inequality and irreducibility**: `ProbabilityTheory.cayleyCharGap`
   expresses $\gamma_S(\chi) = 1 - |S|^{-1} \sum_{s \in S} \mathrm{Re}\,\chi(s)$, yields the exact
   $\ell^2$-Poincaré inequality and variational kernel spectral-gap bound, and forces
   `AddSubgroup.closure (S : Set G) = ⊤` and `(cayleyWalkMatrix S).IsIrreducible` via Pontryagin
   duality on $G / \langle S \rangle$.
3. **Universal roots-of-unity MGF bound**: for $m \ge 2$ and $t \ge 0$,
   $m^{-1} \sum_{k=0}^{m-1} e^{t \cos(2\pi k / m)} \le e^t (1 + e^{-t/32}) / 2$, lifting to any
   nontrivial character $\chi \in \widehat{G} \setminus \{1\}$.
4. **Chernoff union bound and good random abelian Cayley generators**: explicit constants
   `randomCayleyRho a`, `randomCayleyEta a` ($a > 1$), single-character Chernoff bound,
   Pontryagin-dual union bound, collision/zero exclusion, deterministic consequences of
   `IsGoodRandomCayleyTuple a z` on `symmGenFinset z`, and the combined high-probability theorem.
5. **Concrete nontrivial witness on `ZMod 5`**: `cayleyWalkMatrix_zmod5_witness` for $S = \{1, 4\}$.

## Main declarations

- **Abelian Cayley walk matrix**: `ProbabilityTheory.cayleyWalkMatrix`,
  `ProbabilityTheory.cayleyWalkMatrix_def`, `ProbabilityTheory.cayleyWalkMatrix_apply`,
  `ProbabilityTheory.isSymm_cayleyWalkMatrix`,
  `ProbabilityTheory.isStochasticMatrix_cayleyWalkMatrix`,
  `ProbabilityTheory.isStationaryMeasure_uniform_cayleyWalkMatrix`,
  `ProbabilityTheory.isReversibleMeasure_uniform_cayleyWalkMatrix`,
  `ProbabilityTheory.hasSymmSupport_cayleyWalkMatrix`, `ProbabilityTheory.cayleyWalkKernel`,
  `ProbabilityTheory.cayleyWalkKernel_apply_singleton`.
- **Character gap, Poincaré inequality, and irreducibility**: `ProbabilityTheory.cayleyCharGap`,
  `ProbabilityTheory.cayleyCharGap_def`, `ProbabilityTheory.cayleyCharGap_one`,
  `ProbabilityTheory.cayleyCharGap_eq_inv_card_mul_addCayleyCharEig`,
  `ProbabilityTheory.cayleyCharGap_nonneg`,
  `ProbabilityTheory.cayleyWalkMatrix_poincare_of_forall_cayleyCharGap_ge`,
  `ProbabilityTheory.le_spectralGap_cayleyWalkKernel_of_forall_cayleyCharGap_ge`,
  `ProbabilityTheory.addSubgroup_closure_eq_top_of_forall_char_sum_lt`,
  `ProbabilityTheory.isIrreducible_cayleyWalkMatrix_of_forall_char_sum_lt`.
- **Roots-of-unity and character MGF bounds**:
  `ProbabilityTheory.avg_exp_mul_cos_rootsOfUnity_le`,
  `ProbabilityTheory.avg_exp_mul_char_re_le`.
- **Chernoff + union bound and random abelian Cayley theorem**:
  `ProbabilityTheory.symmGenFinset`, `ProbabilityTheory.symmGenFinset_def`,
  `ProbabilityTheory.mem_symmGenFinset`, `ProbabilityTheory.randomCayleyRho`,
  `ProbabilityTheory.randomCayleyRho_def`, `ProbabilityTheory.randomCayleyRho_bounds`,
  `ProbabilityTheory.two_mul_randomCayleyRho_rpow_lt_one`,
  `ProbabilityTheory.randomCayleyEta`, `ProbabilityTheory.randomCayleyEta_def`,
  `ProbabilityTheory.randomCayleyEta_pos`,
  `ProbabilityTheory.card_filter_char_sum_gt_div_le`,
  `ProbabilityTheory.card_filter_exists_char_sum_gt_div_le`,
  `ProbabilityTheory.IsGoodRandomCayleyTuple`,
  `ProbabilityTheory.isGoodRandomCayleyTuple_def`,
  `ProbabilityTheory.isGoodRandomCayleyTuple_iff`,
  `ProbabilityTheory.card_filter_bad_collision_or_zero_div_le`,
  `ProbabilityTheory.IsGoodRandomCayleyTuple.symm_symmGenFinset`,
  `ProbabilityTheory.IsGoodRandomCayleyTuple.card_symmGenFinset_bounds`,
  `ProbabilityTheory.IsGoodRandomCayleyTuple.isIrreducible_cayleyWalkMatrix`,
  `ProbabilityTheory.IsGoodRandomCayleyTuple.half_randomCayleyEta_le_cayleyCharGap`,
  `ProbabilityTheory.card_filter_not_isGoodRandomCayleyTuple_div_le`.
- **Concrete `[Nontrivial]` witness on `ZMod 5`**:
  `ProbabilityTheory.cayleyWalkMatrix_zmod5_witness`.

## References

* Justin Salez, *Cutoff for non-negatively curved Markov chains*, arXiv:2102.05597 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators Matrix NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Simple random walk transition matrix on a finite abelian Cayley graph -/

section CayleyWalkMatrix

variable {G : Type*} [AddCommGroup G]

/-- Simple random walk transition matrix $P_S(x, y) = |S|^{-1} \mathbf{1}_{y - x \in S}$ on a
finite abelian group $G$ with generating finset $S$. -/
noncomputable def cayleyWalkMatrix [DecidableEq G] (S : Finset G) : Matrix G G ℝ :=
  fun x y ↦ if y - x ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Definitional unfolding of `ProbabilityTheory.cayleyWalkMatrix`. -/
lemma cayleyWalkMatrix_def [DecidableEq G] (S : Finset G) :
    cayleyWalkMatrix S = fun x y ↦ if y - x ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.cayleyWalkMatrix`. -/
@[simp, grind =]
lemma cayleyWalkMatrix_apply [DecidableEq G] (S : Finset G) (x y : G) :
    cayleyWalkMatrix S x y = if y - x ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Entrywise nonnegativity of `ProbabilityTheory.cayleyWalkMatrix`. -/
lemma cayleyWalkMatrix_nonneg [DecidableEq G] (S : Finset G) (x y : G) :
    0 ≤ cayleyWalkMatrix S x y := by
  rw [cayleyWalkMatrix_apply]; split_ifs <;> positivity

/-- For a symmetric finset `S` (`∀ s ∈ S, -s ∈ S`), `cayleyWalkMatrix S` is symmetric. -/
theorem isSymm_cayleyWalkMatrix [DecidableEq G] {S : Finset G} (hSsymm : ∀ s ∈ S, -s ∈ S) :
    (cayleyWalkMatrix S).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, cayleyWalkMatrix_apply]
  have hiff : x - y ∈ S ↔ y - x ∈ S :=
    ⟨fun h ↦ by simpa [neg_sub] using hSsymm (x - y) h,
     fun h ↦ by simpa [neg_sub] using hSsymm (y - x) h⟩
  simp [hiff]

/-- For a symmetric finset `S`, `cayleyWalkMatrix S` has symmetric strict-positivity support. -/
theorem hasSymmSupport_cayleyWalkMatrix [DecidableEq G] {S : Finset G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) (x y : G) :
    0 < cayleyWalkMatrix S x y ↔ 0 < cayleyWalkMatrix S y x := by
  have hsymm := congrFun (congrFun (isSymm_cayleyWalkMatrix hSsymm) y) x
  simp only [Matrix.transpose_apply] at hsymm; rw [hsymm]

/-- Every row of `cayleyWalkMatrix S` sums to `1` when `S` is nonempty. -/
theorem sum_cayleyWalkMatrix_row [Fintype G] [DecidableEq G] {S : Finset G} (hSne : S.Nonempty)
    (x : G) : ∑ y : G, cayleyWalkMatrix S x y = 1 := by
  simp only [cayleyWalkMatrix_apply]
  have hsub : (∑ y : G, if y - x ∈ S then (S.card : ℝ)⁻¹ else 0) =
      ∑ s : G, if s ∈ S then (S.card : ℝ)⁻¹ else 0 :=
    Equiv.sum_comp (Equiv.subRight x) (fun s ↦ if s ∈ S then (S.card : ℝ)⁻¹ else 0)
  rw [hsub, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')

/-- For a nonempty finset `S`, `cayleyWalkMatrix S` is row-stochastic. -/
theorem isStochasticMatrix_cayleyWalkMatrix [Fintype G] [DecidableEq G] {S : Finset G}
    (hSne : S.Nonempty) : IsStochasticMatrix (cayleyWalkMatrix S) :=
  ⟨cayleyWalkMatrix_nonneg S, sum_cayleyWalkMatrix_row hSne⟩

/-- For a symmetric finset `S`, the uniform distribution on `G` satisfies detailed balance for
`cayleyWalkMatrix S`. -/
theorem isReversibleMeasure_uniform_cayleyWalkMatrix [Fintype G] [DecidableEq G] {S : Finset G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) :
    IsReversibleMeasure (cayleyWalkMatrix S) (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) := fun x y ↦ by
  have hsymm := congrFun (congrFun (isSymm_cayleyWalkMatrix hSsymm) y) x
  simp only [Matrix.transpose_apply] at hsymm; rw [hsymm]

/-- For a symmetric nonempty finset `S`, the uniform distribution on `G` is stationary for
`cayleyWalkMatrix S`. -/
theorem isStationaryMeasure_uniform_cayleyWalkMatrix [Fintype G] [DecidableEq G] {S : Finset G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty) :
    IsStationaryMeasure (cayleyWalkMatrix S) (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) :=
  (isReversibleMeasure_uniform_cayleyWalkMatrix hSsymm).isStationaryMeasure
    (isStochasticMatrix_cayleyWalkMatrix hSne)

/-- Nonnegative-real row-stochastic matrix associated with `cayleyWalkMatrix S`. -/
noncomputable def cayleyWalkRowStochastic [Fintype G] [DecidableEq G] {S : Finset G}
    (hSne : S.Nonempty) : Matrix.rowStochastic ℝ≥0 G :=
  ⟨Matrix.of fun x y ↦ (⟨cayleyWalkMatrix S x y, cayleyWalkMatrix_nonneg S x y⟩ : ℝ≥0), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ bot_le, fun x ↦ NNReal.coe_injective ?_⟩
    simp only [NNReal.coe_sum, NNReal.coe_one]
    exact sum_cayleyWalkMatrix_row hSne x⟩

/-- Markov transition kernel of the simple random walk on the abelian Cayley graph of `S`, built
via `Matrix.rowStochastic.toKernel`. -/
noncomputable def cayleyWalkKernel [Fintype G] [DecidableEq G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {S : Finset G} (hSne : S.Nonempty) : Kernel G G :=
  Matrix.rowStochastic.toKernel (cayleyWalkRowStochastic hSne)

instance isMarkovKernel_cayleyWalkKernel [Fintype G] [DecidableEq G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {S : Finset G} (hSne : S.Nonempty) :
    IsMarkovKernel (cayleyWalkKernel hSne) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Singleton transition mass of `ProbabilityTheory.cayleyWalkKernel`. -/
@[simp, grind =]
lemma cayleyWalkKernel_apply_singleton [Fintype G] [DecidableEq G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {S : Finset G} (hSne : S.Nonempty) (x y : G) :
    (cayleyWalkKernel hSne x).real {y} = cayleyWalkMatrix S x y := by
  rw [cayleyWalkKernel, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal]
  rfl

end CayleyWalkMatrix

/-! ### 2. Character spectral gap, Poincaré inequality, and irreducibility -/

section CharacterSpectrumAndPoincare

variable {G : Type*} [AddCommGroup G]

/-- Normalized character spectral gap
$\gamma_S(\chi) = 1 - |S|^{-1} \sum_{s \in S} \mathrm{Re}\,\chi(s)$ for a circle-valued
character $\chi \in \widehat{G}$. -/
noncomputable def cayleyCharGap (S : Finset G) (χ : AddChar G Circle) : ℝ :=
  1 - (S.card : ℝ)⁻¹ * ∑ s ∈ S, ((χ s : ℂ).re)

/-- Definitional unfolding of `ProbabilityTheory.cayleyCharGap`. -/
lemma cayleyCharGap_def (S : Finset G) (χ : AddChar G Circle) :
    cayleyCharGap S χ = 1 - (S.card : ℝ)⁻¹ * ∑ s ∈ S, ((χ s : ℂ).re) := rfl

/-- The trivial character has normalized character gap `0` for any nonempty `S`. -/
@[simp, grind =]
lemma cayleyCharGap_one {S : Finset G} (hSne : S.Nonempty) :
    cayleyCharGap S (1 : AddChar G Circle) = 0 := by
  rw [cayleyCharGap_def]
  have hsum : ∑ s ∈ S, (((1 : AddChar G Circle) s : ℂ).re) = (S.card : ℝ) := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne'), sub_self]

/-- Nonnegativity of `ProbabilityTheory.cayleyCharGap` for any nonempty `S`. -/
theorem cayleyCharGap_nonneg {S : Finset G} (hSne : S.Nonempty) (χ : AddChar G Circle) :
    0 ≤ cayleyCharGap S χ := by
  rw [cayleyCharGap_def]
  have hle : ∑ s ∈ S, ((χ s : ℂ).re) ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun s _ ↦ by simpa using Complex.re_le_norm (χ s : ℂ)).trans_eq (by simp)
  have hinv : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ((χ s : ℂ).re) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne'))
  linarith

private noncomputable def unitAddCircleToCircleAddChar (φ : G →+ UnitAddCircle) :
    AddChar G Circle where
  toFun x := AddCircle.toCircle (φ x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddCircle.toCircle_add]

private lemma unitAddCircleToCircleAddChar_ne_one {φ : G →+ UnitAddCircle} (hφ : φ ≠ 0) :
    unitAddCircleToCircleAddChar φ ≠ 1 := fun h1 ↦ hφ <| AddMonoidHom.ext fun x ↦
  AddCircle.injective_toCircle one_ne_zero <| by
    simpa [unitAddCircleToCircleAddChar] using congrArg (fun ψ : AddChar G Circle ↦ ψ x) h1

/-- Relation between `ProbabilityTheory.cayleyCharGap` and the combinatorial Laplacian character
eigenvalue `SimpleGraph.addCayleyCharEig` whenever `χ x = AddCircle.toCircle (φ x)`. -/
theorem cayleyCharGap_eq_inv_card_mul_addCayleyCharEig [Fintype G] {S : Finset G}
    (hSne : S.Nonempty) (χ : AddChar G Circle) (φ : G →+ UnitAddCircle)
    (hχ : ∀ x, χ x = AddCircle.toCircle (φ x)) :
    cayleyCharGap S χ = (S.card : ℝ)⁻¹ * SimpleGraph.addCayleyCharEig (S : Set G) φ := by
  classical
  rw [cayleyCharGap_def, SimpleGraph.addCayleyCharEig_def,
    show (S : Set G).toFinset = S by ext x; simp, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')]
  congr 2
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hχ s]

/-- Exact $\ell^2$-Poincaré inequality for `cayleyWalkMatrix S` from a uniform lower bound on
`cayleyCharGap S χ` over all nontrivial characters `χ ≠ 1`. -/
theorem cayleyWalkMatrix_poincare_of_forall_cayleyCharGap_ge [Fintype G] [DecidableEq G]
    {S : Finset G} (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty) {γ : ℝ}
    (hγ : ∀ χ : AddChar G Circle, χ ≠ 1 → γ ≤ cayleyCharGap S χ) (f : G → ℝ) :
    γ * ((Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, (f x - (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y) ^ 2) ≤
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 := by
  classical
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y
  let u : G → ℝ := fun x ↦ f x - c
  have hu_sum : ∑ x : G, u x = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c,
      ← mul_assoc, mul_inv_cancel₀ hGpos.ne', one_mul, sub_self]
  have hdir_eq : (1 / 2 : ℝ) * ∑ x : G, ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 =
      (S.card : ℝ)⁻¹ * (u ⬝ᵥ ((SimpleGraph.addCayley (S : Set G)).lapMatrix ℝ *ᵥ u)) := by
    rw [← SimpleGraph.sum_addCayleyCarre_eq_dotProduct_lapMatrix S hSsymm u u]
    have hcarre : ∀ x : G, SimpleGraph.addCayleyCarre S u u x =
        (1 / 2 : ℝ) * ∑ s ∈ S, (f (x + s) - f x) ^ 2 := fun x ↦ by
      rw [SimpleGraph.addCayleyCarre_def]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [u]; ring
    have hinner : ∀ x : G, ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 =
        (S.card : ℝ)⁻¹ * ∑ s ∈ S, (f (x + s) - f x) ^ 2 := fun x ↦ by
      have hsub : ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 =
          ∑ s : G, (if s ∈ S then (S.card : ℝ)⁻¹ * (f (x + s) - f x) ^ 2 else 0) := by
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Equiv.coe_addLeft, cayleyWalkMatrix_apply, add_sub_cancel_left]
        split_ifs <;> simp
      rw [hsub, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
    simp_rw [hcarre, hinner, ← Finset.mul_sum]; ring
  by_cases hsub : Subsingleton G
  · have hu0 : ∀ x : G, u x = 0 := fun x ↦ by
      have hconst : ∑ y : G, f y = f x :=
        Finset.sum_eq_single x (fun y _ hyx ↦ (hyx (Subsingleton.elim y x)).elim)
          (fun hx ↦ (hx (Finset.mem_univ x)).elim)
      have hcard1 : Fintype.card G = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ Subsingleton.elim y x⟩
      simp [u, c, hconst, hcard1]
    have hlhs : ∑ x : G, u x ^ 2 = 0 := Finset.sum_eq_zero fun x _ ↦ by simp [hu0 x]
    have hrhs : 0 ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (cayleyWalkMatrix_nonneg S x y) (sq_nonneg _))
    simpa [u, c, hlhs] using hrhs
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨φ₀, hφ₀_ne, hφ₀_eq⟩ :=
      SimpleGraph.exists_nontrivial_character_algebraicConnectivity_eq (S := (S : Set G))
        (fun s hs ↦ hSsymm s hs)
    have hγ_le :
        γ ≤ (S.card : ℝ)⁻¹ * (SimpleGraph.addCayley (S : Set G)).algebraicConnectivity := by
      rw [hφ₀_eq, ← cayleyCharGap_eq_inv_card_mul_addCayleyCharEig hSne
        (unitAddCircleToCircleAddChar φ₀) φ₀ (fun _ ↦ rfl)]
      exact hγ _ (unitAddCircleToCircleAddChar_ne_one hφ₀_ne)
    have hray := SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix
      (SimpleGraph.addCayley (S : Set G)) hu_sum
    have hstep1 : γ * ∑ x : G, u x ^ 2 ≤
        (S.card : ℝ)⁻¹ * (u ⬝ᵥ ((SimpleGraph.addCayley (S : Set G)).lapMatrix ℝ *ᵥ u)) :=
      (mul_le_mul_of_nonneg_right hγ_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hray (by positivity)
    rw [← hdir_eq] at hstep1
    have hmul := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hGpos.le)
    linarith

/-- Variational spectral-gap lower bound for `cayleyWalkKernel hSne` under the uniform probability
measure `uniformOn Set.univ` on a nontrivial finite abelian group `G`. -/
theorem le_spectralGap_cayleyWalkKernel_of_forall_cayleyCharGap_ge [Fintype G] [DecidableEq G]
    [Nontrivial G] [MeasurableSpace G] [MeasurableSingletonClass G] {S : Finset G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty) {γ : ℝ}
    (hγ : ∀ χ : AddChar G Circle, χ ≠ 1 → γ ≤ cayleyCharGap S χ) :
    γ ≤ (cayleyWalkKernel hSne).spectralGap (uniformOn (Set.univ : Set G)) := by
  let π : Measure G := uniformOn (Set.univ : Set G)
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hπ_real : ∀ x : G, π.real {x} = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, one_div]; simp
  have hinv : (cayleyWalkKernel hSne).Invariant π := by
    rw [cayleyWalkKernel, Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
    ext y
    have hstat := congrFun (isStationaryMeasure_uniform_cayleyWalkMatrix hSsymm hSne) y
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at hstat ⊢
    have hπnn : ∀ x : G, ((π {x}).toNNReal : ℝ) = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
      change π.real {x} = _; exact hπ_real x
    have hM : ∀ x : G, ((cayleyWalkRowStochastic hSne).val x y : ℝ) = cayleyWalkMatrix S x y :=
      fun _ ↦ rfl
    simpa only [hπnn, hM] using hstat
  have hex : ∃ f : G → ℝ, 0 < Kernel.stationaryVar π f := by
    obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne G
    refine ⟨fun x ↦ if x = x₀ then 1 else 0, ?_⟩
    rw [Kernel.stationaryVar_eq_half_sum_sq_sub]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine mul_pos (by norm_num) <| Finset.sum_pos'
      (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
      ⟨x₀, Finset.mem_univ x₀, Finset.sum_pos'
        (fun y _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
        ⟨x₁, Finset.mem_univ x₁, by
          rw [hπ_real x₀, hπ_real x₁]; simp [hxne.symm, hGpos]⟩⟩
  rw [hinv.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
  intro f
  have hmean : Kernel.stationaryMean π f = (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y := by
    rw [Kernel.stationaryMean_def]; simp_rw [hπ_real, ← Finset.mul_sum]
  have hvar : Kernel.stationaryVar π f =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x - (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y) ^ 2 := by
    rw [Kernel.stationaryVar_def, hmean]; simp_rw [hπ_real, ← Finset.mul_sum]
  have hdir : (cayleyWalkKernel hSne).dirichletEnergy π f =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ y : G, cayleyWalkMatrix S x y * (f y - f x) ^ 2 := by
    rw [hinv.dirichletEnergy_eq_half_sum_sq_sub]
    simp_rw [hπ_real, cayleyWalkKernel_apply_singleton, mul_assoc, ← Finset.mul_sum]
    have hsq : ∀ x y : G, (f x - f y) ^ 2 = (f y - f x) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hsq]
  rw [hvar, hdir]
  exact cayleyWalkMatrix_poincare_of_forall_cayleyCharGap_ge hSsymm hSne hγ f

/-- Pontryagin duality criterion for generation: if every nontrivial circle-valued character of a
finite abelian group `G` has average real part strictly less than `1` on a nonempty finset `S`,
then `S` generates `G`. -/
theorem addSubgroup_closure_eq_top_of_forall_char_sum_lt [Finite G] {S : Finset G}
    (hSne : S.Nonempty)
    (hgap : ∀ χ : AddChar G Circle, χ ≠ 1 → (S.card : ℝ)⁻¹ * ∑ s ∈ S, ((χ s : ℂ).re) < 1) :
    AddSubgroup.closure (S : Set G) = ⊤ := by
  classical
  by_contra hne
  let H : AddSubgroup G := AddSubgroup.closure (S : Set G)
  have hQ_nontriv : ∃ q : G ⧸ H, q ≠ 0 := by
    by_contra htriv; push Not at htriv; apply hne
    rw [eq_top_iff]; intro x _
    exact (QuotientAddGroup.eq_zero_iff x).mp (htriv (QuotientAddGroup.mk x))
  obtain ⟨q, hq0⟩ := hQ_nontriv
  obtain ⟨ψC, hψC⟩ := (AddChar.exists_apply_ne_zero (α := G ⧸ H) (a := q)).mpr hq0
  let ψ : AddChar (G ⧸ H) Circle := AddChar.circleEquivComplex.symm ψC
  have hψ_ne1 : ψ q ≠ 1 := fun h ↦ hψC <| by
    have hval : (AddChar.circleEquivComplex ψ) q = 1 := by change (ψ q : ℂ) = 1; rw [h]; rfl
    simpa [ψ] using hval
  let χ : AddChar G Circle := ψ.compAddMonoidHom (QuotientAddGroup.mk' H)
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hg : χ g = 1 := congrArg (fun φ : AddChar G Circle ↦ φ g) h1
    exact hψ_ne1 hg
  have hχ_on_S : ∀ s ∈ S, χ s = 1 := fun s hs ↦ by
    have hmk : QuotientAddGroup.mk' H s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).mpr (AddSubgroup.subset_closure hs)
    simp [χ, hmk]
  have hlt := hgap χ hχ_ne1
  have hsum : ∑ s ∈ S, ((χ s : ℂ).re) = (S.card : ℝ) := by
    calc ∑ s ∈ S, ((χ s : ℂ).re)
        = ∑ _s ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun s hs ↦ by simp [hχ_on_S s hs]
      _ = (S.card : ℝ) := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')] at hlt
  exact lt_irrefl 1 hlt

private lemma exists_pow_pos_cayleyWalkMatrix_of_mem_closure [Fintype G] [DecidableEq G]
    {S : Finset G} (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty)
    (g : G) (hg : g ∈ AddSubgroup.closure (S : Set G)) :
    ∀ x : G, ∃ k : ℕ, 0 < k ∧ 0 < (cayleyWalkMatrix S ^ k) x (x + g) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)
  have hstep : ∀ y : G, ∀ s ∈ S, 0 < cayleyWalkMatrix S y (y + s) := fun y s hs ↦ by
    rw [cayleyWalkMatrix_apply, add_sub_cancel_left]; simp [hs, hSpos]
  have hadd : ∀ {k₁ k₂ : ℕ} {a b c : G},
      0 < (cayleyWalkMatrix S ^ k₁) a b → 0 < (cayleyWalkMatrix S ^ k₂) b c →
      0 < (cayleyWalkMatrix S ^ (k₁ + k₂)) a c := fun {k₁ k₂ a b c} h1 h2 ↦ by
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg (cayleyWalkMatrix_nonneg S) k₁ a z)
        (Matrix.pow_apply_nonneg (cayleyWalkMatrix_nonneg S) k₂ z c))
      ⟨b, Finset.mem_univ b, mul_pos h1 h2⟩
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs x; exact ⟨1, Nat.one_pos, by rw [pow_one]; exact hstep x s hs⟩
  · intro x; obtain ⟨s, hs⟩ := hSne
    refine ⟨2, by norm_num, ?_⟩
    have h1 : 0 < (cayleyWalkMatrix S ^ 1) x (x + s) := by rw [pow_one]; exact hstep x s hs
    have h2 : 0 < (cayleyWalkMatrix S ^ 1) (x + s) (x + 0) := by
      rw [pow_one, add_zero]
      simpa [add_neg_cancel_right] using hstep (x + s) (-s) (hSsymm s hs)
    simpa using hadd h1 h2
  · intro a b _ _ iha ihb x
    obtain ⟨k₁, hk₁, h1⟩ := iha x; obtain ⟨k₂, hk₂, h2⟩ := ihb (x + a)
    exact ⟨k₁ + k₂, Nat.add_pos_left hk₁ k₂, by simpa [add_assoc] using hadd h1 h2⟩
  · intro a _ iha x; obtain ⟨k, hk, h1⟩ := iha (x - a)
    have hsymm_pow : ((cayleyWalkMatrix S) ^ k).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_pow, isSymm_cayleyWalkMatrix hSsymm]
    have hrev : (cayleyWalkMatrix S ^ k) x (x - a) = (cayleyWalkMatrix S ^ k) (x - a) x := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm_pow (x - a)) x
    have h1' : 0 < (cayleyWalkMatrix S ^ k) (x - a) x := by simpa [sub_add_cancel] using h1
    refine ⟨k, hk, ?_⟩
    rw [← sub_eq_add_neg, hrev]
    exact h1'

/-- Irreducibility of `cayleyWalkMatrix S` from strict positivity of `cayleyCharGap S χ` on all
nontrivial characters `χ ≠ 1`. -/
theorem isIrreducible_cayleyWalkMatrix_of_forall_char_sum_lt [Finite G] [DecidableEq G]
    {S : Finset G} (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty)
    (hgap : ∀ χ : AddChar G Circle, χ ≠ 1 → (S.card : ℝ)⁻¹ * ∑ s ∈ S, ((χ s : ℂ).re) < 1) :
    (cayleyWalkMatrix S).IsIrreducible := by
  have : Fintype G := Fintype.ofFinite G
  have hgen := addSubgroup_closure_eq_top_of_forall_char_sum_lt hSne hgap
  rw [Matrix.isIrreducible_iff_exists_pow_pos (cayleyWalkMatrix_nonneg S)]
  intro x y
  obtain ⟨k, hk, hpos⟩ := exists_pow_pos_cayleyWalkMatrix_of_mem_closure hSsymm hSne (y - x)
    (by rw [hgen]; trivial) x
  exact ⟨k, hk, by simpa [add_sub_cancel] using hpos⟩

end CharacterSpectrumAndPoincare

/-! ### 3. Universal roots-of-unity and nontrivial-character MGF bounds -/

section RootsOfUnityMGF

private lemma cos_le_of_pi_div_four_le {θ : ℝ} (hlo : Real.pi / 4 ≤ θ) (hhi : θ ≤ Real.pi) :
    Real.cos θ ≤ 1 - 1 / 32 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_nn : 0 ≤ θ := by linarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rwa [abs_of_nonneg hθ_nn])
  have hmul : 2 / Real.pi ^ 2 * (Real.pi / 4) ^ 2 ≤ 2 / Real.pi ^ 2 * θ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hsimp : 2 / Real.pi ^ 2 * (Real.pi / 4) ^ 2 = 1 / 8 := by field_simp [hpi.ne']; ring
  linarith

private lemma cos_two_pi_div_le_of_ge {m k : ℕ} (hm : 4 ≤ m) (hk_lo : m ≤ 8 * k)
    (hk_hi : 8 * k ≤ 7 * m) :
    Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) ≤ 1 - 1 / 32 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hhalf : 2 * k ≤ m
  · refine cos_le_of_pi_div_four_le ?_ ?_
    · rw [le_div_iff₀ hm_pos]
      have : (m : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hk_lo
      nlinarith
    · rw [div_le_iff₀ hm_pos]
      have : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf
      nlinarith
  · push Not at hhalf
    have hkm : k ≤ m := by omega
    set θ : ℝ := 2 * Real.pi * ((m - k : ℕ) : ℝ) / (m : ℝ)
    have hcos_eq : Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) = Real.cos θ := by
      have harg : 2 * Real.pi * (k : ℝ) / (m : ℝ) = 2 * Real.pi - θ := by
        simp only [θ, Nat.cast_sub hkm]; field_simp [hm_pos.ne']; ring
      rw [harg, Real.cos_two_pi_sub]
    rw [hcos_eq]
    refine cos_le_of_pi_div_four_le ?_ ?_
    · rw [le_div_iff₀ hm_pos]
      have : (m : ℝ) ≤ 8 * ((m - k : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 8 * (m - k) by omega)
      nlinarith
    · rw [div_le_iff₀ hm_pos]
      have : 2 * ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show 2 * (m - k) ≤ m by omega)
      nlinarith

private lemma two_mul_card_large_cos_le (m : ℕ) (hm : 2 ≤ m) :
    2 * (Finset.univ.filter fun k : Fin m ↦
      1 - 1 / 32 < Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))).card ≤ m := by
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    1 - 1 / 32 < Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))
  change 2 * A.card ≤ m
  by_cases hm2 : m = 2
  · subst hm2
    have hsub : A ⊆ {⟨0, by omega⟩} := fun k hk ↦ by
      fin_cases k
      · simp
      · exfalso
        have hlt : 1 - 1 / 32 < Real.cos (2 * Real.pi * (1 : ℝ) / (2 : ℝ)) := by
          simpa [A] using (Finset.mem_filter.mp hk).2
        have hcos : Real.cos (2 * Real.pi * (1 : ℝ) / (2 : ℝ)) = -1 := by
          rw [show 2 * Real.pi * (1 : ℝ) / (2 : ℝ) = Real.pi by ring, Real.cos_pi]
        linarith
    have := Finset.card_le_card hsub; simp at this; omega
  · by_cases hm3 : m = 3
    · subst hm3
      have hsub : A ⊆ {⟨0, by omega⟩} := fun k hk ↦ by
        fin_cases k
        · simp
        · exfalso
          have hlt : 1 - 1 / 32 < Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) := by
            simpa [A] using (Finset.mem_filter.mp hk).2
          have hcos : Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) = -1 / 2 := by
            rw [show 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.cos_pi_div_three]; ring
          linarith
        · exfalso
          have hlt : 1 - 1 / 32 < Real.cos (2 * Real.pi * (2 : ℝ) / (3 : ℝ)) := by
            simpa [A] using (Finset.mem_filter.mp hk).2
          have hcos : Real.cos (2 * Real.pi * (2 : ℝ) / (3 : ℝ)) = -1 / 2 := by
            rw [show 2 * Real.pi * (2 : ℝ) / (3 : ℝ) = Real.pi / 3 + Real.pi by ring,
              Real.cos_add_pi, Real.cos_pi_div_three]; ring
          linarith
      have := Finset.card_le_card hsub; simp at this; omega
    · have hm4 : 4 ≤ m := by omega
      let B₁ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 8 * k.val < m
      let B₂ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 7 * m < 8 * k.val
      have hAB : A ⊆ B₁ ∪ B₂ := fun k hk ↦ by
        simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (cos_two_pi_div_le_of_ge hm4 hnot.1 hnot.2) (Finset.mem_filter.mp hk).2
      have hB₁_card : B₁.card ≤ 1 + (m - 1) / 8 := by
        calc B₁.card = (B₁.image Fin.val).card :=
              (Finset.card_image_of_injective B₁ Fin.val_injective).symm
          _ ≤ (Finset.range (1 + (m - 1) / 8)).card := Finset.card_le_card fun n hn ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
              have := (Finset.mem_filter.mp hk).2; rw [Finset.mem_range]; omega
          _ = 1 + (m - 1) / 8 := Finset.card_range _
      have hB₂_card : B₂.card ≤ (m - 1) / 8 := by
        have hinj : Set.InjOn (fun k : Fin m ↦ m - 1 - k.val) B₂ := fun a _ b _ hab ↦ by
          dsimp only at hab
          have ha := a.isLt; have hb := b.isLt; exact Fin.ext (by omega)
        calc B₂.card = (B₂.image fun k : Fin m ↦ m - 1 - k.val).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range ((m - 1) / 8)).card := Finset.card_le_card fun n hn ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
              have := (Finset.mem_filter.mp hk).2; have := k.isLt; rw [Finset.mem_range]; omega
          _ = (m - 1) / 8 := Finset.card_range _
      have hA_le : A.card ≤ 1 + 2 * ((m - 1) / 8) :=
        (Finset.card_le_card hAB).trans ((Finset.card_union_le _ _).trans (by omega))
      omega

/-- **Universal roots-of-unity MGF bound**: for every integer $m \ge 2$ and every $t \ge 0$,
$m^{-1} \sum_{k=0}^{m-1} e^{t \cos(2\pi k / m)} \le e^t \frac{1 + e^{-t/32}}{2}$. -/
theorem avg_exp_mul_cos_rootsOfUnity_le {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ)⁻¹ * ∑ k : Fin m, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) ≤
      Real.exp t * ((1 + Real.exp (-t / 32)) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    1 - 1 / 32 < Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))
  have hA_le : ∑ k ∈ A, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) ≤
      (A.card : ℝ) * Real.exp t :=
    (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr
      (by nlinarith [Real.cos_le_one (2 * Real.pi * (k : ℝ) / (m : ℝ))])).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hAc_le : ∑ k ∈ Aᶜ, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) ≤
      (Aᶜ.card : ℝ) * Real.exp (t * (1 - 1 / 32)) :=
    (Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (not_lt.mp (by simpa [A] using Finset.mem_compl.mp hk))
        ht).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hcard_sum : (A.card : ℝ) + (Aᶜ.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simp [Finset.card_add_card_compl A])
  have hhalf : (A.card : ℝ) ≤ (m : ℝ) / 2 := by
    have hreal : (2 : ℝ) * (A.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast two_mul_card_large_cos_le m hm
    linarith
  have hexp_split : Real.exp (t * (1 - 1 / 32)) = Real.exp t * Real.exp (-t / 32) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (t * (1 - 1 / 32)) ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith)
  have hsum_le : ∑ k : Fin m, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) ≤
      (m : ℝ) * (Real.exp t * ((1 + Real.exp (-t / 32)) / 2)) := by
    rw [← Finset.sum_add_sum_compl A]
    have h2 : (A.card : ℝ) * (Real.exp t - Real.exp (t * (1 - 1 / 32))) ≤
        ((m : ℝ) / 2) * (Real.exp t - Real.exp (t * (1 - 1 / 32))) :=
      mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hexp_le)
    have hAc : (Aᶜ.card : ℝ) = (m : ℝ) - (A.card : ℝ) := by linarith
    have hcomb := add_le_add hA_le hAc_le
    rw [hAc] at hcomb
    linarith [show (m : ℝ) * (Real.exp t * ((1 + Real.exp (-t / 32)) / 2)) =
        (m : ℝ) * Real.exp (t * (1 - 1 / 32)) +
          ((m : ℝ) / 2) * (Real.exp t - Real.exp (t * (1 - 1 / 32))) by rw [hexp_split]; ring]
  calc (m : ℝ)⁻¹ * ∑ k : Fin m, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)))
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (Real.exp t * ((1 + Real.exp (-t / 32)) / 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.exp t * ((1 + Real.exp (-t / 32)) / 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- **Universal nontrivial-character MGF bound**: for every finite abelian group `G`, every
nontrivial character `χ : AddChar G Circle`, and every `t ≥ 0`,
$|G|^{-1} \sum_{g \in G} e^{t\,\mathrm{Re}\,\chi(g)} \le e^t \frac{1 + e^{-t/32}}{2}$. -/
theorem avg_exp_mul_char_re_le {G : Type*} [AddCommGroup G] [Fintype G]
    {χ : AddChar G Circle} (hχ : χ ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Real.exp (t * (χ g : ℂ).re) ≤
      Real.exp t * ((1 + Real.exp (-t / 32)) / 2) := by
  classical
  let φ : Multiplicative G →* Circle := χ.toMonoidHom
  let H : Subgroup Circle := φ.range
  have : Fintype H := Fintype.ofFinite H
  set m : ℕ := Fintype.card H
  have hm_pos : 0 < m := Fintype.card_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hχ <| AddChar.ext _ _ fun g ↦
      congrArg Subtype.val (Subsingleton.elim (⟨χ g, ⟨Multiplicative.ofAdd g, rfl⟩⟩ : H) (1 : H))
  have hH_pow : ∀ u : H, (u.val : Circle) ^ m = 1 := fun u ↦
    congrArg Subtype.val (pow_card_eq_one (x := u))
  -- Embed `H` into `ZMod m` via `ZMod.toCircle` (bijecting `ZMod m` onto `rootsOfUnity m Circle`).
  have hf_mem : ∀ u : H, ∃ j : ZMod m, ZMod.toCircle j = u.val := fun u ↦ by
    let w : rootsOfUnity m Circle := ⟨Units.mkOfMulEqOne u.val u.val⁻¹ (mul_inv_cancel _), by
      rw [mem_rootsOfUnity']; simpa using hH_pow u⟩
    obtain ⟨j, hj⟩ := (bijective_rootsOfUnityAddChar (n := m)).surjective w
    exact ⟨j, by simpa [w] using congrArg (fun z : rootsOfUnity m Circle ↦ (z.val : Circle)) hj⟩
  let eH : H → ZMod m := fun u ↦ (hf_mem u).choose
  have heH_spec : ∀ u : H, ZMod.toCircle (eH u) = u.val := fun u ↦ (hf_mem u).choose_spec
  have heH_bij : Function.Bijective eH :=
    (Fintype.bijective_iff_injective_and_card eH).mpr
      ⟨fun u₁ u₂ h ↦ Subtype.ext (by rw [← heH_spec u₁, ← heH_spec u₂, h]), by simp [m]⟩
  have hfiber_card : ∀ u : H,
      (Finset.univ.filter fun g : G ↦ χ g = u.val).card = Fintype.card φ.ker := fun u ↦ by
    obtain ⟨g₀, hg₀⟩ := u.property
    let g₀' : G := Multiplicative.toAdd g₀
    have hg₀' : χ g₀' = u.val := hg₀
    refine Finset.card_bij
      (fun g hg ↦ (⟨Multiplicative.ofAdd (g - g₀'), by
        have hgu : χ g = u.val := (Finset.mem_filter.mp hg).2
        change χ (g - g₀') = 1
        rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_inv, hgu, hg₀',
          mul_inv_cancel]⟩ : φ.ker))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ sub_left_inj.mp (congrArg (fun z : φ.ker ↦ Multiplicative.toAdd z.val) h))
      (fun k _ ↦ ⟨Multiplicative.toAdd k.val + g₀', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : χ (Multiplicative.toAdd k.val) = 1 := k.property
        rw [χ.map_add_eq_mul, hg₀', hk, one_mul],
        by ext; simp [add_sub_cancel_right]⟩)
  have hcard_G : Fintype.card G = m * Fintype.card φ.ker := by
    have hpart : ∑ u : H, (Finset.univ.filter fun g : G ↦ χ g = u.val).card = Fintype.card G := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
        (t := (Finset.univ : Finset H))
        (f := fun g : G ↦ (⟨χ g, ⟨Multiplicative.ofAdd g, rfl⟩⟩ : H))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hfib
      rw [hfib]
      exact Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card (by ext g; simp [Subtype.ext_iff])
    rw [← hpart]; simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  have hsum_G : ∑ g : G, Real.exp (t * (χ g : ℂ).re) =
      (Fintype.card φ.ker : ℝ) * ∑ u : H, Real.exp (t * (u.val : ℂ).re) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset H))
      (g := fun g : G ↦ (⟨χ g, ⟨Multiplicative.ofAdd g, rfl⟩⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (f := fun g : G ↦ Real.exp (t * (χ g : ℂ).re)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show Finset.univ.filter (fun g : G ↦ (⟨χ g, ⟨Multiplicative.ofAdd g, rfl⟩⟩ : H) = u) =
        Finset.univ.filter (fun g : G ↦ χ g = u.val) by ext g; simp [Subtype.ext_iff]]
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
      Finset.sum_const, nsmul_eq_mul, hfiber_card u]
  have hsum_H : ∑ u : H, Real.exp (t * (u.val : ℂ).re) =
      ∑ k : Fin m, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) := by
    let eqv : H ≃ Fin m := (Equiv.ofBijective eH heH_bij).trans (ZMod.finEquiv m).symm.toEquiv
    rw [← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heH_eq : eH (eqv.symm k) = ZMod.finEquiv m k := by
      change (Equiv.ofBijective eH heH_bij) ((Equiv.ofBijective eH heH_bij).symm
        (ZMod.finEquiv m k)) = ZMod.finEquiv m k
      exact (Equiv.ofBijective eH heH_bij).apply_symm_apply _
    have hre : ((eqv.symm k).val : ℂ).re = Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
      rw [← heH_spec (eqv.symm k), heH_eq, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      have hzv : (ZMod.finEquiv m k).val = k.val := by
        have hm0 : m ≠ 0 := NeZero.ne m
        have hval_gen : ∀ (n : ℕ) [NeZero n] (x : Fin n), (ZMod.finEquiv n x).val = x.val := by
          intro n hn x
          cases n with
          | zero => exact (NeZero.ne 0 rfl).elim
          | succ r => rfl
        exact hval_gen m k
      rw [hzv]; congr 1; ring
    rw [hre]
  have hker_pos : (0 : ℝ) < (Fintype.card φ.ker : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg_eq : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Real.exp (t * (χ g : ℂ).re) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, Real.exp (t * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) := by
    rw [hsum_G, hsum_H, hcard_G, Nat.cast_mul, mul_inv]
    field_simp [hker_pos.ne', (Nat.cast_pos.mpr hm_pos).ne']
  rw [havg_eq]
  exact avg_exp_mul_cos_rootsOfUnity_le hm2 ht

end RootsOfUnityMGF

/-! ### 4. Chernoff union bound and good random abelian Cayley generators -/

section RandomAbelianCayley

/-- Symmetrized generating finset $\{z_i, -z_i : i \in \mathrm{Fin}\,d\}$ of a $d$-tuple `z`. -/
def symmGenFinset {G : Type*} [Neg G] [DecidableEq G] {d : ℕ} (z : Fin d → G) : Finset G :=
  (Finset.univ.image z) ∪ (Finset.univ.image fun i ↦ -z i)

/-- Definitional unfolding of `ProbabilityTheory.symmGenFinset`. -/
lemma symmGenFinset_def {G : Type*} [Neg G] [DecidableEq G] {d : ℕ} (z : Fin d → G) :
    symmGenFinset z = (Finset.univ.image z) ∪ (Finset.univ.image fun i ↦ -z i) := rfl

/-- Membership characterization for `ProbabilityTheory.symmGenFinset`. -/
@[simp, grind =]
lemma mem_symmGenFinset {G : Type*} [Neg G] [DecidableEq G] {d : ℕ} (z : Fin d → G) (g : G) :
    g ∈ symmGenFinset z ↔ (∃ i : Fin d, z i = g) ∨ (∃ i : Fin d, -z i = g) := by
  simp [symmGenFinset_def]

/-- Symmetry of `ProbabilityTheory.symmGenFinset` in any additive group. -/
theorem symm_symmGenFinset {G : Type*} [AddGroup G] [DecidableEq G] {d : ℕ} (z : Fin d → G) :
    ∀ s ∈ symmGenFinset z, -s ∈ symmGenFinset z := fun s hs ↦ by
  rw [mem_symmGenFinset] at hs ⊢
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨i, (neg_neg (z i)).symm⟩

/-- Upper cardinality bound `|(symmGenFinset z)| ≤ 2 * d`. -/
theorem card_symmGenFinset_le {G : Type*} [Neg G] [DecidableEq G] {d : ℕ} (z : Fin d → G) :
    (symmGenFinset z).card ≤ 2 * d :=
  (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul])

/-- Explicit exponential decay base $\rho(a) = \frac{1}{2}\bigl(\frac{1}{2} + 2^{-1/a}\bigr)$
satisfying $\frac{1}{2} < \rho(a) < 2^{-1/a}$ for every $a > 1$. -/
noncomputable def randomCayleyRho (a : ℝ) : ℝ :=
  (1 / 2 + (2 : ℝ) ^ (-(1 / a))) / 2

/-- Definitional unfolding of `ProbabilityTheory.randomCayleyRho`. -/
lemma randomCayleyRho_def (a : ℝ) :
    randomCayleyRho a = (1 / 2 + (2 : ℝ) ^ (-(1 / a))) / 2 := rfl

/-- Bounds $\frac{1}{2} < \rho(a) < 2^{-1/a} < 1$ for every $a > 1$. -/
theorem randomCayleyRho_bounds {a : ℝ} (ha : 1 < a) :
    1 / 2 < randomCayleyRho a ∧ randomCayleyRho a < (2 : ℝ) ^ (-(1 / a)) ∧
      (2 : ℝ) ^ (-(1 / a)) < 1 := by
  have h1a_pos : 0 < 1 / a := by positivity
  have h1a_lt : 1 / a < 1 := (div_lt_one (by linarith)).mpr ha
  have hlo : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / a)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hhi : (2 : ℝ) ^ (-(1 / a)) < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [randomCayleyRho_def]; exact ⟨by linarith, by linarith, hhi⟩

/-- For every $a > 1$, the effective union-bound base $2\,\rho(a)^a$ lies strictly in $(0, 1)$. -/
theorem two_mul_randomCayleyRho_rpow_lt_one {a : ℝ} (ha : 1 < a) :
    0 < 2 * (randomCayleyRho a) ^ a ∧ 2 * (randomCayleyRho a) ^ a < 1 := by
  obtain ⟨hlo, hhi, _⟩ := randomCayleyRho_bounds ha
  have hρ_pos : 0 < randomCayleyRho a := by linarith
  refine ⟨by positivity, ?_⟩
  have hpow_lt : (randomCayleyRho a) ^ a < ((2 : ℝ) ^ (-(1 / a))) ^ a :=
    Real.rpow_lt_rpow hρ_pos.le hhi (by linarith)
  have hpow_eq : ((2 : ℝ) ^ (-(1 / a))) ^ a = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num),
      show -(1 / a) * a = -1 by field_simp [(show a ≠ 0 by linarith)]]
    norm_num
  linarith

private noncomputable def randomCayleyTilt (a : ℝ) : ℝ :=
  -32 * Real.log (randomCayleyRho a - 1 / 2)

/-- Explicit positive spectral-gap threshold $\eta(a)$ for random abelian Cayley graphs with
oversampling factor $a > 1$. -/
noncomputable def randomCayleyEta (a : ℝ) : ℝ :=
  Real.log (randomCayleyRho a / ((1 + (randomCayleyRho a - 1 / 2)) / 2)) /
    (-32 * Real.log (randomCayleyRho a - 1 / 2))

/-- Definitional unfolding of `ProbabilityTheory.randomCayleyEta`. -/
lemma randomCayleyEta_def (a : ℝ) :
    randomCayleyEta a =
      Real.log (randomCayleyRho a / ((1 + (randomCayleyRho a - 1 / 2)) / 2)) /
        (-32 * Real.log (randomCayleyRho a - 1 / 2)) := rfl

private lemma randomCayleyTilt_pos {a : ℝ} (ha : 1 < a) : 0 < randomCayleyTilt a := by
  obtain ⟨hlo, hhi, h1⟩ := randomCayleyRho_bounds ha
  have hlog_neg : Real.log (randomCayleyRho a - 1 / 2) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  dsimp only [randomCayleyTilt]; linarith

/-- Positivity of `ProbabilityTheory.randomCayleyEta a` for every $a > 1$. -/
theorem randomCayleyEta_pos {a : ℝ} (ha : 1 < a) : 0 < randomCayleyEta a := by
  obtain ⟨hlo, _, _⟩ := randomCayleyRho_bounds ha
  have hden_pos : 0 < (1 + (randomCayleyRho a - 1 / 2)) / 2 := by linarith
  have hratio_gt1 : 1 < randomCayleyRho a / ((1 + (randomCayleyRho a - 1 / 2)) / 2) := by
    rw [one_lt_div hden_pos]; linarith
  rw [randomCayleyEta_def]
  exact div_pos (Real.log_pos hratio_gt1) (randomCayleyTilt_pos ha)

private lemma randomCayley_mgf_factor_eq {a : ℝ} (ha : 1 < a) :
    Real.exp (randomCayleyTilt a * randomCayleyEta a) *
      ((1 + Real.exp (-randomCayleyTilt a / 32)) / 2) = randomCayleyRho a := by
  obtain ⟨hlo, _, _⟩ := randomCayleyRho_bounds ha
  have ht_pos : 0 < randomCayleyTilt a := randomCayleyTilt_pos ha
  have hden_pos : 0 < (1 + (randomCayleyRho a - 1 / 2)) / 2 := by linarith
  have hexp1 : Real.exp (-randomCayleyTilt a / 32) = randomCayleyRho a - 1 / 2 := by
    rw [show -randomCayleyTilt a / 32 = Real.log (randomCayleyRho a - 1 / 2) by
      dsimp only [randomCayleyTilt]; ring, Real.exp_log (by linarith)]
  have hexp2 : Real.exp (randomCayleyTilt a * randomCayleyEta a) =
      randomCayleyRho a / ((1 + (randomCayleyRho a - 1 / 2)) / 2) := by
    rw [show randomCayleyTilt a * randomCayleyEta a =
        Real.log (randomCayleyRho a / ((1 + (randomCayleyRho a - 1 / 2)) / 2)) by
      rw [randomCayleyEta_def]; dsimp only [randomCayleyTilt] at ht_pos ⊢
      exact mul_div_cancel₀ _ ht_pos.ne', Real.exp_log (div_pos (by linarith) hden_pos)]
  rw [hexp1, hexp2, div_mul_cancel₀ _ hden_pos.ne']

/-- **Single-character Chernoff tail bound**: for any $a > 1$, any finite abelian group $G$, any
nontrivial character $\chi \ne 1$, and any $d \in \mathbb{N}$, the fraction of $d$-tuples
$z \in G^d$ with $\sum_{i=1}^d \mathrm{Re}\,\chi(z_i) > d(1 - \eta(a))$ is at most $\rho(a)^d$. -/
theorem card_filter_char_sum_gt_div_le {G : Type*} [AddCommGroup G] [Fintype G]
    {a : ℝ} (ha : 1 < a) (d : ℕ) {χ : AddChar G Circle} (hχ : χ ≠ 1)
    [DecidablePred fun z : Fin d → G ↦
      (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re] :
    ((Finset.univ.filter fun z : Fin d → G ↦
        (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re).card : ℝ) /
      ((Fintype.card G : ℝ) ^ d) ≤ (randomCayleyRho a) ^ d := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht_pos : 0 < randomCayleyTilt a := randomCayleyTilt_pos ha
  set t : ℝ := randomCayleyTilt a
  let η : ℝ := randomCayleyEta a
  let bad : Finset (Fin d → G) := Finset.univ.filter fun z : Fin d → G ↦
    (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re
  have hmarkov : (bad.card : ℝ) * Real.exp (t * ((d : ℝ) * (1 - η))) ≤
      ∑ z : Fin d → G, Real.exp (t * ∑ i : Fin d, (χ (z i) : ℂ).re) := by
    calc (bad.card : ℝ) * Real.exp (t * ((d : ℝ) * (1 - η)))
        = ∑ _z ∈ bad, Real.exp (t * ((d : ℝ) * (1 - η))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ bad, Real.exp (t * ∑ i : Fin d, (χ (z i) : ℂ).re) :=
          Finset.sum_le_sum fun z hz ↦ Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hz).2.le ht_pos.le
      _ ≤ ∑ z : Fin d → G, Real.exp (t * ∑ i : Fin d, (χ (z i) : ℂ).re) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hprod : ∑ z : Fin d → G, Real.exp (t * ∑ i : Fin d, (χ (z i) : ℂ).re) =
      (∑ g : G, Real.exp (t * (χ g : ℂ).re)) ^ d := by
    have hpt : ∀ z : Fin d → G, Real.exp (t * ∑ i : Fin d, (χ (z i) : ℂ).re) =
        ∏ i : Fin d, Real.exp (t * (χ (z i) : ℂ).re) := fun z ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (g : G) ↦ Real.exp (t * (χ g : ℂ).re)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_one : ∑ g : G, Real.exp (t * (χ g : ℂ).re) ≤
      (Fintype.card G : ℝ) * (Real.exp t * ((1 + Real.exp (-t / 32)) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left (avg_exp_mul_char_re_le hχ ht_pos.le) hGpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hGpos.ne', one_mul] at h1
  have hcomb : (bad.card : ℝ) * Real.exp (t * ((d : ℝ) * (1 - η))) ≤
      (Fintype.card G : ℝ) ^ d * (Real.exp t * ((1 + Real.exp (-t / 32)) / 2)) ^ d := by
    rw [hprod] at hmarkov; rw [← mul_pow]
    exact hmarkov.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      hsum_one d)
  have hexp_pow : Real.exp (t * ((d : ℝ) * (1 - η))) = (Real.exp (t * (1 - η))) ^ d := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hratio_eq : Real.exp t * ((1 + Real.exp (-t / 32)) / 2) / Real.exp (t * (1 - η)) =
      randomCayleyRho a := by
    rw [mul_div_right_comm, show Real.exp t / Real.exp (t * (1 - η)) = Real.exp (t * η) by
      rw [← Real.exp_sub]; congr 1; ring]
    exact randomCayley_mgf_factor_eq ha
  change (bad.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤ (randomCayleyRho a) ^ d
  rw [div_le_iff₀ (pow_pos hGpos d)]
  calc (bad.card : ℝ)
      ≤ (Fintype.card G : ℝ) ^ d *
          (Real.exp t * ((1 + Real.exp (-t / 32)) / 2)) ^ d / Real.exp (t * ((d : ℝ) * (1 - η))) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr hcomb
    _ = (Fintype.card G : ℝ) ^ d *
          (Real.exp t * ((1 + Real.exp (-t / 32)) / 2) / Real.exp (t * (1 - η))) ^ d := by
        rw [hexp_pow, mul_div_assoc, div_pow]
    _ = (randomCayleyRho a) ^ d * (Fintype.card G : ℝ) ^ d := by rw [hratio_eq, mul_comm]

/-- **Pontryagin-dual union bound**: for $a > 1$, $|G| \ge 2$, and $d \ge a \log_2 |G|$, the
fraction of $d$-tuples $z \in G^d$ having some nontrivial character $\chi \ne 1$ with
$\sum_{i=1}^d \mathrm{Re}\,\chi(z_i) > d(1 - \eta(a))$ is at most
$(2\,\rho(a)^a)^{\log_2 |G|}$. -/
theorem card_filter_exists_char_sum_gt_div_le {G : Type*} [AddCommGroup G] [Fintype G]
    {a : ℝ} (ha : 1 < a) (hG : 2 ≤ Fintype.card G) {d : ℕ}
    (hd : a * Real.logb 2 (Fintype.card G : ℝ) ≤ (d : ℝ))
    [DecidablePred fun z : Fin d → G ↦
      ∃ χ : AddChar G Circle, χ ≠ 1 ∧
        (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re] :
    ((Finset.univ.filter fun z : Fin d → G ↦
        ∃ χ : AddChar G Circle, χ ≠ 1 ∧
          (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re).card : ℝ) /
      ((Fintype.card G : ℝ) ^ d) ≤
      (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card G : ℝ)) := by
  let badAll : Finset (Fin d → G) :=
    Finset.univ.filter fun z : Fin d → G ↦
      ∃ χ : AddChar G Circle, χ ≠ 1 ∧
        (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re
  change (badAll.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤ _
  classical
  have : Fintype (AddChar G Circle) :=
    Fintype.ofEquiv (AddChar G ℂ) AddChar.circleEquivComplex.symm.toEquiv
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card G by omega)
  have hcard_dual : Fintype.card (AddChar G Circle) = Fintype.card G := by
    rw [Fintype.card_congr AddChar.circleEquivComplex.toEquiv, AddChar.card_eq]
  let badChar (χ : AddChar G Circle) : Finset (Fin d → G) :=
    Finset.univ.filter fun z : Fin d → G ↦
      (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re
  let nonTriv : Finset (AddChar G Circle) := Finset.univ.filter fun χ : AddChar G Circle ↦ χ ≠ 1
  have hsub : badAll ⊆ nonTriv.biUnion badChar := fun z hz ↦ by
    obtain ⟨χ, hχ, hgt⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  have hcard_union : (badAll.card : ℝ) ≤ ∑ χ ∈ nonTriv, ((badChar χ).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hdiv_le : (badAll.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤
      (nonTriv.card : ℝ) * (randomCayleyRho a) ^ d := by
    calc (badAll.card : ℝ) / ((Fintype.card G : ℝ) ^ d)
        ≤ (∑ χ ∈ nonTriv, ((badChar χ).card : ℝ)) / ((Fintype.card G : ℝ) ^ d) :=
          div_le_div_of_nonneg_right hcard_union (by positivity)
      _ = ∑ χ ∈ nonTriv, ((badChar χ).card : ℝ) / ((Fintype.card G : ℝ) ^ d) := Finset.sum_div ..
      _ ≤ ∑ _χ ∈ nonTriv, (randomCayleyRho a) ^ d :=
          Finset.sum_le_sum fun χ hχ ↦
            card_filter_char_sum_gt_div_le ha d (Finset.mem_filter.mp hχ).2
      _ = (nonTriv.card : ℝ) * (randomCayleyRho a) ^ d := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hnonTriv_le : (nonTriv.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have hnat : nonTriv.card ≤ Fintype.card (AddChar G Circle) :=
      (Finset.card_le_univ nonTriv)
    rw [hcard_dual] at hnat; exact_mod_cast hnat
  obtain ⟨hρ_lo, hρ_hi, h1⟩ := randomCayleyRho_bounds ha
  have hρ_pos : 0 < randomCayleyRho a := by linarith
  have hpow_le : (randomCayleyRho a) ^ d ≤
      (randomCayleyRho a) ^ (a * Real.logb 2 (Fintype.card G : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos (by linarith) hd
  have hG_eq : (Fintype.card G : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Fintype.card G : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hGpos).symm
  calc (badAll.card : ℝ) / ((Fintype.card G : ℝ) ^ d)
      ≤ (nonTriv.card : ℝ) * (randomCayleyRho a) ^ d := hdiv_le
    _ ≤ (Fintype.card G : ℝ) * (randomCayleyRho a) ^ d :=
        mul_le_mul_of_nonneg_right hnonTriv_le (pow_nonneg hρ_pos.le d)
    _ ≤ (Fintype.card G : ℝ) * (randomCayleyRho a) ^ (a * Real.logb 2 (Fintype.card G : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le hGpos.le
    _ = (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card G : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ_pos.le a),
          ← Real.rpow_mul hρ_pos.le, ← hG_eq]

/-- Predicate that a $d$-tuple `z : Fin d → G` of generators is non-degenerate (no zero entries,
no collisions $z_i = \pm z_j$ for $i \ne j$) and has uniform character-sum bound
$\sum_i \mathrm{Re}\,\chi(z_i) \le d (1 - \eta(a))$ for every nontrivial character $\chi \ne 1$. -/
def IsGoodRandomCayleyTuple {G : Type*} [AddCommGroup G] {d : ℕ} (a : ℝ) (z : Fin d → G) : Prop :=
  (∀ i, z i ≠ 0) ∧
  (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) ∧
  (∀ χ : AddChar G Circle, χ ≠ 1 →
    ∑ i : Fin d, (χ (z i) : ℂ).re ≤ (d : ℝ) * (1 - randomCayleyEta a))

/-- Definitional unfolding of `ProbabilityTheory.IsGoodRandomCayleyTuple`. -/
lemma isGoodRandomCayleyTuple_def {G : Type*} [AddCommGroup G] {d : ℕ} (a : ℝ) (z : Fin d → G) :
    IsGoodRandomCayleyTuple a z =
      ((∀ i, z i ≠ 0) ∧
       (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) ∧
       (∀ χ : AddChar G Circle, χ ≠ 1 →
         ∑ i : Fin d, (χ (z i) : ℂ).re ≤ (d : ℝ) * (1 - randomCayleyEta a))) := rfl

/-- Characterization of `ProbabilityTheory.IsGoodRandomCayleyTuple`. -/
@[simp, grind =]
lemma isGoodRandomCayleyTuple_iff {G : Type*} [AddCommGroup G] {d : ℕ} (a : ℝ) (z : Fin d → G) :
    IsGoodRandomCayleyTuple a z ↔
      (∀ i, z i ≠ 0) ∧
      (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) ∧
      (∀ χ : AddChar G Circle, χ ≠ 1 →
        ∑ i : Fin d, (χ (z i) : ℂ).re ≤ (d : ℝ) * (1 - randomCayleyEta a)) := Iff.rfl

private lemma card_filter_coord_eq_fun {G : Type*} [Fintype G] [DecidableEq G] {d : ℕ}
    (i : Fin d) (F : (Fin d → G) → G) (hF : ∀ z g, F (Function.update z i g) = F z) :
    (Finset.univ.filter fun z : Fin d → G ↦ z i = F z).card * Fintype.card G =
      (Fintype.card G) ^ d := by
  classical
  have hpart : ∑ g : G, (Finset.univ.filter fun z : Fin d → G ↦ z i = g).card =
      (Fintype.card G) ^ d := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin d → G)))
      (t := (Finset.univ : Finset G)) (f := fun z : Fin d → G ↦ z i) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_pi] using this.symm
  have heq : ∀ g : G, (Finset.univ.filter fun z : Fin d → G ↦ z i = g).card =
      (Finset.univ.filter fun z : Fin d → G ↦ z i = F z).card := fun g ↦
    Finset.card_bij (fun z _ ↦ Function.update z i (F z))
      (fun z _ ↦ by simp [hF])
      (fun z₁ hz₁ z₂ hz₂ h ↦ funext fun k ↦ by
        by_cases hk : k = i
        · subst hk; exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
        · simpa [Function.update_of_ne hk] using congrFun h k)
      (fun w hw ↦ ⟨Function.update w i g, by simp, funext fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [hF, (Finset.mem_filter.mp hw).2]
        · simp [Function.update_of_ne hk]⟩)
  rw [Finset.sum_congr rfl fun g _ ↦ heq g, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at hpart
  exact hpart

/-- **Collision and identity exclusion bound**: the fraction of $d$-tuples `z : Fin d → G` having
either a zero coordinate or a pair $i \ne j$ with $z_i = \pm z_j$ is at most $d^2 / |G|$. -/
theorem card_filter_bad_collision_or_zero_div_le {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) [DecidablePred fun z : Fin d → G ↦
      ¬ ((∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j))] :
    ((Finset.univ.filter fun z : Fin d → G ↦
        ¬ ((∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j))).card : ℝ) /
      ((Fintype.card G : ℝ) ^ d) ≤ ((d : ℝ) ^ 2) / (Fintype.card G : ℝ) := by
  let bad : Finset (Fin d → G) :=
    Finset.univ.filter fun z : Fin d → G ↦
      ¬ ((∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j))
  change (bad.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤ _
  classical
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let badZero (i : Fin d) : Finset (Fin d → G) := Finset.univ.filter fun z ↦ z i = 0
  let badEq (p : Fin d × Fin d) : Finset (Fin d → G) := Finset.univ.filter fun z ↦ z p.1 = z p.2
  let badNeg (p : Fin d × Fin d) : Finset (Fin d → G) := Finset.univ.filter fun z ↦ z p.1 = -z p.2
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2
  have hsub : bad ⊆ (Finset.univ.biUnion badZero) ∪
      ((pairs.biUnion badEq) ∪ (pairs.biUnion badNeg)) := by
    intro z hz
    have hnot := (Finset.mem_filter.mp hz).2
    by_cases h0 : ∀ i : Fin d, z i ≠ 0
    · have hpair : ∃ i j : Fin d, i ≠ j ∧ (z i = z j ∨ z i = -z j) := by
        by_contra hall; push Not at hall; exact hnot ⟨h0, hall⟩
      obtain ⟨i, j, hij, hcase⟩ := hpair
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.mem_union_right _ ?_
        rcases hcase with heq | hneg
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩⟩)
      · refine Finset.mem_union_right _ ?_
        rcases hcase with heq | hneg
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hneg, neg_neg]⟩⟩)
    · push Not at h0; obtain ⟨i, hi⟩ := h0
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hpairs_card : 2 * pairs.card + d = d * d := by
    let pairsGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1
    let diag : Finset (Fin d × Fin d) := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2
    have hgt_eq : pairsGt.card = pairs.card :=
      Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [pairsGt, pairs] using hp)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun q hq ↦ ⟨q.swap, by simpa [pairsGt, pairs] using hq, Prod.swap_swap q⟩)
    have hdiag_eq : diag.card = d := by
      have h1 : diag.card = (Finset.univ : Finset (Fin d)).card :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ Prod.ext h (by
            have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
            have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
            exact ha'.symm.trans (h.trans hb')))
          (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      simpa using h1
    have hdisj1 : Disjoint pairs pairsGt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hdisj2 : Disjoint (pairs ∪ pairsGt) diag := Finset.disjoint_left.mpr fun p hp hd ↦ by
      have heq := (Finset.mem_filter.mp hd).2
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact ne_of_lt (Finset.mem_filter.mp h1).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp h2).2 heq
    have huniv : (pairs ∪ pairsGt) ∪ diag = Finset.univ := by
      ext ⟨i, j⟩
      simp only [pairs, pairsGt, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have htot := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hgt_eq, hdiag_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    omega
  have hbad_mul : bad.card * Fintype.card G ≤ d ^ 2 * (Fintype.card G) ^ d := by
    have hle1 : bad.card ≤ (∑ i : Fin d, (badZero i).card) +
        ((∑ p ∈ pairs, (badEq p).card) + (∑ p ∈ pairs, (badNeg p).card)) :=
      (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
        Nat.add_le_add Finset.card_biUnion_le
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    calc bad.card * Fintype.card G
        ≤ ((∑ i : Fin d, (badZero i).card) +
            ((∑ p ∈ pairs, (badEq p).card) + (∑ p ∈ pairs, (badNeg p).card))) * Fintype.card G :=
          Nat.mul_le_mul_right _ hle1
      _ = (∑ i : Fin d, (badZero i).card * Fintype.card G) +
            ((∑ p ∈ pairs, (badEq p).card * Fintype.card G) +
             (∑ p ∈ pairs, (badNeg p).card * Fintype.card G)) := by
          simp only [add_mul, Finset.sum_mul]
      _ = (∑ _i : Fin d, (Fintype.card G) ^ d) +
            ((∑ _p ∈ pairs, (Fintype.card G) ^ d) + (∑ _p ∈ pairs, (Fintype.card G) ^ d)) := by
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦
              card_filter_coord_eq_fun i (fun _ ↦ 0) (fun _ _ ↦ rfl)
          · congr 1
            · exact Finset.sum_congr rfl fun p hp ↦
                card_filter_coord_eq_fun p.1 (fun z ↦ z p.2) fun z g ↦
                  Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hp).2).symm g z
            · exact Finset.sum_congr rfl fun p hp ↦
                card_filter_coord_eq_fun p.1 (fun z ↦ -z p.2) fun z g ↦
                  congrArg Neg.neg
                    (Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hp).2).symm g z)
      _ = (d + (pairs.card + pairs.card)) * (Fintype.card G) ^ d := by
          simp [Finset.sum_const]; ring
      _ = d ^ 2 * (Fintype.card G) ^ d := by congr 1; rw [sq]; omega
  rw [div_le_div_iff₀ (pow_pos hGpos d) hGpos]
  exact_mod_cast hbad_mul

/-- For a good random Cayley tuple `z`, the symmetrized generating set `symmGenFinset z` is
symmetric (`∀ s ∈ S, -s ∈ S`). -/
theorem IsGoodRandomCayleyTuple.symm_symmGenFinset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {d : ℕ} {a : ℝ} {z : Fin d → G} (_hz : IsGoodRandomCayleyTuple a z) :
    ∀ s ∈ symmGenFinset z, -s ∈ symmGenFinset z :=
  ProbabilityTheory.symm_symmGenFinset z

/-- For a good random Cayley tuple `z`, `symmGenFinset z` has cardinality in `[d, 2 * d]`. -/
theorem IsGoodRandomCayleyTuple.card_symmGenFinset_bounds {G : Type*} [AddCommGroup G]
    [DecidableEq G] {d : ℕ} {a : ℝ} {z : Fin d → G} (hz : IsGoodRandomCayleyTuple a z) :
    d ≤ (symmGenFinset z).card ∧ (symmGenFinset z).card ≤ 2 * d := by
  refine ⟨?_, card_symmGenFinset_le z⟩
  have hinj : Function.Injective z := fun i j hij ↦ by
    by_contra hne; exact (hz.2.1 i j hne).1 hij
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ = (Finset.univ.image z).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (symmGenFinset z).card := Finset.card_le_card Finset.subset_union_left

/-- For a good random Cayley tuple `z` with `0 < d`, `symmGenFinset z` is nonempty. -/
theorem IsGoodRandomCayleyTuple.nonempty_symmGenFinset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {d : ℕ} (hd : 0 < d) {a : ℝ} {z : Fin d → G} (hz : IsGoodRandomCayleyTuple a z) :
    (symmGenFinset z).Nonempty :=
  Finset.card_pos.mp (hd.trans_le hz.card_symmGenFinset_bounds.1)

/-- **Deterministic spectral-gap consequence**: for every $a > 1$, $d > 0$, and good tuple `z`,
every nontrivial character $\chi \ne 1$ has normalized character spectral gap at least
$\eta(a) / 2$ on `symmGenFinset z`. -/
theorem IsGoodRandomCayleyTuple.half_randomCayleyEta_le_cayleyCharGap {G : Type*} [AddCommGroup G]
    [DecidableEq G] {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 < a) {z : Fin d → G}
    (hz : IsGoodRandomCayleyTuple a z) {χ : AddChar G Circle} (hχ : χ ≠ 1) :
    randomCayleyEta a / 2 ≤ cayleyCharGap (symmGenFinset z) χ := by
  have hSpos : (0 : ℝ) < ((symmGenFinset z).card : ℝ) :=
    Nat.cast_pos.mpr (hd.trans_le hz.card_symmGenFinset_bounds.1)
  have hS_le : ((symmGenFinset z).card : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast hz.card_symmGenFinset_bounds.2
  have hgap_sum : cayleyCharGap (symmGenFinset z) χ =
      ((symmGenFinset z).card : ℝ)⁻¹ * ∑ s ∈ symmGenFinset z, (1 - (χ s : ℂ).re) := by
    rw [cayleyCharGap_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hSpos.ne']
  have hterm_nn : ∀ s ∈ symmGenFinset z, 0 ≤ 1 - (χ s : ℂ).re := fun s _ ↦ by
    have hre := Complex.re_le_norm (χ s : ℂ); simp only [Circle.norm_coe] at hre; linarith
  have hinj : Function.Injective z := fun i j hij ↦ by
    by_contra hne; exact (hz.2.1 i j hne).1 hij
  have hsum_ge : ∑ i : Fin d, (1 - (χ (z i) : ℂ).re) ≤
      ∑ s ∈ symmGenFinset z, (1 - (χ s : ℂ).re) :=
    (Finset.sum_image fun i _ j _ h ↦ hinj h).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun s hs _ ↦ hterm_nn s hs)
  have hchar_sum : (d : ℝ) * randomCayleyEta a ≤ ∑ i : Fin d, (1 - (χ (z i) : ℂ).re) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith [hz.2.2 χ hχ]
  have hη_pos : 0 < randomCayleyEta a := randomCayleyEta_pos ha
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [hgap_sum]
  calc randomCayleyEta a / 2
      = (2 * (d : ℝ))⁻¹ * ((d : ℝ) * randomCayleyEta a) := by field_simp [hd_pos.ne']
    _ ≤ ((symmGenFinset z).card : ℝ)⁻¹ * ((d : ℝ) * randomCayleyEta a) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hSpos hS_le) (by positivity)
    _ ≤ ((symmGenFinset z).card : ℝ)⁻¹ * ∑ s ∈ symmGenFinset z, (1 - (χ s : ℂ).re) :=
        mul_le_mul_of_nonneg_left (hchar_sum.trans hsum_ge) (by positivity)

/-- **Deterministic irreducibility consequence**: for every $a > 1$, $d > 0$, and good tuple `z`,
`cayleyWalkMatrix (symmGenFinset z)` is irreducible. -/
theorem IsGoodRandomCayleyTuple.isIrreducible_cayleyWalkMatrix {G : Type*} [AddCommGroup G]
    [Finite G] [DecidableEq G] {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 < a) {z : Fin d → G}
    (hz : IsGoodRandomCayleyTuple a z) :
    (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible := by
  refine isIrreducible_cayleyWalkMatrix_of_forall_char_sum_lt hz.symm_symmGenFinset
    (hz.nonempty_symmGenFinset hd) fun χ hχ ↦ ?_
  have hgap := hz.half_randomCayleyEta_le_cayleyCharGap hd ha hχ
  have hη_pos := randomCayleyEta_pos ha
  rw [cayleyCharGap_def] at hgap; linarith

/-- **Alon–Roichman / Hermon–Olesker-Taylor random abelian Cayley theorem**: for every $a > 1$,
finite abelian group $G$ with $|G| \ge 2$, and $d \ge a \log_2 |G|$, the fraction of $d$-tuples
$z \in G^d$ failing `IsGoodRandomCayleyTuple a z` is at most
$(2\,\rho(a)^a)^{\log_2 |G|} + d^2 / |G|$. -/
theorem card_filter_not_isGoodRandomCayleyTuple_div_le {G : Type*} [AddCommGroup G] [Fintype G]
    {a : ℝ} (ha : 1 < a) (hG : 2 ≤ Fintype.card G) {d : ℕ}
    (hd : a * Real.logb 2 (Fintype.card G : ℝ) ≤ (d : ℝ))
    [DecidablePred fun z : Fin d → G ↦ ¬ IsGoodRandomCayleyTuple a z] :
    ((Finset.univ.filter fun z : Fin d → G ↦ ¬ IsGoodRandomCayleyTuple a z).card : ℝ) /
      ((Fintype.card G : ℝ) ^ d) ≤
      (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card G : ℝ)) +
        ((d : ℝ) ^ 2) / (Fintype.card G : ℝ) := by
  let E : Finset (Fin d → G) := Finset.univ.filter fun z : Fin d → G ↦
    ¬ IsGoodRandomCayleyTuple a z
  change (E.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤ _
  classical
  let E₁ : Finset (Fin d → G) := Finset.univ.filter fun z : Fin d → G ↦
    ∃ χ : AddChar G Circle, χ ≠ 1 ∧
      (d : ℝ) * (1 - randomCayleyEta a) < ∑ i : Fin d, (χ (z i) : ℂ).re
  let E₂ : Finset (Fin d → G) := Finset.univ.filter fun z : Fin d → G ↦
    ¬ ((∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j))
  have hsub : E ⊆ E₁ ∪ E₂ := fun z hz ↦ by
    have hnot := (Finset.mem_filter.mp hz).2
    by_cases hgood : (∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      by_contra hspec; push Not at hspec; exact hnot ⟨hgood.1, hgood.2, hspec⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
  have hcard_le : (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)
  have hE₁ : (E₁.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤
      (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card G : ℝ)) :=
    card_filter_exists_char_sum_gt_div_le ha hG hd
  have hE₂ : (E₂.card : ℝ) / ((Fintype.card G : ℝ) ^ d) ≤ ((d : ℝ) ^ 2) / (Fintype.card G : ℝ) :=
    card_filter_bad_collision_or_zero_div_le d
  calc (E.card : ℝ) / ((Fintype.card G : ℝ) ^ d)
      ≤ ((E₁.card : ℝ) + (E₂.card : ℝ)) / ((Fintype.card G : ℝ) ^ d) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = (E₁.card : ℝ) / ((Fintype.card G : ℝ) ^ d) + (E₂.card : ℝ) / ((Fintype.card G : ℝ) ^ d) :=
        add_div _ _ _
    _ ≤ (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card G : ℝ)) +
          ((d : ℝ) ^ 2) / (Fintype.card G : ℝ) := add_le_add hE₁ hE₂

end RandomAbelianCayley

/-! ### 5. Concrete `[Nontrivial]` witness on `ZMod 5` -/

section Witness

/-- Concrete nontrivial witness on `ZMod 5`: for $S = \{1, 4\}$, `cayleyWalkMatrix S` is symmetric,
row-stochastic, irreducible, and has uniform character spectral gap at least `1 / 2`. -/
theorem cayleyWalkMatrix_zmod5_witness :
    let S : Finset (ZMod 5) := {1, 4}
    (cayleyWalkMatrix S).IsSymm ∧
    IsStochasticMatrix (cayleyWalkMatrix S) ∧
    (cayleyWalkMatrix S).IsIrreducible ∧
    (∀ χ : AddChar (ZMod 5) Circle, χ ≠ 1 → (1 / 2 : ℝ) ≤ cayleyCharGap S χ) := by
  intro S
  have hSsymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · right; decide
    · left; decide
  have hSne : S.Nonempty := ⟨1, by simp [S]⟩
  have h14 : (1 : ZMod 5) ≠ 4 := by decide
  have hScard : S.card = 2 := Finset.card_pair h14
  have hgap_ge : ∀ χ : AddChar (ZMod 5) Circle, χ ≠ 1 → (1 / 2 : ℝ) ≤ cayleyCharGap S χ := by
    intro χ hχ
    rw [cayleyCharGap_def, hScard, Finset.sum_pair h14]
    let z : Circle := χ 1
    have hz4_re : (χ 4 : ℂ).re = (z : ℂ).re := by
      rw [show (4 : ZMod 5) = -(1 : ZMod 5) by decide, χ.map_neg_eq_inv, Circle.coe_inv_eq_conj,
        Complex.conj_re]
    rw [hz4_re, show 1 - ((2 : ℕ) : ℝ)⁻¹ * ((z : ℂ).re + (z : ℂ).re) = 1 - (z : ℂ).re by
      norm_num; ring]
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ hχ <| AddChar.ext _ _ fun x ↦ by
      rw [show x = x.val • (1 : ZMod 5) by rw [nsmul_one, ZMod.natCast_zmod_val],
        χ.map_nsmul_eq_pow, show χ 1 = 1 from hz1, one_pow]; rfl
    have hz5 : z ^ 5 = 1 := by
      rw [← χ.map_nsmul_eq_pow, show (5 : ℕ) • (1 : ZMod 5) = 0 by decide, χ.map_zero_eq_one]
    have hzc5 : (z : ℂ) ^ 5 = 1 := by simpa using congrArg (Subtype.val : Circle → ℂ) hz5
    have hcyc : (z : ℂ) ^ 4 + (z : ℂ) ^ 3 + (z : ℂ) ^ 2 + (z : ℂ) + 1 = 0 :=
      (mul_eq_zero.mp (show ((z : ℂ) - 1) * ((z : ℂ) ^ 4 + (z : ℂ) ^ 3 + (z : ℂ) ^ 2 + (z : ℂ) + 1)
          = 0 by linear_combination hzc5)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hz_ne1 (Subtype.ext h))
    have hz0 : (z : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by norm_num)] at hzc5; exact zero_ne_one hzc5
    have hinv_coe : ((z⁻¹ : Circle) : ℂ) * (z : ℂ) = 1 := by
      simp
    have hinv1 : (z : ℂ) ^ 4 = starRingEnd ℂ (z : ℂ) := by
      rw [← Circle.coe_inv_eq_conj]
      exact mul_right_cancel₀ hz0 ((show (z : ℂ) ^ 4 * (z : ℂ) = 1 by linear_combination hzc5).trans
        hinv_coe.symm)
    have hinv2 : (z : ℂ) ^ 3 = starRingEnd ℂ ((z : ℂ) ^ 2) := by
      refine mul_right_cancel₀ (pow_ne_zero 2 hz0)
        ((show (z : ℂ) ^ 3 * (z : ℂ) ^ 2 = 1 by linear_combination hzc5).trans ?_)
      rw [map_pow, ← mul_pow, ← Circle.coe_inv_eq_conj, hinv_coe, one_pow]
    rw [hinv1, hinv2] at hcyc
    have hre0 := congrArg Complex.re hcyc
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have hn1 : Complex.normSq (z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      simpa [Complex.normSq_apply, sq] using hn1
    simp only [Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re,
      sq, Complex.mul_re] at hre0
    nlinarith [sq_nonneg ((z : ℂ).re + 1 / 2)]
  refine ⟨isSymm_cayleyWalkMatrix hSsymm, isStochasticMatrix_cayleyWalkMatrix hSne, ?_, hgap_ge⟩
  refine isIrreducible_cayleyWalkMatrix_of_forall_char_sum_lt hSsymm hSne fun χ hχ ↦ ?_
  have h := hgap_ge χ hχ; rw [cayleyCharGap_def] at h; linarith

end Witness

end ProbabilityTheory

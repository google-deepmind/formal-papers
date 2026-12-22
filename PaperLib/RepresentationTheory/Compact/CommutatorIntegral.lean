/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import PaperLib.RepresentationTheory.Compact.ClassFunction

/-!
# Commutator Character Integrals on Compact Groups

This module establishes conjugate character integrals, integral character convolution orthogonality,
single-commutator Haar integrals, and iterated genus-$g$ commutator character integrals on compact
topological groups over algebraically closed `RCLike` scalar fields, together with positive
circle-character evaluations and reducible counterexamples demonstrating that irreducibility is
essential, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ContRepresentation.diagFourierRep`: the reducible 2D continuous unitary representation
  `1 ⊕ fourier 1` of `Multiplicative (AddCircle (1 : ℝ))` on `EuclideanSpace ℂ (Fin 2)`.

## Main results

* `ContRepresentation.integral_character_mul_conj`: for irreducible unitary `π`,
  `∫ g, χ_π(x * g * y * g⁻¹) ∂haarProb G = (finrank 𝕜 V)⁻¹ * χ_π(x) * χ_π(y)`.
* `ContRepresentation.integral_character_mul_inv_mul_self`,
  `ContRepresentation.integral_character_mul_inv_mul_of_isEmpty_equiv`,
  `ContRepresentation.integral_character_mul_inv_mul`: integral character convolution formulas.
* `ContRepresentation.integral_character_mul_commutator`,
  `ContRepresentation.integral_character_mul_commutator_prod`: iterated and product-measure
  single-commutator character integrals equaling `((finrank 𝕜 V) ^ 2)⁻¹ * χ_π(x)`.
* `ContRepresentation.integral_character_mul_finProd_commutator`: iterated genus-`g` commutator
  character integral against `Measure.pi (fun _ : Fin g ↦ (haarProb G).prod (haarProb G))`
  equaling `((finrank 𝕜 V) ^ (2 * g))⁻¹ * χ_π(x)`.
* `ContRepresentation.integral_character_mul_commutator_fourier_one`,
  `ContRepresentation.integral_character_mul_finProd_commutator_fourier_one`: positive
  `[Nontrivial]` circle-character evaluations.
* `ContRepresentation.not_isIrreducible_trivial_two_addCircle`,
  `ContRepresentation.integral_character_mul_commutator_trivial_two_ne`,
  `ContRepresentation.continuous_diagFourierRep`, `ContRepresentation.isUnitary_diagFourierRep`,
  `ContRepresentation.character_diagFourierRep`,
  `ContRepresentation.not_isIrreducible_diagFourierRep`,
  `ContRepresentation.integral_character_mul_conj_diagFourierRep_ne`: reducible `[Nontrivial]`
  counterexamples showing irreducibility is essential.

## References

* E. Witten, *On quantum gauge theories in two dimensions*, Comm. Math. Phys. 141 (1991),
  153–209, `doi:10.1007/bf02100009`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511609572`.
* B. Simon, *Representations of Finite and Compact Groups*, American Mathematical Society, 1995,
  `doi:10.1090/gsm/010`.
* Thibaut Lemoine, *Almost flat highest weights and application to Wilson loops on compact
  surfaces*, arXiv:2303.11286 (2023) (source licensed under CC BY 4.0).

## Tags

compact group, character integral, commutator, Haar measure, representation theory
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

section MatrixMeasurability

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma measurable_matrixEntry_of_measurable [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    {Ω : Type*} [MeasurableSpace Ω] {f : Ω → G} (hf : Measurable f) (u w : V) :
    Measurable fun ω ↦ ⟪u, π (f ω) w⟫_𝕜 := by
  have hcont : Continuous fun g : G ↦ ⟪u, π g w⟫_𝕜 :=
    continuous_const.inner (hπ.clm_apply continuous_const)
  exact hcont.measurable.comp hf

private lemma measurable_matrixEntry_mul (π : ContRepresentation 𝕜 G V)
    {Ω : Type*} [MeasurableSpace Ω] {f₁ f₂ : Ω → G}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V)
    (hf₁ : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₁ ω) (e b)⟫_𝕜)
    (hf₂ : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₂ ω) (e b)⟫_𝕜) :
    ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₁ ω * f₂ ω) (e b)⟫_𝕜 := by
  intro a b
  have hfun : (fun ω ↦ ⟪e a, π (f₁ ω * f₂ ω) (e b)⟫_𝕜) =
      fun ω ↦ ∑ k, ⟪e a, π (f₁ ω) (e k)⟫_𝕜 * ⟪e k, π (f₂ ω) (e b)⟫_𝕜 := by
    funext ω
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← e.sum_repr' (π (f₂ ω) (e b))]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]
  rw [hfun]
  exact Finset.measurable_sum _ fun k _ ↦ (hf₁ a k).mul (hf₂ k b)

private lemma measurable_matrixEntry_list_prod (π : ContRepresentation 𝕜 G V)
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V)
    (l : List (Ω → G)) (hl : ∀ f ∈ l, ∀ a b, Measurable fun ω ↦ ⟪e a, π (f ω) (e b)⟫_𝕜) :
    ∀ a b, Measurable fun ω ↦ ⟪e a, π ((l.map fun f ↦ f ω).prod) (e b)⟫_𝕜 := by
  induction l with
  | nil =>
      intro a b
      simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self]
      exact measurable_const
  | cons f t ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons]
      exact measurable_matrixEntry_mul π e
        (hl f List.mem_cons_self)
        (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg)) a b

private lemma measurable_character_of_measurable_matrixEntry [TopologicalSpace G]
    [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    {Ω : Type*} [MeasurableSpace Ω] {f : Ω → G} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι 𝕜 V)
    (hf : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f ω) (e b)⟫_𝕜) :
    Measurable fun ω ↦ character π hπ (f ω) := by
  have hfun : (fun ω ↦ character π hπ (f ω)) = fun ω ↦ ∑ i, ⟪e i, π (f ω) (e i)⟫_𝕜 :=
    funext fun ω ↦ character_apply_eq_sum_inner π hπ e (f ω)
  rw [hfun]
  exact Finset.measurable_sum _ fun i _ ↦ hf i i

private lemma integrable_character_of_measurable_matrixEntry [TopologicalSpace G]
    [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (huπ : IsUnitary π) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → G} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V)
    (hf : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f ω) (e b)⟫_𝕜) :
    Integrable (fun ω ↦ character π hπ (f ω)) μ := by
  refine Integrable.of_bound
    (measurable_character_of_measurable_matrixEntry π hπ e hf).aestronglyMeasurable
    (Module.finrank 𝕜 V : ℝ) ?_
  exact Filter.Eventually.of_forall fun ω ↦ norm_character_apply_le π hπ huπ (f ω)

private lemma measurable_matrixEntry_commutator [TopologicalSpace G] [ContinuousInv G]
    [MeasurableSpace G] [BorelSpace G] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    {Ω : Type*} [MeasurableSpace Ω] {f₁ f₂ : Ω → G} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V) :
    ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₁ ω * f₂ ω * (f₁ ω)⁻¹ * (f₂ ω)⁻¹) (e b)⟫_𝕜 := by
  have h1 : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₁ ω) (e b)⟫_𝕜 :=
    fun a b ↦ measurable_matrixEntry_of_measurable π hπ hf₁ (e a) (e b)
  have h2 : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₂ ω) (e b)⟫_𝕜 :=
    fun a b ↦ measurable_matrixEntry_of_measurable π hπ hf₂ (e a) (e b)
  have h1i : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₁ ω)⁻¹ (e b)⟫_𝕜 :=
    fun a b ↦ measurable_matrixEntry_of_measurable π hπ (continuous_inv.measurable.comp hf₁)
      (e a) (e b)
  have h2i : ∀ a b, Measurable fun ω ↦ ⟪e a, π (f₂ ω)⁻¹ (e b)⟫_𝕜 :=
    fun a b ↦ measurable_matrixEntry_of_measurable π hπ (continuous_inv.measurable.comp hf₂)
      (e a) (e b)
  exact measurable_matrixEntry_mul π e
    (measurable_matrixEntry_mul π e (measurable_matrixEntry_mul π e h1 h2) h1i) h2i

end MatrixMeasurability

section CompactCommutatorIntegrals

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- **Conjugate character integral:** for an irreducible unitary representation `π` of a compact
group `G` over an algebraically closed `RCLike` field `𝕜` and all `x, y : G`,
`∫ g, χ_π(x * g * y * g⁻¹) ∂haarProb G = (finrank 𝕜 V)⁻¹ * χ_π(x) * χ_π(y)`. -/
theorem integral_character_mul_conj [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (x y : G) :
    ∫ g : G, character π hπ (x * g * y * g⁻¹) ∂haarProb G =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ * character π hπ x * character π hπ y := by
  classical
  let _ : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let _ : NormedSpace ℝ V := .restrictScalars ℝ 𝕜 V
  set e := stdOrthonormalBasis 𝕜 V
  have hpoint : ∀ g : G, character π hπ (x * g * y * g⁻¹) =
      ∑ i, (starRingEnd 𝕜) (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹)) := by
    intro g
    rw [character_apply_eq_sum_inner π hπ e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : x * g * y * g⁻¹ = x * (g * y * g⁻¹) := by group
    rw [hmul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      huπ.inner_map_right x (e i) (π (g * y * g⁻¹) (e i)), ← inner_conj_symm, matrixCoeff_apply]
  have hint_sum : ∀ i, Integrable
      (fun g : G ↦ (starRingEnd 𝕜) (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹)))
      (haarProb G) := fun i ↦ by
    refine integrable_continuousMap G ⟨_, ?_⟩
    exact RCLike.continuous_conj.comp
      ((matrixCoeff π hπ (e i) (π x⁻¹ (e i))).continuous.comp
        ((continuous_id.mul continuous_const).mul continuous_inv))
  have hterm : ∀ i,
      ∫ g : G, (starRingEnd 𝕜) (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹))
        ∂haarProb G =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪e i, π x (e i)⟫_𝕜 * character π hπ y := fun i ↦ by
    have hconj_int :
        ∫ g : G, (starRingEnd 𝕜) (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹))
          ∂haarProb G =
        (starRingEnd 𝕜) (∫ g : G, matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹)
          ∂haarProb G) := integral_conj
    rw [hconj_int, ← conjAverage_apply_apply G (𝕜 := 𝕜),
      conjAverage_matrixCoeff π hπ huπ hirrπ (e i) (π x⁻¹ (e i)),
      smul_apply, ContinuousMap.star_apply, smul_eq_mul, RCLike.star_def]
    simp only [map_mul, map_inv₀, RCLike.conj_natCast, RCLike.conj_conj, inner_conj_symm]
    rw [← huπ.inner_map_right x (e i) (e i)]
  calc ∫ g : G, character π hπ (x * g * y * g⁻¹) ∂haarProb G
      = ∫ g : G, ∑ i, (starRingEnd 𝕜)
          (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹)) ∂haarProb G :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑ i, ∫ g : G, (starRingEnd 𝕜)
          (matrixCoeff π hπ (e i) (π x⁻¹ (e i)) (g * y * g⁻¹)) ∂haarProb G :=
        integral_finsetSum _ fun i _ ↦ hint_sum i
    _ = ∑ i, (Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪e i, π x (e i)⟫_𝕜 * character π hπ y :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (Module.finrank 𝕜 V : 𝕜)⁻¹ * (∑ i, ⟪e i, π x (e i)⟫_𝕜) * character π hπ y := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (Module.finrank 𝕜 V : 𝕜)⁻¹ * character π hπ x * character π hπ y := by
        rw [← character_apply_eq_sum_inner π hπ e x]

/-- **Integral self-convolution of an irreducible unitary character:**
`∫ y, χ_π(x * y⁻¹) * χ_π(y) ∂haarProb G = (finrank 𝕜 V)⁻¹ * χ_π(x)`. -/
theorem integral_character_mul_inv_mul_self [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (x : G) :
    ∫ y : G, character π hπ (x * y⁻¹) * character π hπ y ∂haarProb G =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ * character π hπ x := by
  rw [← continuousConv_apply_eq_integral_mul_inv,
    continuousConv_character_self π hπ huπ hirrπ, smul_apply, smul_eq_mul]

/-- **Integral convolution orthogonality of characters of inequivalent irreducibles:**
`∫ y, χ_π(x * y⁻¹) * χ_ρ(y) ∂haarProb G = 0`. -/
theorem integral_character_mul_inv_mul_of_isEmpty_equiv (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (huπ : IsUnitary π)
    (huρ : IsUnitary ρ) (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ)) (x : G) :
    ∫ y : G, character π hπ (x * y⁻¹) * character ρ hρ y ∂haarProb G = 0 := by
  rw [← continuousConv_apply_eq_integral_mul_inv,
    continuousConv_character_of_isEmpty_equiv π hπ ρ hρ huπ huρ hirrπ hirrρ hne,
    zero_apply]

/-- **Integral character convolution formula** for irreducible unitary representations `π` and
`ρ` of a compact group `G`:
`∫ y, χ_π(x * y⁻¹) * χ_ρ(y) ∂haarProb G` equals `(finrank 𝕜 V)⁻¹ * χ_π(x)` when `π ≃ ρ` and `0`
otherwise. -/
theorem integral_character_mul_inv_mul [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (huπ : IsUnitary π)
    (huρ : IsUnitary ρ) (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    [Decidable (Nonempty (_root_.ContRepresentation.Equiv π ρ))] (x : G) :
    ∫ y : G, character π hπ (x * y⁻¹) * character ρ hρ y ∂haarProb G =
      if Nonempty (_root_.ContRepresentation.Equiv π ρ) then
        (Module.finrank 𝕜 V : 𝕜)⁻¹ * character π hπ x
      else 0 := by
  by_cases he : Nonempty (_root_.ContRepresentation.Equiv π ρ)
  · rw [ite_eq_left_iff.mpr (fun hne ↦ (hne he).elim)]
    have hchar : character ρ hρ = character π hπ := by
      ext g
      have hrep := (nonempty_equiv_iff.mp he).some
      rw [coe_character, coe_character]
      exact (congrFun (Representation.char_iso hrep) g).symm
    rw [hchar]
    exact integral_character_mul_inv_mul_self π hπ huπ hirrπ x
  · rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
    exact integral_character_mul_inv_mul_of_isEmpty_equiv π hπ ρ hρ huπ huρ hirrπ hirrρ
      (not_nonempty_iff.mp he) x

/-- **Single-commutator character integral (iterated Haar integral form):**
for an irreducible unitary representation `π` of a compact group `G` and all `x : G`,
`∫ y, ∫ z, χ_π(x * (y * z * y⁻¹ * z⁻¹)) ∂haarProb G ∂haarProb G` equals
`((finrank 𝕜 V) ^ 2)⁻¹ * χ_π(x)`. -/
theorem integral_character_mul_commutator [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (x : G) :
    ∫ y : G, ∫ z : G, character π hπ (x * (y * z * y⁻¹ * z⁻¹)) ∂haarProb G ∂haarProb G =
      ((Module.finrank 𝕜 V : 𝕜) ^ 2)⁻¹ * character π hπ x := by
  have hinner : ∀ y : G,
      ∫ z : G, character π hπ (x * (y * z * y⁻¹ * z⁻¹)) ∂haarProb G =
        (Module.finrank 𝕜 V : 𝕜)⁻¹ * (character π hπ (x * y) * character π hπ y⁻¹) := fun y ↦ by
    have heq : (fun z : G ↦ character π hπ (x * (y * z * y⁻¹ * z⁻¹))) =
        fun z : G ↦ character π hπ ((x * y) * z * y⁻¹ * z⁻¹) := by
      funext z; congr 1; group
    rw [heq, integral_character_mul_conj π hπ huπ hirrπ (x * y) y⁻¹, mul_assoc]
  simp_rw [hinner]
  rw [integral_const_mul,
    ← integral_inv_eq_self (fun y : G ↦ character π hπ (x * y) * character π hπ y⁻¹)
      (haarProb G)]
  have hinv_integrand :
      (fun y : G ↦ character π hπ (x * y⁻¹) * character π hπ y⁻¹⁻¹) =
        fun y : G ↦ character π hπ (x * y⁻¹) * character π hπ y := by
    funext y; rw [inv_inv]
  rw [hinv_integrand, integral_character_mul_inv_mul_self π hπ huπ hirrπ x]
  rw [sq, mul_inv]; ring

/-- **Single-commutator character integral (product-measure form):**
integrating `p ↦ χ_π(x * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹))` against `(haarProb G).prod (haarProb G)`
gives `((finrank 𝕜 V) ^ 2)⁻¹ * χ_π(x)`. -/
theorem integral_character_mul_commutator_prod [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (x : G) :
    ∫ p : G × G, character π hπ (x * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹))
        ∂(haarProb G).prod (haarProb G) =
      ((Module.finrank 𝕜 V : 𝕜) ^ 2)⁻¹ * character π hπ x := by
  classical
  set e := stdOrthonormalBasis 𝕜 V
  have hint : Integrable (fun p : G × G ↦ character π hπ (x * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)))
      ((haarProb G).prod (haarProb G)) := by
    refine integrable_character_of_measurable_matrixEntry π hπ huπ
      ((haarProb G).prod (haarProb G)) e ?_
    exact measurable_matrixEntry_mul π e
      (fun a b ↦ measurable_matrixEntry_of_measurable π hπ measurable_const (e a) (e b))
      (measurable_matrixEntry_commutator π hπ measurable_fst measurable_snd e)
  rw [integral_prod _ hint]
  exact integral_character_mul_commutator π hπ huπ hirrπ x

private lemma integrable_character_mul_finProd_commutator_succ
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (huπ : IsUnitary π)
    (g : ℕ) (x : G) :
    let μpair : Measure (G × G) := (haarProb G).prod (haarProb G)
    let comm : G × G → G := fun q ↦ q.1 * q.2 * q.1⁻¹ * q.2⁻¹
    Integrable
      (fun z : (G × G) × (Fin g → G × G) ↦
        character π hπ ((x * comm z.1) * (List.ofFn fun i : Fin g ↦ comm (z.2 i)).prod))
      (μpair.prod (Measure.pi fun _ : Fin g ↦ μpair)) := by
  classical
  set e := stdOrthonormalBasis 𝕜 V
  let comm : G × G → G := fun q ↦ q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  refine integrable_character_of_measurable_matrixEntry π hπ huπ _ e ?_
  have hx : ∀ a b, Measurable fun _ : (G × G) × (Fin g → G × G) ↦ ⟪e a, π x (e b)⟫_𝕜 :=
    fun a b ↦ measurable_matrixEntry_of_measurable π hπ measurable_const (e a) (e b)
  have hz1 : ∀ a b, Measurable fun z : (G × G) × (Fin g → G × G) ↦ ⟪e a, π (comm z.1) (e b)⟫_𝕜 :=
    measurable_matrixEntry_commutator π hπ
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) e
  have hz2 : ∀ a b, Measurable fun z : (G × G) × (Fin g → G × G) ↦
      ⟪e a, π ((List.ofFn fun i : Fin g ↦ comm (z.2 i)).prod) (e b)⟫_𝕜 := by
    have hmap : ∀ z : (G × G) × (Fin g → G × G),
        (List.ofFn fun i : Fin g ↦ comm (z.2 i)) =
          (List.ofFn fun i : Fin g ↦
            fun w : (G × G) × (Fin g → G × G) ↦ comm (w.2 i)).map (· z) :=
      fun z ↦ by simp [List.map_ofFn, Function.comp_def]
    intro a b
    simp_rw [hmap]
    refine measurable_matrixEntry_list_prod π e _ (fun f hf ↦ ?_) a b
    rw [List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    have hpi : Measurable fun w : (G × G) × (Fin g → G × G) ↦ w.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    intro c d
    exact measurable_matrixEntry_commutator π hπ
      (measurable_fst.comp hpi) (measurable_snd.comp hpi) e c d
  exact measurable_matrixEntry_mul π e (measurable_matrixEntry_mul π e hx hz1) hz2

/-- **Iterated genus-`g` commutator character integral:**
for `g : ℕ` and `x : G`, integrating `p ↦ χ_π(x * ∏ i, [pᵢ.1, pᵢ.2])` against the `g`-fold product
measure `Measure.pi (fun _ : Fin g ↦ (haarProb G).prod (haarProb G))` gives
`((finrank 𝕜 V) ^ (2 * g))⁻¹ * χ_π(x)`. -/
theorem integral_character_mul_finProd_commutator [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (g : ℕ) (x : G) :
    ∫ p : Fin g → G × G,
        character π hπ
          (x * (List.ofFn fun i : Fin g ↦ (p i).1 * (p i).2 * (p i).1⁻¹ * (p i).2⁻¹).prod)
        ∂Measure.pi (fun _ : Fin g ↦ (haarProb G).prod (haarProb G)) =
      ((Module.finrank 𝕜 V : 𝕜) ^ (2 * g))⁻¹ * character π hπ x := by
  let μpair : Measure (G × G) := (haarProb G).prod (haarProb G)
  let comm : G × G → G := fun q ↦ q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  induction g generalizing x with
  | zero =>
      simp only [List.ofFn_zero, List.prod_nil, mul_one, mul_zero, pow_zero, inv_one, one_mul,
        integral_const, probReal_univ, one_smul]
  | succ g ih =>
      -- Step 1: peel off the first commutator pair `(G × G)` via `piFinSuccAbove`.
      let μg : Fin (g + 1) → Measure (G × G) := fun _ ↦ μpair
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μg 0).symm
      rw [← hmp.integral_comp']
      have hrewrite :
          (fun z : (G × G) × (Fin g → G × G) ↦
            character π hπ (x * (List.ofFn fun i : Fin (g + 1) ↦
              comm ((MeasurableEquiv.piFinSuccAbove
                (fun _ : Fin (g + 1) ↦ G × G) 0).symm z i)).prod)) =
          fun z : (G × G) × (Fin g → G × G) ↦
            character π hπ ((x * comm z.1) * (List.ofFn fun i : Fin g ↦ comm (z.2 i)).prod) := by
        funext z
        have hlist :
            (List.ofFn fun i : Fin (g + 1) ↦
              comm ((MeasurableEquiv.piFinSuccAbove
                (fun _ : Fin (g + 1) ↦ G × G) 0).symm z i)) =
            comm z.1 :: List.ofFn fun i : Fin g ↦ comm (z.2 i) := by
          rw [List.ofFn_succ]
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hlist, List.prod_cons, ← mul_assoc]
      change ∫ z : (G × G) × (Fin g → G × G),
          character π hπ (x * (List.ofFn fun i : Fin (g + 1) ↦
            comm ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (g + 1) ↦ G × G) 0).symm z i)).prod)
          ∂(μpair.prod (Measure.pi fun i : Fin g ↦ μg i.succ)) = _
      rw [hrewrite]
      -- Step 2: apply Fubini's theorem and the inductive hypothesis on the inner `g`-fold integral.
      have hint : Integrable
          (fun z : (G × G) × (Fin g → G × G) ↦
            character π hπ ((x * comm z.1) * (List.ofFn fun i : Fin g ↦ comm (z.2 i)).prod))
          (μpair.prod (Measure.pi fun _ : Fin g ↦ μpair)) :=
        integrable_character_mul_finProd_commutator_succ π hπ huπ g x
      rw [integral_prod _ hint]
      have hinner : ∀ q : G × G,
          ∫ p' : Fin g → G × G,
            character π hπ ((x * comm q) * (List.ofFn fun i : Fin g ↦ comm (p' i)).prod)
            ∂(Measure.pi fun _ : Fin g ↦ μpair) =
            ((Module.finrank 𝕜 V : 𝕜) ^ (2 * g))⁻¹ * character π hπ (x * comm q) :=
        fun q ↦ ih (x * comm q)
      -- Step 3: evaluate the outer single-commutator integral.
      simp_rw [hinner]
      rw [integral_const_mul]
      change ((Module.finrank 𝕜 V : 𝕜) ^ (2 * g))⁻¹ *
          ∫ q : G × G, character π hπ (x * (q.1 * q.2 * q.1⁻¹ * q.2⁻¹)) ∂μpair = _
      rw [integral_character_mul_commutator_prod π hπ huπ hirrπ x]
      rw [← mul_assoc, ← mul_inv, mul_add (2 : ℕ) g 1, mul_one, pow_add, mul_comm (_ ^ (2 * g))]

end CompactCommutatorIntegrals

section Witnesses

private local instance instFactZeroLtOneRealComm : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma character_fourierRep_one (x : Multiplicative (AddCircle (1 : ℝ))) :
    character (fourierRep (1 : ℝ) 1) (continuous_fourierRep (1 : ℝ) 1) x =
      AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) := by
  rw [character_fourierRep]; rfl

private lemma not_isIrreducible_of_single_zero_invariant
    (π : ContRepresentation ℂ (Multiplicative (AddCircle (1 : ℝ))) (EuclideanSpace ℂ (Fin 2)))
    (hinv : ∀ g (v : EuclideanSpace ℂ (Fin 2)),
      v ∈ Submodule.span ℂ {EuclideanSpace.single 0 (1 : ℂ)} →
      π g v ∈ Submodule.span ℂ {EuclideanSpace.single 0 (1 : ℂ)}) :
    ¬ Representation.IsIrreducible π.toRepresentation := by
  intro hirr
  let v₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let v₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let S : Subrepresentation π.toRepresentation :=
    { toSubmodule := Submodule.span ℂ {v₀}
      apply_mem_toSubmodule := hinv }
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hv₀_mem : v₀ ∈ S.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
    rw [show S.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule hbot,
      Submodule.mem_bot] at hv₀_mem
    have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hv₀_mem
    simp [v₀] at h0
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hv₁_mem : v₁ ∈ S.toSubmodule := by
      rw [show S.toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁_mem
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) hc
    simp [v₀, v₁] at h1
  exact (hirr.eq_bot_or_eq_top S).elim hS_ne_bot hS_ne_top

/-- **Positive `[Nontrivial]` witness (single commutator on the circle):**
for the fundamental 1D unitary character `fourierRep 1 1` on `Multiplicative (AddCircle (1 : ℝ))`,
the commutator Haar integral evaluates to `fourier 1 (Multiplicative.toAdd x)`. -/
theorem integral_character_mul_commutator_fourier_one (x : Multiplicative (AddCircle (1 : ℝ))) :
    ∫ y : Multiplicative (AddCircle (1 : ℝ)),
      ∫ z : Multiplicative (AddCircle (1 : ℝ)),
        character (fourierRep (1 : ℝ) 1) (continuous_fourierRep (1 : ℝ) 1)
          (x * (y * z * y⁻¹ * z⁻¹)) ∂haarProb _ ∂haarProb _ =
      AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) := by
  have h := integral_character_mul_commutator (fourierRep (1 : ℝ) 1)
    (continuous_fourierRep (1 : ℝ) 1) (isUnitary_fourierRep (1 : ℝ) 1)
    (isIrreducible_fourierRep (1 : ℝ) 1) x
  simpa only [Module.finrank_self, Nat.cast_one, one_pow, inv_one, one_mul,
    character_fourierRep_one] using h

/-- **Positive `[Nontrivial]` witness (iterated genus-`g` commutator on the circle):**
for every `g : ℕ`, integrating the `g`-fold commutator product against `fourierRep 1 1` on
`Multiplicative (AddCircle (1 : ℝ))` yields `fourier 1 (Multiplicative.toAdd x)`. -/
theorem integral_character_mul_finProd_commutator_fourier_one (g : ℕ)
    (x : Multiplicative (AddCircle (1 : ℝ))) :
    ∫ p : Fin g → Multiplicative (AddCircle (1 : ℝ)) × Multiplicative (AddCircle (1 : ℝ)),
      character (fourierRep (1 : ℝ) 1) (continuous_fourierRep (1 : ℝ) 1)
        (x * (List.ofFn fun i : Fin g ↦ (p i).1 * (p i).2 * (p i).1⁻¹ * (p i).2⁻¹).prod)
        ∂Measure.pi (fun _ : Fin g ↦ (haarProb _).prod (haarProb _)) =
      AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) := by
  have h := integral_character_mul_finProd_commutator (fourierRep (1 : ℝ) 1)
    (continuous_fourierRep (1 : ℝ) 1) (isUnitary_fourierRep (1 : ℝ) 1)
    (isIrreducible_fourierRep (1 : ℝ) 1) g x
  simpa only [Module.finrank_self, Nat.cast_one, one_pow, inv_one, one_mul,
    character_fourierRep_one] using h

/-- **Reducibility witness:** the two-dimensional trivial representation of
`Multiplicative (AddCircle (1 : ℝ))` on `EuclideanSpace ℂ (Fin 2)` is not irreducible. -/
theorem not_isIrreducible_trivial_two_addCircle :
    ¬ Representation.IsIrreducible
      (ContRepresentation.trivial ℂ (Multiplicative (AddCircle (1 : ℝ)))
        (EuclideanSpace ℂ (Fin 2))).toRepresentation :=
  not_isIrreducible_of_single_zero_invariant _ fun g v hv ↦ by
    simpa using hv

/-- **Negative `[Nontrivial]` witness (single-commutator integral fails without irreducibility):**
for the continuous unitary 2D trivial representation on `EuclideanSpace ℂ (Fin 2)`, the iterated
commutator integral evaluates to `2`, whereas `((finrank ℂ V) ^ 2)⁻¹ * χ(1) = 1 / 2`. -/
theorem integral_character_mul_commutator_trivial_two_ne :
    let π := ContRepresentation.trivial ℂ (Multiplicative (AddCircle (1 : ℝ)))
      (EuclideanSpace ℂ (Fin 2))
    ∫ y : Multiplicative (AddCircle (1 : ℝ)),
      ∫ z : Multiplicative (AddCircle (1 : ℝ)),
        character π continuous_const (1 * (y * z * y⁻¹ * z⁻¹)) ∂haarProb _ ∂haarProb _ ≠
      ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℂ) ^ 2)⁻¹ *
        character π continuous_const 1 := by
  intro π
  simp only [π, character_trivial, ContinuousMap.const_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, integral_const, probReal_univ, one_smul]
  norm_num

/-- A reducible 2D continuous unitary representation `1 ⊕ fourier 1` of
`Multiplicative (AddCircle (1 : ℝ))` on `EuclideanSpace ℂ (Fin 2)`, demonstrating that
irreducibility cannot be omitted even in `integral_character_mul_conj`. -/
noncomputable def diagFourierRep :
    ContRepresentation ℂ (Multiplicative (AddCircle (1 : ℝ))) (EuclideanSpace ℂ (Fin 2)) :=
  .ofMonoidHom
    { toFun := fun x ↦
        ((WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toLinearMap.comp
          ((LinearMap.pi fun i : Fin 2 ↦
            if i = 0 then LinearMap.proj (R := ℂ) 0 else
              AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) •
                LinearMap.proj (R := ℂ) 1).comp
            (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toLinearMap)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun v ↦ by
        ext i; fin_cases i <;> simp
      map_mul' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ by
        ext i
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        fin_cases i
        · simp
        · simp [toAdd_mul, AddCircle.toCircle_add, mul_assoc] }

/-- Coordinate evaluation of `ContRepresentation.diagFourierRep`. -/
@[simp, grind =] theorem diagFourierRep_apply (x : Multiplicative (AddCircle (1 : ℝ)))
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagFourierRep x v i =
      if i = 0 then v 0 else AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) * v 1 := by
  fin_cases i <;> rfl

/-- `ContRepresentation.diagFourierRep` is continuous. -/
theorem continuous_diagFourierRep : Continuous diagFourierRep := by
  have heq : (diagFourierRep : Multiplicative (AddCircle (1 : ℝ)) →
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      fun x ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).smulRight
            (EuclideanSpace.single 0 (1 : ℂ)) ∘L
          (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap +
        AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) •
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).smulRight
            (EuclideanSpace.single 1 (1 : ℂ)) ∘L
            (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap) :=
    by
      funext x; apply ContinuousLinearMap.ext; intro v; ext i
      fin_cases i <;> simp
  rw [heq]
  exact continuous_const.add
    (((AddCircle.fourier (T := (1 : ℝ)) 1).continuous.comp continuous_id).smul continuous_const)

/-- `ContRepresentation.diagFourierRep` is unitary. -/
theorem isUnitary_diagFourierRep : IsUnitary diagFourierRep := by
  rw [isUnitary_iff_norm_map]
  intro x v
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, diagFourierRep_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

/-- Character formula for `ContRepresentation.diagFourierRep`: `1 + fourier 1 x`. -/
theorem character_diagFourierRep (x : Multiplicative (AddCircle (1 : ℝ))) :
    character diagFourierRep continuous_diagFourierRep x =
      1 + AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) := by
  set e := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [character_apply_eq_sum_inner diagFourierRep continuous_diagFourierRep e x, Fin.sum_univ_two]
  simp [e, EuclideanSpace.inner_eq_star_dotProduct]

/-- `ContRepresentation.diagFourierRep` is reducible. -/
theorem not_isIrreducible_diagFourierRep :
    ¬ Representation.IsIrreducible diagFourierRep.toRepresentation :=
  not_isIrreducible_of_single_zero_invariant _ fun g v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    change c • (EuclideanSpace.single 0 (1 : ℂ)) =
      diagFourierRep g (c • (EuclideanSpace.single 0 (1 : ℂ)))
    ext i; fin_cases i <;> simp

/-- **Negative `[Nontrivial]` witness for `integral_character_mul_conj`:**
for the reducible 2D unitary representation `diagFourierRep` on
`Multiplicative (AddCircle (1 : ℝ))`, at `x = y = ofAdd (2⁻¹ : ℝ)` we have
`∫ g, χ(x * g * y * g⁻¹) = 2 ≠ 0 = 2⁻¹ * χ(x) * χ(y)`. -/
theorem integral_character_mul_conj_diagFourierRep_ne :
    let x : Multiplicative (AddCircle (1 : ℝ)) :=
      Multiplicative.ofAdd ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))
    ∫ g : Multiplicative (AddCircle (1 : ℝ)),
      character diagFourierRep continuous_diagFourierRep (x * g * x * g⁻¹) ∂haarProb _ ≠
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℂ)⁻¹ *
        character diagFourierRep continuous_diagFourierRep x *
        character diagFourierRep continuous_diagFourierRep x := by
  intro x
  have hcomm : ∀ g : Multiplicative (AddCircle (1 : ℝ)), x * g * x * g⁻¹ = x * x := fun g ↦ by
    rw [mul_right_comm x g x, mul_assoc (x * x) g g⁻¹, mul_inv_cancel, mul_one]
  have hxx : x * x = 1 := by
    change Multiplicative.ofAdd
      (((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))) = 1
    have hsum : ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add, show (2⁻¹ : ℝ) + 2⁻¹ = (1 : ℝ) by norm_num, AddCircle.coe_period]
    rw [hsum]; rfl
  have hf1 : AddCircle.fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x) = -1 := by
    change AddCircle.fourier (T := (1 : ℝ)) 1 ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = -1
    rw [AddCircle.fourier_coe_apply,
      show (2 * ↑Real.pi * Complex.I * (1 : ℤ) * (2⁻¹ : ℝ) / (1 : ℝ) : ℂ) = ↑Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_pi_mul_I]
  simp_rw [hcomm, hxx]
  simp only [character_diagFourierRep, toAdd_one, AddCircle.fourier_eval_zero, integral_const,
    probReal_univ, one_smul, hf1]
  norm_num

end Witnesses

end ContRepresentation

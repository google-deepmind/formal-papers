/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.SupremalTransport

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Free-Marginal Multi-Marginal Optimal Transport, Compositionality, and Disintegration

This module develops `MeasureTheory.freeMarginalTransportCost` on measurable and standard Borel
spaces: order and constant-cost calculus, index reindexing, marginal-infimum equivalence with
`MeasureTheory.multiTransportCost`, pushforward stability, sum-of-costs compositionality,
Markov-kernel disintegration, and strict separation witnesses on $\mathbb{R}$. All results are
proved under standard Lean axioms.

## Main definitions

* `MeasureTheory.freeMarginalTransportCost`: infimum of $\int c \, d\pi$ over plans $\pi$ on
  $(\prod_{i \in \iota} X_i) \times Y$ whose first marginal is a multi-marginal coupling of $\mu$.
* `MeasureTheory.instMeasurableSpaceOptionElim'`: scoped measurable space instance on
  `Option.elim' Y X j` assigning `Y` to `none` and `X i` to `some i`.

## Main results

* `MeasureTheory.Measure.lintegral_compProd_of_aemeasurable`: iterated Lebesgue integral against
  `μ ⊗ₘ κ` for an a.e.-measurable integrand.
* `MeasureTheory.freeMarginalTransportCost_def`,
  `MeasureTheory.freeMarginalTransportCost_le_lintegral`,
  `MeasureTheory.le_freeMarginalTransportCost`, `MeasureTheory.freeMarginalTransportCost_lt_iff`,
  `MeasureTheory.freeMarginalTransportCost_eq_top_of_not_exists`,
  `MeasureTheory.freeMarginalTransportCost_mono`, `MeasureTheory.freeMarginalTransportCost_congr`,
  `MeasureTheory.freeMarginalTransportCost_const_of_exists`,
  `MeasureTheory.freeMarginalTransportCost_const`, `MeasureTheory.freeMarginalTransportCost_zero`:
  order calculus and constant-cost evaluations.
* `MeasureTheory.freeMarginalTransportCost_punit_eq_multiTransportCost`,
  `MeasureTheory.freeMarginalTransportCost_reindex`, `MeasureTheory.multiTransportCost_reindex`,
  `MeasureTheory.iInf_multiTransportCost_eq_freeMarginalTransportCost`,
  `MeasureTheory.iInf_isProbabilityMeasure_multiTransportCost_eq_freeMarginalTransportCost`:
  singleton-target, reindexing, and target-marginal infimum equivalences.
* `MeasureTheory.freeMarginalTransportCost_map`, `MeasureTheory.multiTransportCost_map`,
  `MeasureTheory.transportCost_map_left`: pushforward stability on standard Borel spaces.
* `MeasureTheory.transportCost_add_freeMarginalTransportCost`,
  `MeasureTheory.transportCost_add_multiTransportCost`,
  `MeasureTheory.transportCost_fst_eq_lintegral`, `MeasureTheory.transportCost_snd_eq_lintegral`,
  `MeasureTheory.lintegral_add_transportCost_eq_transportCost`: sum-of-costs and expected-value
  compositionality identities.
* `MeasureTheory.freeMarginalTransportCost_disintegration`: Markov-kernel disintegration formula.
* `MeasureTheory.freeMarginalTransportCost_finTwo_dirac_zero`,
  `MeasureTheory.multiTransportCost_optionFinTwo_dirac_one`,
  `MeasureTheory.freeMarginalTransportCost_finTwo_dirac_lt_multiTransportCost`: non-vacuity and
  strict separation witnesses on $\mathbb{R}$.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications 87,
  Birkhäuser, 2015, doi:10.1007/978-3-319-20828-2.
* B. Pass, *Multi-marginal optimal transport: Theory and applications*, ESAIM: Mathematical
  Modelling and Numerical Analysis 49(6), 1771–1790, 2015, doi:10.1051/m2an/2015020.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, doi:10.1007/978-3-030-61871-1.
* Antonio Terpin, Nicolas Lanzetti, Florian Dörfler, *Dynamic Programming in Probability Spaces
  via Optimal Transport*, arXiv:2302.13550 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open ProbabilityTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

/-! ### Composition-product Lebesgue integral for a.e.-measurable integrands -/

/-- Iterated Lebesgue integral against `μ ⊗ₘ κ` for an a.e.-measurable integrand. -/
theorem Measure.lintegral_compProd_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ ⊗ₘ κ)) :
    ∫⁻ p, f p ∂(μ ⊗ₘ κ) = ∫⁻ a, ∫⁻ b, f (a, b) ∂(κ a) ∂μ := by
  have hae : ∀ᵐ a ∂μ, ∫⁻ b, hf.mk f (a, b) ∂(κ a) = ∫⁻ b, f (a, b) ∂(κ a) :=
    (Measure.ae_ae_of_ae_compProd hf.ae_eq_mk.symm).mono fun _ ha ↦ lintegral_congr_ae ha
  rw [lintegral_congr_ae hf.ae_eq_mk, Measure.lintegral_compProd hf.measurable_mk]
  exact lintegral_congr_ae hae

/-! ### Free-marginal multi-marginal optimal transport cost -/

section FreeMarginalTransportCost

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {Y : Type*}
  [MeasurableSpace Y] {c c' : (∀ i, X i) × Y → ℝ≥0∞} {μ : ∀ i, Measure (X i)} {a : ℝ≥0∞}

/-- Free-marginal multi-marginal optimal transport cost over plans `π` on `(∀ i, X i) × Y` whose
first marginal couples `μ`; evaluates to `∞` when no such plan exists. -/
def freeMarginalTransportCost (c : (∀ i, X i) × Y → ℝ≥0∞) (μ : ∀ i, Measure (X i)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((∀ i, X i) × Y)) (_ : TauCeti.Measure.IsMultiCoupling π.fst μ), ∫⁻ z, c z ∂π

/-- Defining infimum representation of `MeasureTheory.freeMarginalTransportCost`. -/
theorem freeMarginalTransportCost_def (c : (∀ i, X i) × Y → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    freeMarginalTransportCost c μ = ⨅ (π : Measure ((∀ i, X i) × Y))
      (_ : TauCeti.Measure.IsMultiCoupling π.fst μ), ∫⁻ z, c z ∂π := by rfl

/-- Every feasible free-marginal plan bounds `freeMarginalTransportCost` from above. -/
theorem freeMarginalTransportCost_le_lintegral {π : Measure ((∀ i, X i) × Y)}
    (hπ : TauCeti.Measure.IsMultiCoupling π.fst μ) (c : (∀ i, X i) × Y → ℝ≥0∞) :
    freeMarginalTransportCost c μ ≤ ∫⁻ z, c z ∂π := iInf₂_le π hπ

/-- A lower bound on every feasible free-marginal plan bounds `freeMarginalTransportCost`. -/
theorem le_freeMarginalTransportCost (h : ∀ π : Measure ((∀ i, X i) × Y),
    TauCeti.Measure.IsMultiCoupling π.fst μ → a ≤ ∫⁻ z, c z ∂π) :
    a ≤ freeMarginalTransportCost c μ := le_iInf₂ h

/-- `freeMarginalTransportCost` lies strictly below `a` iff some feasible plan does. -/
theorem freeMarginalTransportCost_lt_iff : freeMarginalTransportCost c μ < a ↔
    ∃ π : Measure ((∀ i, X i) × Y), TauCeti.Measure.IsMultiCoupling π.fst μ ∧
      ∫⁻ z, c z ∂π < a := by simp only [freeMarginalTransportCost, iInf_lt_iff, exists_prop]

/-- When no feasible free-marginal plan exists, `freeMarginalTransportCost` equals `∞`. -/
theorem freeMarginalTransportCost_eq_top_of_not_exists
    (h : ¬ ∃ π : Measure ((∀ i, X i) × Y), TauCeti.Measure.IsMultiCoupling π.fst μ)
    (c : (∀ i, X i) × Y → ℝ≥0∞) : freeMarginalTransportCost c μ = ⊤ :=
  eq_top_iff.2 <| le_freeMarginalTransportCost fun π hπ ↦ absurd ⟨π, hπ⟩ h

/-- Monotonicity of `MeasureTheory.freeMarginalTransportCost` in the cost function. -/
@[gcongr] theorem freeMarginalTransportCost_mono (h : c ≤ c') :
    freeMarginalTransportCost c μ ≤ freeMarginalTransportCost c' μ :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

/-- Costs agreeing a.e. for every feasible free-marginal plan have equal transport cost. -/
theorem freeMarginalTransportCost_congr (h : ∀ π : Measure ((∀ i, X i) × Y),
    TauCeti.Measure.IsMultiCoupling π.fst μ → c =ᵐ[π] c') :
    freeMarginalTransportCost c μ = freeMarginalTransportCost c' μ :=
  le_antisymm (iInf₂_mono fun π hπ ↦ (lintegral_congr_ae (h π hπ)).le)
    (iInf₂_mono fun π hπ ↦ (lintegral_congr_ae (h π hπ)).ge)

private lemma univ_eq_marginal_univ {π : Measure ((∀ i, X i) × Y)} {μ : ∀ i, Measure (X i)}
    {i₀ : ι} (hπ : TauCeti.Measure.IsMultiCoupling π.fst μ) : π Set.univ = μ i₀ Set.univ := by
  rw [← Measure.fst_univ, ← hπ.marginal_eq i₀,
    Measure.map_apply (measurable_pi_apply i₀) MeasurableSet.univ, Set.preimage_univ]

/-- Constant-cost formula when an index `i₀` and a feasible free-marginal plan exist. -/
theorem freeMarginalTransportCost_const_of_exists (i₀ : ι)
    (h : ∃ π : Measure ((∀ i, X i) × Y), TauCeti.Measure.IsMultiCoupling π.fst μ) (a : ℝ≥0∞) :
    freeMarginalTransportCost (fun _ : (∀ i, X i) × Y ↦ a) μ = a * μ i₀ Set.univ :=
  have ⟨_, hπ₀⟩ := h
  le_antisymm ((freeMarginalTransportCost_le_lintegral hπ₀ _).trans_eq <|
    by rw [lintegral_const, univ_eq_marginal_univ hπ₀])
    (le_freeMarginalTransportCost fun _ hπ ↦ by rw [lintegral_const, univ_eq_marginal_univ hπ])

/-- Constant-cost evaluation for finitely many probability marginals and nonempty `ι`, `Y`. -/
@[simp] theorem freeMarginalTransportCost_const [Finite ι] [Nonempty ι] [Nonempty Y]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (a : ℝ≥0∞) :
    freeMarginalTransportCost (fun _ : (∀ i, X i) × Y ↦ a) μ = a := by
  have := Fintype.ofFinite ι
  rw [freeMarginalTransportCost_const_of_exists (Classical.arbitrary ι)
    ⟨(Measure.pi μ).prod (Measure.dirac (Classical.arbitrary Y)),
      by rw [Measure.fst_prod]; exact TauCeti.Measure.isMultiCoupling_pi μ⟩ a,
    measure_univ, mul_one]

/-- Zero-cost evaluation for finitely many probability marginals and nonempty `Y`. -/
@[simp] theorem freeMarginalTransportCost_zero [Finite ι] [Nonempty Y]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    freeMarginalTransportCost (fun _ : (∀ i, X i) × Y ↦ (0 : ℝ≥0∞)) μ = 0 := by
  by_cases hι : Nonempty ι
  · exact freeMarginalTransportCost_const μ 0
  · exact le_antisymm ((freeMarginalTransportCost_le_lintegral (π := 0)
      ⟨fun i ↦ (not_nonempty_iff.1 hι).elim i⟩ _).trans_eq (by simp)) zero_le

end FreeMarginalTransportCost

/-! ### Equivalences, reindexing, and marginal-infimum characterization -/

private lemma fst_map_eval {A B : Type*} {ι : Type*} {X : ι → Type*} [MeasurableSpace A]
    [MeasurableSpace B] [∀ i, MeasurableSpace (X i)] (m : Measure A) {F : A → (∀ i, X i) × B}
    (hF : Measurable F) (i : ι) :
    (m.map F).fst.map (Function.eval i) = m.map fun a ↦ (F a).1 i := by
  rw [Measure.fst, Measure.map_map (measurable_pi_apply i) measurable_fst,
    Measure.map_map ((measurable_pi_apply i).comp measurable_fst) hF]; rfl

section Equivalences
universe u v

/-- Scoped measurable space on `Option.elim' Y X j` from `Y` at `none` and `X i` at `some i`. -/
scoped instance instMeasurableSpaceOptionElim' {ι : Type u} {X : ι → Type v} {Y : Type v}
    [instX : ∀ i, MeasurableSpace (X i)] [instY : MeasurableSpace Y] (j : Option ι) :
    MeasurableSpace (Option.elim' Y X j) :=
  Option.rec (motive := fun k ↦ MeasurableSpace (Option.elim' Y X k)) instY instX j

private def optionPiEquiv {ι : Type u} (X : ι → Type v) [∀ i, MeasurableSpace (X i)]
    (Y : Type v) [MeasurableSpace Y] : (∀ j : Option ι, Option.elim' Y X j) ≃ᵐ (∀ i, X i) × Y where
  toFun p := (fun i ↦ p (some i), p none)
  invFun q j := Option.rec (motive := fun k ↦ Option.elim' Y X k) q.2 q.1 j
  left_inv _ := funext fun j ↦ by cases j <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (some i)).prodMk (measurable_pi_apply none)
  measurable_invFun := measurable_pi_iff.2 fun j ↦ by
    rcases j with _ | i
    · exact measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst

private lemma isProbabilityMeasure_of_isMultiCoupling_fst {ι : Type*} [Nonempty ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {Y : Type*} [MeasurableSpace Y]
    {π : Measure ((∀ i, X i) × Y)} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hπ : TauCeti.Measure.IsMultiCoupling π.fst μ) : IsProbabilityMeasure π :=
  ⟨by rw [← Measure.fst_univ]; exact (hπ.isProbabilityMeasure (Classical.arbitrary ι)).measure_univ⟩

/-- Specializing `Y` to `PUnit` reduces `freeMarginalTransportCost` to `multiTransportCost`. -/
@[simp] theorem freeMarginalTransportCost_punit_eq_multiTransportCost {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (c : (∀ i, X i) × PUnit → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    freeMarginalTransportCost c μ = multiTransportCost (fun x ↦ c (x, PUnit.unit)) μ := by
  let e : (∀ i, X i) × PUnit ≃ᵐ (∀ i, X i) := MeasurableEquiv.prodPUnit
  refine le_antisymm (le_multiTransportCost fun σ hσ ↦ ?_)
    (le_freeMarginalTransportCost fun π hπ ↦
      (multiTransportCost_le_lintegral hπ _).trans_eq (lintegral_map_equiv _ e))
  have hfst : (σ.map e.symm).fst = σ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.symm.measurable]
    exact (Measure.map_map e.measurable e.symm.measurable).symm.trans e.map_map_symm
  exact (freeMarginalTransportCost_le_lintegral (by rw [hfst]; exact hσ) c).trans_eq
    (lintegral_map_equiv c e.symm)

/-- Reindexing the index type along `e : κ ≃ ι` preserves `freeMarginalTransportCost`. -/
theorem freeMarginalTransportCost_reindex {κ ι : Type*} (e : κ ≃ ι) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {Y : Type*} [MeasurableSpace Y] (c : (∀ j, X (e j)) × Y → ℝ≥0∞)
    (μ : ∀ i, Measure (X i)) :
    freeMarginalTransportCost (fun p : (∀ i, X i) × Y ↦ c (fun j ↦ p.1 (e j), p.2)) μ =
      freeMarginalTransportCost c fun j ↦ μ (e j) := by
  let E : (∀ j, X (e j)) × Y ≃ᵐ (∀ i, X i) × Y :=
    (MeasurableEquiv.piCongrLeft X e).prodCongr (MeasurableEquiv.refl Y)
  refine le_antisymm (le_freeMarginalTransportCost fun σ hσ ↦ ?_)
    (le_freeMarginalTransportCost fun π hπ ↦ (freeMarginalTransportCost_le_lintegral (by
      have hfst : (π.map E.symm).fst = π.fst.map fun x j ↦ x (e j) := by
        rw [Measure.fst, Measure.map_map measurable_fst E.symm.measurable, Measure.fst,
          Measure.map_map (by fun_prop) measurable_fst]; rfl
      exact hfst ▸ hπ.project e) c).trans_eq (lintegral_map_equiv c E.symm))
  have hmc : TauCeti.Measure.IsMultiCoupling (σ.map E).fst μ := ⟨fun i ↦ by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [fst_map_eval σ E.measurable (e j), ← hσ.marginal_eq j, Measure.fst,
      Measure.map_map (measurable_pi_apply j) measurable_fst]
    congr 1; funext p; exact MeasurableEquiv.piCongrLeft_apply_apply e p.1 j⟩
  exact (freeMarginalTransportCost_le_lintegral hmc _).trans_eq <|
    (lintegral_map_equiv _ E).trans <| lintegral_congr fun q ↦ congrArg c
      (Prod.ext (funext fun j ↦ MeasurableEquiv.piCongrLeft_apply_apply e q.1 j) rfl)

/-- Reindexing the index type along `e : κ ≃ ι` preserves `multiTransportCost`. -/
theorem multiTransportCost_reindex {κ ι : Type*} (e : κ ≃ ι) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (c : (∀ j, X (e j)) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    multiTransportCost (fun x : ∀ i, X i ↦ c fun j ↦ x (e j)) μ =
      multiTransportCost c fun j ↦ μ (e j) := by
  let c' : (∀ j, X (e j)) × Unit → ℝ≥0∞ := fun q ↦ c q.1
  rw [← freeMarginalTransportCost_punit_eq_multiTransportCost
      (fun p : (∀ i, X i) × Unit ↦ c' (fun j ↦ p.1 (e j), p.2)) μ,
    ← freeMarginalTransportCost_punit_eq_multiTransportCost c' fun j ↦ μ (e j)]
  exact freeMarginalTransportCost_reindex e c' μ

private lemma isMultiCoupling_option_map_symm {ι : Type u} {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] {Y : Type v} [MeasurableSpace Y] {π : Measure ((∀ i, X i) × Y)}
    {μ : ∀ i, Measure (X i)} (hπ : TauCeti.Measure.IsMultiCoupling π.fst μ) :
    TauCeti.Measure.IsMultiCoupling (π.map (optionPiEquiv X Y).symm)
      (Option.rec (motive := fun j ↦ Measure (Option.elim' Y X j)) π.snd μ) := ⟨fun j ↦ by
  rcases j with _ | i
  · exact (Measure.map_map (measurable_pi_apply none)
      (optionPiEquiv X Y).symm.measurable).trans rfl
  · exact (Measure.map_map (measurable_pi_apply (some i))
      (optionPiEquiv X Y).symm.measurable).trans
      ((Measure.map_map (measurable_pi_apply i) measurable_fst).symm.trans (hπ.marginal_eq i))⟩

/-- `freeMarginalTransportCost` equals the `⨅` of `multiTransportCost` over `ν : Measure Y`. -/
theorem iInf_multiTransportCost_eq_freeMarginalTransportCost {ι : Type u} {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] {Y : Type v} [MeasurableSpace Y]
    (c : (∀ i, X i) × Y → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    (⨅ ν : Measure Y, multiTransportCost
      (fun p : ∀ j : Option ι, Option.elim' Y X j ↦ c (fun i ↦ p (some i), p none))
      (Option.rec (motive := fun j ↦ Measure (Option.elim' Y X j)) ν μ)) =
      freeMarginalTransportCost c μ := by
  let E := optionPiEquiv X Y
  refine le_antisymm (le_freeMarginalTransportCost fun π hπ ↦ (iInf_le _ π.snd).trans <|
    (multiTransportCost_le_lintegral (isMultiCoupling_option_map_symm hπ) _).trans_eq
      (lintegral_map_equiv (fun p ↦ c (E p)) E.symm))
    (le_iInf fun _ ↦ le_multiTransportCost fun σ hσ ↦
      (freeMarginalTransportCost_le_lintegral ⟨fun i ↦ by
        rw [fst_map_eval σ E.measurable i]; exact hσ.marginal_eq (some i)⟩ c).trans_eq
        (lintegral_map_equiv c E))

/-- Probability-marginal `⨅` representation of `freeMarginalTransportCost`. -/
theorem iInf_isProbabilityMeasure_multiTransportCost_eq_freeMarginalTransportCost
    {ι : Type u} [Nonempty ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)] {Y : Type v}
    [MeasurableSpace Y] (c : (∀ i, X i) × Y → ℝ≥0∞) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    (⨅ (ν : Measure Y) (_ : IsProbabilityMeasure ν), multiTransportCost
      (fun p : ∀ j : Option ι, Option.elim' Y X j ↦ c (fun i ↦ p (some i), p none))
      (Option.rec (motive := fun j ↦ Measure (Option.elim' Y X j)) ν μ)) =
      freeMarginalTransportCost c μ := by
  let E := optionPiEquiv X Y
  refine le_antisymm (le_freeMarginalTransportCost fun π hπ ↦ ?_) (by
    rw [← iInf_multiTransportCost_eq_freeMarginalTransportCost c μ]
    exact le_iInf₂ fun ν _ ↦ iInf_le _ ν)
  have : IsProbabilityMeasure π := isProbabilityMeasure_of_isMultiCoupling_fst hπ
  exact (iInf₂_le π.snd (inferInstance : IsProbabilityMeasure π.snd)).trans <|
    (multiTransportCost_le_lintegral (isMultiCoupling_option_map_symm hπ) _).trans_eq
      (lintegral_map_equiv (fun p ↦ c (E p)) E.symm)

end Equivalences

/-! ### Pushforward stability -/

section PushforwardStability

private lemma condKernel_map_eq_deterministic {X Z : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Z] [StandardBorelSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] {l : X → Z} (hl : Measurable l) :
    (μ.map fun x ↦ (l x, x)).condKernel.map l =ᵐ[μ.map l]
      Kernel.deterministic (α := Z) id measurable_id := by
  let τ : Measure (Z × X) := μ.map fun x ↦ (l x, x)
  let ρ : Measure (Z × Z) := (μ.map l).map fun z ↦ (z, z)
  have : Nonempty Z := nonempty_of_isProbabilityMeasure (μ.map l)
  have hfst : τ.fst = μ.map l := Measure.fst_map_prodMk hl measurable_id
  have hρfst : ρ.fst = μ.map l :=
    (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id
  have h1 := eq_condKernel_of_measure_eq_compProd (Kernel.deterministic id measurable_id)
    (show ρ = ρ.fst ⊗ₘ Kernel.deterministic (α := Z) id measurable_id by
      rw [hρfst, Measure.compProd_deterministic]; rfl)
  have h2 := eq_condKernel_of_measure_eq_compProd (τ.condKernel.map l) (by
    rw [hρfst, ← hfst, Measure.compProd_map hl, Measure.disintegrate]
    dsimp only [ρ, τ]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl)
  rw [hρfst] at h1 h2; exact Filter.EventuallyEq.trans h2 (Filter.EventuallyEq.symm h1)

private lemma pi_dirac {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (x : ∀ i, X i) : Measure.pi (fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply, Set.mem_univ_pi]
  split_ifs with hx
  · simp [hx, Measure.dirac_apply' _ (hs _)]
  · push Not at hx; obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm

private lemma compProd_swap_map_prodMap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {L : A → B} (hL : Measurable L) (π' : Measure (B × C)) [SFinite π']
    (κ : Kernel (B × C) A) [IsSFiniteKernel κ]
    (hκ : κ.map L =ᵐ[π'] Kernel.deterministic (α := B × C) Prod.fst measurable_fst) :
    ((π' ⊗ₘ κ).map fun q ↦ (q.2, q.1.2)).map (Prod.map L id) = π' := by
  rw [show ((π' ⊗ₘ κ).map fun q ↦ (q.2, q.1.2)).map (Prod.map L id) =
      ((π' ⊗ₘ κ).map (Prod.map id L)).map fun r ↦ (r.2, r.1.2) by
        rw [Measure.map_map (hL.prodMap measurable_id) (by fun_prop),
          Measure.map_map (by fun_prop) (measurable_id.prodMap hL)]; rfl,
    ← Measure.compProd_map hL, Measure.compProd_congr hκ, Measure.compProd_deterministic,
    Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id

private lemma map_prodMap_compProd_comap_condKernel {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (M : Measure B) [SFinite M] (π₁ : Measure (A × C)) [IsFiniteMeasure π₁] {proj : B → A}
    (hproj : Measurable proj) (hm : M.map proj = π₁.fst) :
    (M ⊗ₘ (π₁.condKernel.comap proj hproj)).map (Prod.map proj id) = π₁ := by
  rw [Measure.map_prodMap_compProd_comap M π₁.condKernel hproj, hm]
  exact Measure.disintegrate π₁ π₁.condKernel

private lemma snd_compProd_comap_graph {B X Z : Type*} [MeasurableSpace B] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Z] (M : Measure B) [SFinite M]
    (μ : Measure X) [IsProbabilityMeasure μ] {l : X → Z} (hl : Measurable l) {proj : B → Z}
    (hproj : Measurable proj) (hm : M.map proj = μ.map l) :
    ((M ⊗ₘ ((μ.map fun x ↦ (l x, x)).condKernel.comap proj hproj)).map Prod.snd) = μ := by
  have hs := congrArg Measure.snd <| map_prodMap_compProd_comap_condKernel M
    (μ.map fun x ↦ (l x, x)) hproj (hm.trans (Measure.fst_map_prodMk hl measurable_id).symm)
  rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hs
  exact hs.trans ((Measure.snd_map_prodMk hl measurable_id).trans Measure.map_id)

/-- **Pushforward stability**: pulling `c` back along measurable maps `l i : X i → Z i` between
standard Borel spaces matches pushing `μ i` forward along `l i` (no Borel assumption on `Y`). -/
theorem freeMarginalTransportCost_map {ι : Type*} [Finite ι] [Nonempty ι] {X Z : ι → Type*}
    {Y : Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)] [MeasurableSpace Y]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {l : ∀ i, X i → Z i}
    (hl : ∀ i, Measurable (l i)) {c : (∀ i, Z i) × Y → ℝ≥0∞}
    (hc : ∀ π : Measure ((∀ i, Z i) × Y), IsProbabilityMeasure π → AEMeasurable c π) :
    freeMarginalTransportCost (fun p : (∀ i, X i) × Y ↦ c (fun i ↦ l i (p.1 i), p.2)) μ =
      freeMarginalTransportCost c fun i ↦ (μ i).map (l i) := by
  let L : (∀ i, X i) → (∀ i, Z i) := fun x i ↦ l i (x i)
  have hL : Measurable L := measurable_pi_iff.2 fun i ↦ (hl i).comp (measurable_pi_apply i)
  refine le_antisymm (le_freeMarginalTransportCost fun π' hπ' ↦ ?_)
    (le_freeMarginalTransportCost fun π hπ ↦ ?_)
  · -- Step 1: Build the product lifting kernel `κ` from coordinatewise graph disintegrations.
    have := Fintype.ofFinite ι
    have : IsProbabilityMeasure π' := isProbabilityMeasure_of_isMultiCoupling_fst hπ'
    let τ : ∀ i, Measure (Z i × X i) := fun i ↦ (μ i).map fun x ↦ (l i x, x)
    have hXne (i : ι) : Nonempty (X i) := nonempty_of_isProbabilityMeasure (μ i)
    let ν : ∀ i, (∀ j, Z j) × Y → ProbabilityMeasure (X i) := fun i p ↦
      ⟨(τ i).condKernel (p.1 i), IsMarkovKernel.isProbabilityMeasure (p.1 i)⟩
    let κ : Kernel ((∀ i, Z i) × Y) (∀ i, X i) :=
      ⟨fun p ↦ (ProbabilityMeasure.pi fun i ↦ ν i p).toMeasure,
        TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν fun i ↦
          ((τ i).condKernel.measurable.comp
            ((measurable_pi_apply i).comp measurable_fst)).subtype_mk⟩
    have : IsMarkovKernel κ := ⟨fun p ↦ inferInstanceAs
      (IsProbabilityMeasure (ProbabilityMeasure.pi fun i ↦ ν i p).toMeasure)⟩
    let π : Measure ((∀ i, X i) × Y) := (π' ⊗ₘ κ).map fun q ↦ (q.2, q.1.2)
    -- Step 2: Verify `(L × id)_# π = π'` and that `π.fst` is a multi-coupling of `μ`.
    have hae : κ.map L =ᵐ[π']
        Kernel.deterministic (α := (∀ j, Z j) × Y) Prod.fst measurable_fst := by
      have hcoord : ∀ i, ∀ᵐ p ∂π',
          ((τ i).condKernel (p.1 i)).map (l i) = Measure.dirac (p.1 i) := fun i ↦ by
        have hmp : MeasurePreserving (fun p : (∀ j, Z j) × Y ↦ p.1 i) π' ((μ i).map (l i)) :=
          ⟨(measurable_pi_apply i).comp measurable_fst,
            (Measure.map_map (measurable_pi_apply i) measurable_fst).symm.trans (hπ'.marginal_eq i)⟩
        filter_upwards [hmp.quasiMeasurePreserving.ae
          (condKernel_map_eq_deterministic (μ i) (hl i))] with p hp
        simpa [Kernel.map_apply _ (hl i), Kernel.deterministic_apply] using hp
      filter_upwards [ae_all_iff.2 hcoord] with p hp
      rw [Kernel.map_apply _ hL, Kernel.deterministic_apply]
      change (Measure.pi fun i ↦ (τ i).condKernel (p.1 i)).map L = Measure.dirac p.1
      rw [Measure.pi_map_pi fun i ↦ (hl i).aemeasurable]; simp_rw [hp]; exact pi_dirac p.1
    have hπmap : π.map (Prod.map L id) = π' := compProd_swap_map_prodMap hL π' κ hae
    have hmc : TauCeti.Measure.IsMultiCoupling π.fst μ := ⟨fun i ↦ by
      let proj : (∀ j, Z j) × Y → Z i := fun p ↦ p.1 i
      have hκi : κ.map (Function.eval i) = (τ i).condKernel.comap proj (by fun_prop) := by
        ext p s _; rw [Kernel.map_apply _ (measurable_pi_apply i), Kernel.comap_apply]
        exact (measurePreserving_eval (fun j ↦ (τ j).condKernel (p.1 j)) i).map_eq ▸ rfl
      rw [fst_map_eval _ (by fun_prop) i,
        show (π' ⊗ₘ κ).map (fun q ↦ q.2 i) = ((π' ⊗ₘ κ.map (Function.eval i)).map Prod.snd) by
          rw [Measure.compProd_map (measurable_pi_apply i),
            Measure.map_map measurable_snd (by fun_prop)]; rfl, hκi]
      exact snd_compProd_comap_graph π' (μ i) (hl i) (by fun_prop)
        ((Measure.map_map (measurable_pi_apply i) measurable_fst).symm.trans (hπ'.marginal_eq i))⟩
    exact (freeMarginalTransportCost_le_lintegral hmc _).trans_eq <| by
      rw [← hπmap, lintegral_map' (hπmap.symm ▸ hc π' inferInstance)
        (hL.prodMap measurable_id).aemeasurable]; rfl
  · -- Step 3: Push any feasible plan `π` for `μ` forward along `L × id`.
    have : IsProbabilityMeasure π := isProbabilityMeasure_of_isMultiCoupling_fst hπ
    have hfst : (π.map (Prod.map L id)).fst = π.fst.map L := by
      rw [Measure.fst, Measure.map_map measurable_fst (hL.prodMap measurable_id),
        Measure.fst, Measure.map_map hL measurable_fst]; rfl
    exact (freeMarginalTransportCost_le_lintegral (hfst ▸ hπ.map l hl) c).trans_eq
      (lintegral_map' (hc _ inferInstance) (hL.prodMap measurable_id).aemeasurable)

/-- Pushforward stability of `multiTransportCost` on standard Borel spaces. -/
theorem multiTransportCost_map {ι : Type*} [Finite ι] [Nonempty ι] {X Z : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, StandardBorelSpace (Z i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {l : ∀ i, X i → Z i} (hl : ∀ i, Measurable (l i)) {c : (∀ i, Z i) → ℝ≥0∞}
    (hc : ∀ π : Measure (∀ i, Z i), IsProbabilityMeasure π → AEMeasurable c π) :
    multiTransportCost (fun x : ∀ i, X i ↦ c fun i ↦ l i (x i)) μ =
      multiTransportCost c fun i ↦ (μ i).map (l i) := by
  let c' : (∀ i, Z i) × Unit → ℝ≥0∞ := fun p ↦ c p.1
  rw [← freeMarginalTransportCost_punit_eq_multiTransportCost
      (fun p : (∀ i, X i) × Unit ↦ c' (fun i ↦ l i (p.1 i), p.2)) μ,
    ← freeMarginalTransportCost_punit_eq_multiTransportCost c' fun i ↦ (μ i).map (l i)]
  exact freeMarginalTransportCost_map μ hl fun π _ ↦
    (hc π.fst inferInstance).comp_quasiMeasurePreserving
      (MeasurePreserving.quasiMeasurePreserving ⟨measurable_fst, rfl⟩)

/-- Pushforward stability in the first marginal of `TauCeti.transportCost`. -/
theorem transportCost_map_left {X Z Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) {l : X → Z} (hl : Measurable l) {c : Z × Y → ℝ≥0∞}
    (hc : ∀ π : Measure (Z × Y), IsProbabilityMeasure π → AEMeasurable c π) :
    TauCeti.transportCost (fun p : X × Y ↦ c (l p.1, p.2)) μ ν =
      TauCeti.transportCost c (μ.map l) ν := by
  refine le_antisymm (TauCeti.le_transportCost fun π' hπ' ↦ ?_)
    (TauCeti.le_transportCost fun π hπ ↦ by
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      exact (TauCeti.transportCost_le_lintegral (hπ.map_left hl) c).trans_eq
        (lintegral_map' (hc _ inferInstance) (hl.prodMap measurable_id).aemeasurable))
  have : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let κ : Kernel (Z × Y) X := (μ.map fun x ↦ (l x, x)).condKernel.comap Prod.fst measurable_fst
  let π : Measure (X × Y) := (π' ⊗ₘ κ).map fun q ↦ (q.2, q.1.2)
  have hae : κ.map l =ᵐ[π'] Kernel.deterministic (α := Z × Y) Prod.fst measurable_fst := by
    filter_upwards
      [hπ'.measurePreserving_fst.quasiMeasurePreserving.ae (condKernel_map_eq_deterministic μ hl)]
      with p hp; simpa [κ, Kernel.map_apply _ hl, Kernel.deterministic_apply] using hp
  have hπmap : π.map (Prod.map l id) = π' := compProd_swap_map_prodMap hl π' κ hae
  have hπcoup : TauCeti.IsCoupling π μ ν := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact snd_compProd_comap_graph π' μ hl measurable_fst hπ'.fst_eq, by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop),
      show Prod.snd ∘ (fun q : (Z × Y) × X ↦ (q.2, q.1.2)) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, Measure.fst_compProd]
    exact hπ'.snd_eq⟩
  exact (TauCeti.transportCost_le_lintegral hπcoup _).trans_eq <| by
    rw [← hπmap, lintegral_map' (hπmap.symm ▸ hc π' inferInstance)
      (hl.prodMap measurable_id).aemeasurable]; rfl

end PushforwardStability

/-! ### Sum of optimal transport discrepancies and compositionality -/

section Compositionality
universe u v w

/-- **Sum of optimal transport discrepancies**: adding two-marginal cost at `i₀` and free-marginal
cost over `μ` equals free-marginal cost over `none ↦ ν`, `some i ↦ μ i`. -/
theorem transportCost_add_freeMarginalTransportCost
    {ι : Type u} [Nonempty ι] {X : ι → Type v} {Z : Type v} {Y : Type w}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
    (i₀ : ι) (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure Z)
    [IsProbabilityMeasure ν] {c₁ : X i₀ × Z → ℝ≥0∞} {c₂ : (∀ i, X i) × Y → ℝ≥0∞}
    (hc₁ : ∀ π : Measure (X i₀ × Z), IsProbabilityMeasure π → AEMeasurable c₁ π)
    (hc₂ : ∀ π : Measure ((∀ i, X i) × Y), IsProbabilityMeasure π → AEMeasurable c₂ π) :
    TauCeti.transportCost c₁ (μ i₀) ν + freeMarginalTransportCost c₂ μ =
      freeMarginalTransportCost
        (fun p : (∀ j : Option ι, Option.elim' Z X j) × Y ↦
          c₁ (p.1 (some i₀), p.1 none) + c₂ (fun i ↦ p.1 (some i), p.2))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' Z X j)) ν μ) := by
  let f₁ : (∀ j : Option ι, Option.elim' Z X j) × Y → X i₀ × Z :=
    fun p ↦ (p.1 (some i₀), p.1 none)
  let f₂ : (∀ j : Option ι, Option.elim' Z X j) × Y → (∀ i, X i) × Y :=
    fun p ↦ (fun i ↦ p.1 (some i), p.2)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  refine le_antisymm (le_freeMarginalTransportCost fun γ hγ ↦ ?_) ?_
  · -- Step 1: Lower bound (≤): project any feasible plan `γ` onto the two subproblems.
    have : IsProbabilityMeasure γ := ⟨by
      rw [← Measure.fst_univ, ← Set.preimage_univ (f := Function.eval none),
        ← Measure.map_apply (measurable_pi_apply none) MeasurableSet.univ, hγ.marginal_eq none]
      exact measure_univ (μ := ν)⟩
    have hγ₁ : TauCeti.IsCoupling (γ.map f₁) (μ i₀) ν := ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hf₁]
      exact (Measure.map_map (measurable_pi_apply (some i₀)) measurable_fst).symm.trans
        (hγ.marginal_eq (some i₀)), by
      rw [Measure.snd, Measure.map_map measurable_snd hf₁]
      exact (Measure.map_map (measurable_pi_apply none) measurable_fst).symm.trans
        (hγ.marginal_eq none)⟩
    have hγ₂ : TauCeti.Measure.IsMultiCoupling (γ.map f₂).fst μ := ⟨fun i ↦
      (fst_map_eval γ hf₂ i).trans <|
        (Measure.map_map (measurable_pi_apply (some i)) measurable_fst).symm.trans
          (hγ.marginal_eq (some i))⟩
    have hc₁' : AEMeasurable c₁ (γ.map f₁) := hc₁ _ inferInstance
    have hf₁c : AEMeasurable (fun p ↦ c₁ (f₁ p)) γ :=
      hc₁'.comp_quasiMeasurePreserving (MeasurePreserving.quasiMeasurePreserving ⟨hf₁, rfl⟩)
    refine (add_le_add (TauCeti.transportCost_le_lintegral hγ₁ c₁)
      (freeMarginalTransportCost_le_lintegral hγ₂ c₂)).trans_eq ?_
    rw [lintegral_map' hc₁' hf₁.aemeasurable, lintegral_map' (hc₂ _ inferInstance) hf₂.aemeasurable]
    exact (lintegral_add_left' hf₁c (fun p ↦ c₂ (f₂ p))).symm
  · -- Step 2: Upper bound (≥): glue `π₁` and `π₂` via the conditional kernel of `π₁`.
    rw [TauCeti.transportCost_def, freeMarginalTransportCost_def]
    refine ENNReal.le_iInf₂_add_iInf₂ fun π₁ hπ₁ π₂ hπ₂ ↦ ?_
    have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
    have : IsProbabilityMeasure π₂ := isProbabilityMeasure_of_isMultiCoupling_fst hπ₂
    have : Nonempty Z := nonempty_of_isProbabilityMeasure ν
    let proj : (∀ i, X i) × Y → X i₀ := fun p ↦ p.1 i₀
    let κ : Kernel ((∀ i, X i) × Y) Z := π₁.condKernel.comap proj (by fun_prop)
    let g : ((∀ i, X i) × Y) × Z → (∀ j : Option ι, Option.elim' Z X j) × Y :=
      fun q ↦ (Option.rec (motive := fun k ↦ Option.elim' Z X k) q.2 q.1.1, q.1.2)
    have hg : Measurable g := (measurable_pi_iff.2 fun j ↦ by
      rcases j with _ | i
      · exact measurable_snd
      · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
    let γ : Measure ((∀ j : Option ι, Option.elim' Z X j) × Y) := (π₂ ⊗ₘ κ).map g
    -- Step 3: Check the projected marginals of `γ` and evaluate the sum integral.
    have hγ₁ : γ.map f₁ = π₁ := by
      dsimp only [γ]; rw [Measure.map_map hf₁ hg]
      change (π₂ ⊗ₘ κ).map (Prod.map proj id) = π₁
      exact map_prodMap_compProd_comap_condKernel π₂ π₁ (by fun_prop) <|
        (Measure.map_map (measurable_pi_apply i₀) measurable_fst).symm.trans
          ((hπ₂.marginal_eq i₀).trans hπ₁.fst_eq.symm)
    have hγ₂ : γ.map f₂ = π₂ := by
      dsimp only [γ]; rw [Measure.map_map hf₂ hg]; exact Measure.fst_compProd π₂ κ
    have hγmc : TauCeti.Measure.IsMultiCoupling γ.fst
        (Option.rec (motive := fun j ↦ Measure (Option.elim' Z X j)) ν μ) := ⟨fun j ↦ by
      rcases j with _ | i
      · exact (Measure.map_map (measurable_pi_apply none) measurable_fst).trans <|
          (Measure.map_map measurable_snd hf₁).symm.trans <|
            (congrArg Measure.snd hγ₁).trans hπ₁.snd_eq
      · exact (Measure.map_map (measurable_pi_apply (some i)) measurable_fst).trans <|
          (fst_map_eval γ hf₂ i).symm.trans <|
            (congrArg (fun m ↦ m.fst.map (Function.eval i)) hγ₂).trans (hπ₂.marginal_eq i)⟩
    have hc₁γ : AEMeasurable c₁ (γ.map f₁) := hγ₁.symm ▸ hc₁ π₁ inferInstance
    have hf₁c : AEMeasurable (fun p ↦ c₁ (f₁ p)) γ :=
      hc₁γ.comp_quasiMeasurePreserving (MeasurePreserving.quasiMeasurePreserving ⟨hf₁, rfl⟩)
    exact (freeMarginalTransportCost_le_lintegral hγmc _).trans_eq <|
      (lintegral_add_left' hf₁c (fun p ↦ c₂ (f₂ p))).trans <| by
        rw [← lintegral_map' hc₁γ hf₁.aemeasurable,
          ← lintegral_map' (hγ₂.symm ▸ hc₂ π₂ inferInstance) hf₂.aemeasurable, hγ₁, hγ₂]

/-- Sum of a two-marginal transport cost at `i₀` and a multi-marginal transport cost over `μ`. -/
theorem transportCost_add_multiTransportCost {ι : Type u} [Nonempty ι] {X : ι → Type v}
    {Z : Type v} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Z] [StandardBorelSpace Z]
    (i₀ : ι) (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure Z)
    [IsProbabilityMeasure ν] {c₁ : X i₀ × Z → ℝ≥0∞} {c₂ : (∀ i, X i) → ℝ≥0∞}
    (hc₁ : ∀ π : Measure (X i₀ × Z), IsProbabilityMeasure π → AEMeasurable c₁ π)
    (hc₂ : ∀ π : Measure (∀ i, X i), IsProbabilityMeasure π → AEMeasurable c₂ π) :
    TauCeti.transportCost c₁ (μ i₀) ν + multiTransportCost c₂ μ =
      multiTransportCost
        (fun x : ∀ j : Option ι, Option.elim' Z X j ↦
          c₁ (x (some i₀), x none) + c₂ fun i ↦ x (some i))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' Z X j)) ν μ) := by
  let c₂' : (∀ i, X i) × Unit → ℝ≥0∞ := fun p ↦ c₂ p.1
  rw [← freeMarginalTransportCost_punit_eq_multiTransportCost c₂' μ,
    ← freeMarginalTransportCost_punit_eq_multiTransportCost
      (fun p : (∀ j : Option ι, Option.elim' Z X j) × Unit ↦
        c₁ (p.1 (some i₀), p.1 none) + c₂' (fun i ↦ p.1 (some i), p.2))
      (Option.rec (motive := fun j ↦ Measure (Option.elim' Z X j)) ν μ)]
  exact transportCost_add_freeMarginalTransportCost i₀ μ ν hc₁ fun π _ ↦
    (hc₂ π.fst inferInstance).comp_quasiMeasurePreserving
      (MeasurePreserving.quasiMeasurePreserving ⟨measurable_fst, rfl⟩)

/-- Transport cost of a first-coordinate function reduces to `∫⁻ x, v x ∂μ`. -/
theorem transportCost_fst_eq_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v : X → ℝ≥0∞} (hv : AEMeasurable v μ) :
    TauCeti.transportCost (fun p : X × Y ↦ v p.1) μ ν = ∫⁻ x, v x ∂μ :=
  le_antisymm ((TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _).trans_eq
    ((TauCeti.isCoupling_prod μ ν).lintegral_comp_fst hv))
    (TauCeti.le_transportCost fun _ hπ ↦ (hπ.lintegral_comp_fst hv).ge)

/-- Transport cost of a second-coordinate function reduces to `∫⁻ y, w y ∂ν`. -/
theorem transportCost_snd_eq_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : Y → ℝ≥0∞} (hw : AEMeasurable w ν) :
    TauCeti.transportCost (fun p : X × Y ↦ w p.2) μ ν = ∫⁻ y, w y ∂ν := by
  rw [← TauCeti.transportCost_comp_swap μ ν]; exact transportCost_fst_eq_lintegral ν μ hw

/-- **Compositionality**: adding `∫⁻ x, v x ∂μ` and `TauCeti.transportCost c (μ.map l) ν` equals
`TauCeti.transportCost (fun p ↦ v p.1 + c (l p.1, p.2)) μ ν`. -/
theorem lintegral_add_transportCost_eq_transportCost {X Z Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) {v : X → ℝ≥0∞}
    (hv : AEMeasurable v μ) {l : X → Z} (hl : Measurable l) {c : Z × Y → ℝ≥0∞}
    (hc : ∀ π : Measure (Z × Y), IsProbabilityMeasure π → AEMeasurable c π) :
    ∫⁻ x, v x ∂μ + TauCeti.transportCost c (μ.map l) ν =
      TauCeti.transportCost (fun p : X × Y ↦ v p.1 + c (l p.1, p.2)) μ ν := by
  rw [← transportCost_map_left μ ν hl hc, TauCeti.transportCost_def,
    TauCeti.transportCost_def, ENNReal.add_iInf₂]
  refine iInf_congr fun π ↦ iInf_congr fun hπ ↦ ?_
  rw [← hπ.lintegral_comp_fst hv]
  exact (lintegral_add_left'
    (hv.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving) _).symm

end Compositionality

/-! ### Markov-kernel disintegration of free-marginal transport -/

section Disintegration

/-- **Disintegration**: for standard Borel `Y`, `freeMarginalTransportCost` equals the infimum
over multi-couplings `π` of `μ` and Markov kernels `κ` of `∫⁻ x, ∫⁻ y, c (x, y) ∂(κ x) ∂π`. -/
theorem freeMarginalTransportCost_disintegration {ι : Type*} [Nonempty ι] {X : ι → Type*}
    {Y : Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {c : (∀ i, X i) × Y → ℝ≥0∞}
    (hc : ∀ π : Measure ((∀ i, X i) × Y), IsProbabilityMeasure π → AEMeasurable c π) :
    freeMarginalTransportCost c μ =
      ⨅ (π : Measure (∀ i, X i)) (_ : TauCeti.Measure.IsMultiCoupling π μ)
        (κ : Kernel (∀ i, X i) Y) (_ : IsMarkovKernel κ), ∫⁻ x, ∫⁻ y, c (x, y) ∂(κ x) ∂π := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hno1 : ¬ ∃ π : Measure ((∀ i, X i) × Y), TauCeti.Measure.IsMultiCoupling π.fst μ :=
      fun ⟨π, hπ⟩ ↦ have := isProbabilityMeasure_of_isMultiCoupling_fst hπ
      hY.false (nonempty_of_isProbabilityMeasure π).some.2
    have hno2 (κ : Kernel (∀ i, X i) Y) : ¬ IsMarkovKernel κ := fun _ ↦
      hY.false (nonempty_of_isProbabilityMeasure
        (κ fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some)).some
    rw [freeMarginalTransportCost_eq_top_of_not_exists hno1]; simp [hno2]
  · refine le_antisymm (le_iInf₂ fun π' hπ' ↦ le_iInf₂ fun κ _ ↦ ?_)
      (le_freeMarginalTransportCost fun π hπ ↦ ?_)
    · have : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure (Classical.arbitrary ι)
      exact (freeMarginalTransportCost_le_lintegral (by rw [Measure.fst_compProd]; exact hπ')
        c).trans_eq (Measure.lintegral_compProd_of_aemeasurable (hc _ inferInstance))
    · have : IsProbabilityMeasure π := isProbabilityMeasure_of_isMultiCoupling_fst hπ
      exact (iInf_le_of_le π.fst <| iInf_le_of_le hπ <| iInf_le_of_le π.condKernel <|
        iInf_le _ (inferInstance : IsMarkovKernel π.condKernel)).trans_eq
        ((Measure.lintegral_compProd_of_aemeasurable
          ((Measure.disintegrate π π.condKernel).symm ▸ hc π ‹_›)).symm.trans
          (by rw [Measure.disintegrate]))

end Disintegration

/-! ### Non-vacuity and strict separation witnesses on ℝ -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: minimizing `edist (x 0) y ^ 2` at `δ₀` attains `0`. -/
theorem freeMarginalTransportCost_finTwo_dirac_zero :
    freeMarginalTransportCost (fun p : (Fin 2 → ℝ) × ℝ ↦ edist (p.1 0) p.2 ^ 2)
      (fun _ ↦ Measure.dirac (0 : ℝ)) = 0 := by
  let π₀ : Measure ((Fin 2 → ℝ) × ℝ) := Measure.dirac (fun _ ↦ 0, 0)
  exact le_antisymm ((freeMarginalTransportCost_le_lintegral (π := π₀) ⟨fun i ↦ by
    rw [Measure.fst, Measure.map_map (measurable_pi_apply i) measurable_fst,
      Measure.map_dirac' ((measurable_pi_apply i).comp measurable_fst)]; rfl⟩ _).trans_eq <|
    (lintegral_dirac' _ (by fun_prop)).trans (by simp)) zero_le

/-- Witness on `ℝ`: fixing the target marginal on `Option (Fin 2)` to `δ₁` gives cost `1`. -/
theorem multiTransportCost_optionFinTwo_dirac_one :
    multiTransportCost (fun q : Option (Fin 2) → ℝ ↦ edist (q (some 0)) (q none) ^ 2)
      (Option.elim' (Measure.dirac (1 : ℝ)) fun _ ↦ Measure.dirac (0 : ℝ)) = 1 := by
  let c₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ edist p.1 p.2 ^ 2
  have hc₂ : Measurable c₂ := measurable_edist.pow_const 2
  refine le_antisymm ?_ (le_multiTransportCost fun σ hσ ↦ ?_)
  · let x₀ : Option (Fin 2) → ℝ := Option.elim' (1 : ℝ) fun _ ↦ (0 : ℝ)
    exact (multiTransportCost_le_lintegral ⟨fun j ↦ by
      rw [Measure.map_dirac' (measurable_pi_apply j)]; cases j <;> rfl⟩ _).trans_eq <|
      (lintegral_dirac' x₀ (by fun_prop)).trans (by simp [x₀])
  · calc (1 : ℝ≥0∞) = TauCeti.transportCost c₂ (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
          rw [TauCeti.transportCost_dirac_dirac hc₂ 0 1]; simp [c₂]
      _ ≤ ∫⁻ p, c₂ p ∂(σ.map fun q ↦ (q (some 0), q none)) :=
          TauCeti.transportCost_le_lintegral (hσ.isCoupling_map_pair (some (0 : Fin 2)) none) c₂
      _ = ∫⁻ q, edist (q (some 0)) (q none) ^ 2 ∂σ := lintegral_map hc₂ (by fun_prop)

/-- Strict separation on `ℝ`: freeing the target marginal strictly reduces cost (`0 < 1`). -/
theorem freeMarginalTransportCost_finTwo_dirac_lt_multiTransportCost :
    freeMarginalTransportCost (fun p : (Fin 2 → ℝ) × ℝ ↦ edist (p.1 0) p.2 ^ 2)
        (fun _ ↦ Measure.dirac (0 : ℝ)) <
      multiTransportCost (fun q : Option (Fin 2) → ℝ ↦ edist (q (some 0)) (q none) ^ 2)
        (Option.elim' (Measure.dirac (1 : ℝ)) fun _ ↦ Measure.dirac (0 : ℝ)) := by
  rw [freeMarginalTransportCost_finTwo_dirac_zero, multiTransportCost_optionFinTwo_dirac_one]
  exact zero_lt_one

end Witnesses

end MeasureTheory

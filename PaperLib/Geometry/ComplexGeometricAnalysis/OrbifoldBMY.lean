/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldProof
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Langer's Logarithmic Orbifold Bogomolov–Miyaoka–Yau Inequality for Plane Line Arrangements

Canonical incidence combinatorics, blown-up rational Néron–Severi pairing, orbifold Euler and Chern
invariants, Langer $\mathbb{Q}$-effectiveness decomposition, projective point-line polarity, planar
affine embedding, and functorial subfield descent for weighted line arrangements
$(\mathbb{P}^2_K, \alpha \mathcal{A})$ on `ℙ K (Fin 3 → K)`, together with the proof of
`Projectivization.langer_orbifold_bogomolovMiyaokaYau` (Langer 2003), its consequences (Langer,
Bojanowski–Pokora, Hirzebruch 1983/1986, polarity, affine point configurations, subfield descent to
$\mathbb{R}, \mathbb{Q}$), triangle/quadrangle base cases, and characteristic-$2$ falsification.

## Main declarations

* `Projectivization.IsProjectiveLineArrangement`, `Projectivization.dualLine`,
  `Projectivization.pointMultiplicity`, `Projectivization.singularPoints`,
  `Projectivization.concurrencyCount`, `Projectivization.blownUpC1Sq`,
  `Projectivization.orbifoldEulerNumber`, `Projectivization.IsAdmissibleLangerWeight`,
  `Projectivization.SatisfiesLangerOrbifoldBMY`, `Projectivization.affineEmbed`,
  `Projectivization.baseChangeArrangement`,
  `Projectivization.satisfiesLangerOrbifoldBMY_of_ringHom`.
* `Projectivization.langer_orbifold_bogomolovMiyaokaYau`,
  `Projectivization.langer_orbifold_bogomolovMiyaokaYau_ineq`,
  `Projectivization.langer_concurrency_ineq_complex`,
  `Projectivization.bojanowskiPokora_quadratic_ineq_complex`,
  `Projectivization.bojanowskiPokora_ineq_complex`, `Projectivization.hirzebruch_1983_ineq_complex`,
  `Projectivization.hirzebruch_1986_ineq_complex`,
  `Projectivization.langer_point_polarity_ineqs_complex`,
  `Projectivization.langer_affine_point_ineqs_complex`,
  `Projectivization.satisfiesLangerOrbifoldBMY_of_ringHom_complex`,
  `Projectivization.satisfiesLangerOrbifoldBMY_real`,
  `Projectivization.satisfiesLangerOrbifoldBMY_rat`.
* `Projectivization.complex_triangle_langerBMY_witness`,
  `Projectivization.complex_quadrangle_langerBMY_witness`,
  `Projectivization.not_satisfiesLangerOrbifoldBMY_zmod_two`,
  `Projectivization.not_satisfiesLangerOrbifoldBMY_of_charTwo`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

private lemma card_filter_image_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {f : α → β} (hf : Set.InjOn f s) {p : β → Prop} {q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ a ∈ s, p (f a) ↔ q a) :
    ((s.image f).filter p).card = (s.filter q).card := by
  have heq : (s.image f).filter p = (s.filter q).image f := by
    ext b; simp only [Finset.mem_filter, Finset.mem_image]; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ⟨ha, (hpq a ha).mp hp⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hq⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (hpq a ha).mpr hq⟩
  rw [heq, Finset.card_image_of_injOn (hf.mono fun a ha ↦ (Finset.mem_filter.mp ha).1)]

/-! ### Part 1: Projective plane line arrangements, multiplicity spectra, and pair incidence -/

section Incidence

variable {K : Type*} [Field K]

/-- Predicate that every member of `𝒜` is a projective line in `ℙ K (Fin 3 → K)`. -/
def IsProjectiveLineArrangement (𝒜 : Finset (Subspace K (Fin 3 → K))) : Prop :=
  ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2
theorem isProjectiveLineArrangement_def (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    IsProjectiveLineArrangement 𝒜 ↔ ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2 := by rfl
@[simp, grind =] theorem isProjectiveLineArrangement_iff (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    IsProjectiveLineArrangement 𝒜 ↔ ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2 := by rfl

/-- The orthogonal projective line `a^⊥ ⊆ ℙ K (Fin 3 → K)` dual to `a : ℙ K (Fin 3 → K)`. -/
def dualLine (a : ℙ K (Fin 3 → K)) : Subspace K (Fin 3 → K) where
  carrier := {p | p.orthogonal a}
  mem_add' _ _ _ _ _ hva hwa := by
    induction a using ind with | h u hu =>
    rw [Set.mem_ofPred_eq, orthogonal_mk] at hva hwa ⊢; rw [add_dotProduct, hva, hwa, add_zero]
theorem dualLine_def (a : ℙ K (Fin 3 → K)) :
    (dualLine a : Set (ℙ K (Fin 3 → K))) = {p | p.orthogonal a} := by rfl
@[simp, grind =] theorem mem_dualLine_iff {a p : ℙ K (Fin 3 → K)} :
    p ∈ dualLine a ↔ p.orthogonal a := by rfl

/-- Every dual line `dualLine a` in `ℙ K (Fin 3 → K)` has underlying `K`-dimension `2`. -/
theorem finrank_submodule_dualLine (a : ℙ K (Fin 3 → K)) :
    Module.finrank K (dualLine a).submodule = 2 := by
  let f : (Fin 3 → K) →ₗ[K] K :=
    { toFun := (· ⬝ᵥ a.rep), map_add' := fun u v ↦ add_dotProduct u v a.rep,
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
  have hker : (dualLine a).submodule = LinearMap.ker f := by
    ext v; by_cases hv : v = 0
    · subst hv; simp
    · rw [Subspace.mem_submodule_iff _ hv, mem_dualLine_iff, LinearMap.mem_ker]
      conv_lhs => rw [← a.mk_rep]
      exact orthogonal_mk hv a.rep_ne_zero
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']; obtain ⟨i, hi⟩ := Function.ne_iff.mp a.rep_ne_zero; intro c
    refine ⟨Pi.single i (c * (a.rep i)⁻¹), ?_⟩
    change ∑ j : Fin 3, (Pi.single i (c * (a.rep i)⁻¹) : Fin 3 → K) j * a.rep j = c
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp [mul_assoc, inv_mul_cancel₀ hi]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hker] at hrn; omega

private lemma exists_ne_mem_of_finrank_two {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) : ∃ p q : ℙ K (Fin 3 → K), p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  let b := Module.finBasisOfFinrankEq K L.submodule hL
  have hv0 : (b 0 : Fin 3 → K) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hv1 : (b 1 : Fin 3 → K) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  refine ⟨mk K (b 0 : Fin 3 → K) hv0, mk K (b 1 : Fin 3 → K) hv1, fun heq ↦ ?_,
    (Subspace.mem_submodule_iff L hv0).mp (b 0).property, (Subspace.mem_submodule_iff L hv1).mp
        (b 1).property⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hv0 hv1).mp heq
  simpa using congrArg (fun x ↦ b.repr x 0) (Subtype.ext hc : c • b 1 = b 0)

/-- The projective polarity `a ↦ dualLine a` on `ℙ K (Fin 3 → K)` is injective. -/
theorem dualLine_injective : Function.Injective (dualLine (K := K)) := by
  intro a b hab
  obtain ⟨p, q, hpq, hpa, hqa⟩ := exists_ne_mem_of_finrank_two (finrank_submodule_dualLine a)
  exact (Configuration.ofField.eq_or_eq_of_orthogonal hpa hqa
    (mem_dualLine_iff.mp (hab ▸ hpa)) (mem_dualLine_iff.mp (hab ▸ hqa))).resolve_left hpq

/-- Every projective line in `ℙ K (Fin 3 → K)` is `dualLine a` for some `a`. -/
theorem exists_dualLine_eq_of_finrank_two {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) : ∃ a : ℙ K (Fin 3 → K), L = dualLine a := by
  let b := Module.finBasisOfFinrankEq K L.submodule hL
  have hli : LinearIndependent K ![(b 0 : Fin 3 → K), (b 1 : Fin 3 → K)] := by
    have hcomp : (![(b 0 : Fin 3 → K), (b 1 : Fin 3 → K)] : Fin 2 → Fin 3 → K) = Subtype.val ∘ b :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hcomp]; exact b.linearIndependent.map' L.submodule.subtype (Submodule.ker_subtype _)
  have hc := crossProduct_ne_zero_iff_linearIndependent.mpr hli
  refine ⟨mk K (crossProduct (b 0) (b 1)) hc, Subspace.submodule.injective <|
    Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) (hL.trans (finrank_submodule_dualLine _).symm)⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ Submodule.zero_mem _
  · have hcomb := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩); dsimp only at hcomb
    rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at hcomb
    rw [Subspace.mem_submodule_iff _ hx0, mem_dualLine_iff, orthogonal_mk hx0 hc, ← hcomb,
      add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]; simp

private lemma existsUnique_mem_of_finrank_two_ne {L₁ L₂ : Subspace K (Fin 3 → K)}
    (h₁ : Module.finrank K L₁.submodule = 2) (h₂ : Module.finrank K L₂.submodule = 2)
    (hne : L₁ ≠ L₂) : ∃! p : ℙ K (Fin 3 → K), p ∈ L₁ ∧ p ∈ L₂ := by
  have hlt : L₁.submodule < (L₁ ⊔ L₂).submodule :=
    lt_of_le_of_ne (Subspace.submodule.monotone le_sup_left) fun heq ↦ hne <|
      Subspace.submodule.injective <| (Submodule.eq_of_le_of_finrank_eq
        (heq ▸ Subspace.submodule.monotone le_sup_right) (h₂.trans h₁.symm)).symm
  have hgt : 2 < Module.finrank K (L₁ ⊔ L₂).submodule := h₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank K (L₁ ⊔ L₂).submodule ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L₁ ⊔ L₂).submodule
  have hinf : Module.finrank K (L₁ ⊓ L₂).submodule = 1 := by
    have := Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (L₁ ⊓ L₂).submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hinf; omega)
  refine ⟨mk K v hv0, (Subspace.mem_submodule_iff (L₁ ⊓ L₂) hv0).mp hv, fun q hq ↦ ?_⟩
  induction q using ind with | h w hw =>
  have hspan : K ∙ v = (L₁ ⊓ L₂).submodule := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0, hinf])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ (Subspace.mem_submodule_iff (L₁ ⊓ L₂) hw).mpr hq)
  exact (mk_eq_mk_iff' K w v hw hv0).mpr ⟨c, hc⟩

/-- Point multiplicity `m_𝒜(p) = |{L ∈ 𝒜 : p ∈ L}|` of a family `𝒜` at `p : ℙ K (Fin 3 → K)`. -/
noncomputable def pointMultiplicity (𝒜 : Finset (Subspace K (Fin 3 → K)))
    (p : ℙ K (Fin 3 → K)) : ℕ := by classical exact (𝒜.filter fun L ↦ p ∈ L).card
theorem pointMultiplicity_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (p : ℙ K (Fin 3 → K))
    [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p ∈ L] :
    pointMultiplicity 𝒜 p = (𝒜.filter fun L ↦ p ∈ L).card := by classical
  dsimp only [pointMultiplicity]; congr 1; ext L; simp

/-- The point multiplicity `pointMultiplicity 𝒜 p` never exceeds `𝒜.card`. -/
theorem pointMultiplicity_le_card (𝒜 : Finset (Subspace K (Fin 3 → K))) (p : ℙ K (Fin 3 → K)) :
    pointMultiplicity 𝒜 p ≤ 𝒜.card := by classical
  rw [pointMultiplicity_def]; exact Finset.card_filter_le _ _

/-- A point `p` has `pointMultiplicity 𝒜 p ≥ 2` iff it lies on two distinct subspaces in `𝒜`. -/
theorem two_le_pointMultiplicity_iff (𝒜 : Finset (Subspace K (Fin 3 → K))) (p : ℙ K (Fin 3 → K)) :
    2 ≤ pointMultiplicity 𝒜 p ↔ ∃ L₁ ∈ 𝒜, ∃ L₂ ∈ 𝒜, L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂ := by classical
  rw [pointMultiplicity_def, Nat.succ_le_iff, Finset.one_lt_card_iff]; constructor
  · rintro ⟨L₁, L₂, h₁, h₂, hne⟩; simp only [Finset.mem_filter] at h₁ h₂
    exact ⟨L₁, h₁.1, L₂, h₂.1, hne, h₁.2, h₂.2⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
    exact ⟨L₁, L₂, Finset.mem_filter.mpr ⟨hL₁, hp₁⟩, Finset.mem_filter.mpr ⟨hL₂, hp₂⟩, hne⟩

/-- Finite singular locus `Sing(𝒜) ⊆ ℙ K (Fin 3 → K)` of points on at least two lines of `𝒜`. -/
noncomputable def singularPoints (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    Finset (ℙ K (Fin 3 → K)) := by classical
  exact (𝒜.offDiag.filter fun p ↦ ∃! x : ℙ K (Fin 3 → K), x ∈ p.1 ∧ x ∈ p.2).image
    fun p ↦ if h : ∃! x : ℙ K (Fin 3 → K), x ∈ p.1 ∧ x ∈ p.2 then h.choose else
      mk K ![1, 0, 0] (by intro h0; simpa using congr_fun h0 0)

private lemma two_le_mult_of_mem_singularPoints {𝒜 : Finset (Subspace K (Fin 3 → K))}
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ singularPoints 𝒜) : 2 ≤ pointMultiplicity 𝒜 p := by classical
  simp only [singularPoints, Finset.mem_image, Finset.mem_filter,
    Finset.mem_offDiag] at hp
  rcases hp with ⟨⟨L₁, L₂⟩, ⟨⟨hL₁, hL₂, hne⟩, hu⟩, rfl⟩; simp only [hu, ↓reduceDIte]
  exact (two_le_pointMultiplicity_iff 𝒜 _).mpr ⟨L₁, hL₁, L₂, hL₂, hne, hu.choose_spec.1⟩

/-- For a line arrangement `𝒜`, `p ∈ singularPoints 𝒜` iff `2 ≤ pointMultiplicity 𝒜 p`. -/
theorem mem_singularPoints_iff {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (p : ℙ K (Fin 3 → K)) :
    p ∈ singularPoints 𝒜 ↔ 2 ≤ pointMultiplicity 𝒜 p := by classical
  refine ⟨two_le_mult_of_mem_singularPoints, fun h2 ↦ ?_⟩
  rcases (two_le_pointMultiplicity_iff 𝒜 p).mp h2 with ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
  have hu := existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
  simp only [singularPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨(L₁, L₂), ⟨⟨hL₁, hL₂, hne⟩, hu⟩, by
    simp only [hu, ↓reduceDIte]; exact hu.unique hu.choose_spec.1 ⟨hp₁, hp₂⟩⟩

/-- The `r`-fold concurrency count `t_r(𝒜) = |{p ∈ Sing(𝒜) : m_𝒜(p) = r}|`. -/
noncomputable def concurrencyCount (𝒜 : Finset (Subspace K (Fin 3 → K))) (r : ℕ) : ℕ :=
  ((singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = r).card
theorem concurrencyCount_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (r : ℕ) :
    concurrencyCount 𝒜 r =
      ((singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = r).card := by rfl

private lemma concurrencyCount_eq_zero_of_card_lt (𝒜 : Finset (Subspace K (Fin 3 → K)))
    {r : ℕ} (hr : 𝒜.card < r) : concurrencyCount 𝒜 r = 0 := by
  rw [concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hpr; have := pointMultiplicity_le_card 𝒜 p; omega

/-- Fiberwise summation over `singularPoints 𝒜` grouped by point multiplicity `r ∈ [2, |𝒜|]`. -/
theorem sum_singularPoints_eq_sum_concurrencyCount {M : Type*} [AddCommMonoid M]
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (f : ℕ → M) :
    ∑ p ∈ singularPoints 𝒜, f (pointMultiplicity 𝒜 p) =
      ∑ r ∈ Finset.Icc 2 𝒜.card, concurrencyCount 𝒜 r • f r := by
  have hmaps : ∀ p ∈ singularPoints 𝒜, pointMultiplicity 𝒜 p ∈ Finset.Icc 2 𝒜.card := fun p hp ↦
    Finset.mem_Icc.mpr ⟨two_le_mult_of_mem_singularPoints hp, pointMultiplicity_le_card 𝒜 p⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ congrArg f (Finset.mem_filter.mp hp).2,
      Finset.sum_const, concurrencyCount_def]

/-- Pair-incidence identity `∑_{r=2}^{|𝒜|} (r² - r) t_r(𝒜) = |𝒜|² - |𝒜|` over any field `K`. -/
theorem sum_sq_sub_mul_concurrencyCount {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    ∑ r ∈ Finset.Icc 2 𝒜.card, ((r : ℚ) ^ 2 - (r : ℚ)) * (concurrencyCount 𝒜 r : ℚ) =
      (𝒜.card : ℚ) ^ 2 - (𝒜.card : ℚ) := by classical
  let inter : Subspace K (Fin 3 → K) × Subspace K (Fin 3 → K) → ℙ K (Fin 3 → K) := fun pq ↦
    if h : ∃! x : ℙ K (Fin 3 → K), x ∈ pq.1 ∧ x ∈ pq.2 then h.choose else
      mk K ![1, 0, 0] (by intro h0; simpa using congr_fun h0 0)
  have hmaps : ∀ pq ∈ 𝒜.offDiag, inter pq ∈ singularPoints 𝒜 := by
    rintro ⟨L₁, L₂⟩ hpq; rcases Finset.mem_offDiag.mp hpq with ⟨hL₁, hL₂, hne⟩
    simp only [singularPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨(L₁, L₂), ⟨⟨hL₁, hL₂, hne⟩,
      existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne⟩, rfl⟩
  have hcard_off : ∀ s : Finset (Subspace K (Fin 3 → K)),
      (s.offDiag.card : ℚ) = (s.card : ℚ) ^ 2 - (s.card : ℚ) := fun s ↦ by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self s.card), Nat.cast_mul]; ring
  have hfib : ∀ p ∈ singularPoints 𝒜,
      (𝒜.offDiag.filter fun pq ↦ inter pq = p).card = (𝒜.filter fun L ↦ p ∈ L).offDiag.card := by
    intro p _; congr 1; ext ⟨L₁, L₂⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; constructor
    · rintro ⟨⟨hL₁, hL₂, hne⟩, hinter⟩
      have hu := existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
      have hm : inter (L₁, L₂) ∈ L₁ ∧ inter (L₁, L₂) ∈ L₂ := by
        simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1
      rw [hinter] at hm; exact ⟨⟨hL₁, hm.1⟩, ⟨hL₂, hm.2⟩, hne⟩
    · rintro ⟨⟨hL₁, hp₁⟩, ⟨hL₂, hp₂⟩, hne⟩
      have hu := existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
      exact ⟨⟨hL₁, hL₂, hne⟩, by
        simp only [inter, hu, ↓reduceDIte]; exact hu.unique hu.choose_spec.1 ⟨hp₁, hp₂⟩⟩
  have hq : (𝒜.card : ℚ) ^ 2 - (𝒜.card : ℚ) =
      ∑ p ∈ singularPoints 𝒜, ((pointMultiplicity 𝒜 p : ℚ) ^ 2 - (pointMultiplicity 𝒜 p : ℚ)) := by
    rw [← hcard_off 𝒜, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hcard_off, ← pointMultiplicity_def]
  rw [hq, sum_singularPoints_eq_sum_concurrencyCount (fun r ↦ (r : ℚ) ^ 2 - (r : ℚ))]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [nsmul_eq_mul, mul_comm]

/-! ### Part 2: Blown-up Néron–Severi pairing, orbifold invariants, and general position -/

/-- The `α`-blown-up locus `B_α(𝒜) = {p ∈ Sing(𝒜) : 2 < α * m_𝒜(p)}`. -/
noncomputable def blownUpLocus (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    Finset (ℙ K (Fin 3 → K)) :=
  (singularPoints 𝒜).filter fun p ↦ 2 < α * (pointMultiplicity 𝒜 p : ℚ)
theorem blownUpLocus_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    blownUpLocus 𝒜 α =
      (singularPoints 𝒜).filter fun p ↦ 2 < α * (pointMultiplicity 𝒜 p : ℚ) := by rfl
@[simp, grind =] theorem mem_blownUpLocus_iff (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (p : ℙ K (Fin 3 → K)) :
    p ∈ blownUpLocus 𝒜 α ↔ p ∈ singularPoints 𝒜 ∧ 2 < α * (pointMultiplicity 𝒜 p : ℚ) :=
  Finset.mem_filter

/-- The rational Néron–Severi intersection pairing on `ℚ × (blownUpLocus 𝒜 α → ℚ)`. -/
noncomputable def blownUpPairing (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    (ℚ × (blownUpLocus 𝒜 α → ℚ)) →ₗ[ℚ] (ℚ × (blownUpLocus 𝒜 α → ℚ)) →ₗ[ℚ] ℚ :=
  ((LinearMap.mul ℚ ℚ).comp (LinearMap.fst ℚ ℚ _)).compl₂ (LinearMap.fst ℚ ℚ _) -
    ∑ q : blownUpLocus 𝒜 α,
      (((LinearMap.mul ℚ ℚ).comp ((LinearMap.proj q).comp (LinearMap.snd ℚ ℚ _))).compl₂
        ((LinearMap.proj q).comp (LinearMap.snd ℚ ℚ _)))
@[simp, grind =] theorem blownUpPairing_apply (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (x y : ℚ × (blownUpLocus 𝒜 α → ℚ)) :
    blownUpPairing 𝒜 α x y = x.1 * y.1 - ∑ q : blownUpLocus 𝒜 α, x.2 q * y.2 q := by
  simp [blownUpPairing]
/-- Symmetry of the blown-up rational Néron–Severi pairing. -/
theorem blownUpPairing_symm (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (x y : ℚ × (blownUpLocus 𝒜 α → ℚ)) :
    blownUpPairing 𝒜 α x y = blownUpPairing 𝒜 α y x := by simp [mul_comm]

/-- Strict transform class `L̃ = (1, q ↦ -1_{q ∈ L})` on the blow-up along `blownUpLocus 𝒜 α`. -/
noncomputable def strictTransformClass (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (L : Subspace K (Fin 3 → K)) : ℚ × (blownUpLocus 𝒜 α → ℚ) := by
  classical exact (1, fun q ↦ if q.val ∈ L then -1 else 0)
theorem strictTransformClass_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (L : Subspace K (Fin 3 → K)) [DecidablePred (· ∈ L)] :
    strictTransformClass 𝒜 α L = (1, fun q ↦ if q.val ∈ L then -1 else 0) :=
  Prod.ext rfl (funext fun q ↦ by classical simp [strictTransformClass])

/-- Blown-up log-canonical `ℚ`-divisor class `K_Y + Δ_α = (α|𝒜| - 3, q ↦ 2 - α m_𝒜(q))`. -/
noncomputable def logCanonicalClass (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    ℚ × (blownUpLocus 𝒜 α → ℚ) :=
  (α * (𝒜.card : ℚ) - 3, fun q ↦ 2 - α * (pointMultiplicity 𝒜 q.val : ℚ))
theorem logCanonicalClass_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    logCanonicalClass 𝒜 α =
      (α * (𝒜.card : ℚ) - 3, fun q ↦ 2 - α * (pointMultiplicity 𝒜 q.val : ℚ)) := by rfl
@[simp, grind =] theorem logCanonicalClass_fst (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    (logCanonicalClass 𝒜 α).1 = α * (𝒜.card : ℚ) - 3 := by rfl
@[simp, grind =] theorem logCanonicalClass_snd (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ)
    (q : blownUpLocus 𝒜 α) : (logCanonicalClass 𝒜 α).2 q =
        2 - α * (pointMultiplicity 𝒜 q.val : ℚ) :=
  by rfl

/-- Local Chern self-intersection drop `δ_{c₁²}(r, α)` at multiplicity `r`. -/
def localChernDrop (r : ℕ) (α : ℚ) : ℚ :=
  if (r : ℚ) * α ≤ 2 then 0 else ((r : ℚ) * α - 2) ^ 2
theorem localChernDrop_def (r : ℕ) (α : ℚ) :
    localChernDrop r α = if (r : ℚ) * α ≤ 2 then 0 else ((r : ℚ) * α - 2) ^ 2 := by rfl
/-- Local logarithmic orbifold Euler contribution `e_loc(r, α)` at multiplicity `r`. -/
def localOrbifoldEuler (r : ℕ) (α : ℚ) : ℚ :=
  if (r : ℚ) * α ≤ 2 then (2 - (r : ℚ) * α) ^ 2 / 4 else 0
theorem localOrbifoldEuler_def (r : ℕ) (α : ℚ) :
    localOrbifoldEuler r α = if (r : ℚ) * α ≤ 2 then (2 - (r : ℚ) * α) ^ 2 / 4 else 0 := by rfl
/-- Two-regime Langer concurrency weight `w_Langer(r, α)` appearing in `3 e_orb - c₁²`. -/
def langerWeight (r : ℕ) (α : ℚ) : ℚ :=
  if (r : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (r : ℚ) - (r : ℚ) ^ 2)
  else 1 - α * (r : ℚ) + α ^ 2 * (r : ℚ)
theorem langerWeight_def (r : ℕ) (α : ℚ) :
    langerWeight r α = if (r : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (r : ℚ) - (r : ℚ) ^ 2)
      else 1 - α * (r : ℚ) + α ^ 2 * (r : ℚ) := by rfl
/-- Blown-up log-canonical Chern self-intersection `c₁²(Y, Δ_α) = (K_Y + Δ_α)²`. -/
noncomputable def blownUpC1Sq (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) : ℚ :=
  blownUpPairing 𝒜 α (logCanonicalClass 𝒜 α) (logCanonicalClass 𝒜 α)
theorem blownUpC1Sq_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    blownUpC1Sq 𝒜 α = blownUpPairing 𝒜 α (logCanonicalClass 𝒜 α) (logCanonicalClass 𝒜 α) := by rfl
/-- Global logarithmic orbifold Euler number `e_orb(Y, Δ_α)` of `(ℙ²_K, α𝒜)`. -/
noncomputable def orbifoldEulerNumber (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) : ℚ :=
  3 - 2 * (𝒜.card : ℚ) * α + ∑ r ∈ Finset.Icc 2 𝒜.card,
    (α * (r : ℚ) - 1 + localOrbifoldEuler r α) * (concurrencyCount 𝒜 r : ℚ)
theorem orbifoldEulerNumber_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    orbifoldEulerNumber 𝒜 α = 3 - 2 * (𝒜.card : ℚ) * α + ∑ r ∈ Finset.Icc 2 𝒜.card,
      (α * (r : ℚ) - 1 + localOrbifoldEuler r α) * (concurrencyCount 𝒜 r : ℚ) := by rfl

/-- Explicit concurrency-sum expansion of `blownUpC1Sq 𝒜 α`. -/
theorem blownUpC1Sq_eq_sum (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    blownUpC1Sq 𝒜 α = (α * (𝒜.card : ℚ) - 3) ^ 2 -
      ∑ r ∈ Finset.Icc 2 𝒜.card, localChernDrop r α * (concurrencyCount 𝒜 r : ℚ) := by
  rw [blownUpC1Sq_def, blownUpPairing_apply]
  simp only [logCanonicalClass_fst, logCanonicalClass_snd, ← sq]; congr 1
  rw [Finset.sum_coe_sort (blownUpLocus 𝒜 α) (fun p ↦ (2 - α * (pointMultiplicity 𝒜 p : ℚ)) ^ 2),
    blownUpLocus_def, Finset.sum_filter]
  have hpt : ∀ p ∈ singularPoints 𝒜, (if 2 < α * (pointMultiplicity 𝒜 p : ℚ) then
        (2 - α * (pointMultiplicity 𝒜 p : ℚ)) ^ 2 else 0) =
      localChernDrop (pointMultiplicity 𝒜 p) α := fun p _ ↦ by
    rw [localChernDrop_def]; by_cases hle : (pointMultiplicity 𝒜 p : ℚ) * α ≤ 2
    · simp only [(by linarith : ¬(2 : ℚ) < α * (pointMultiplicity 𝒜 p : ℚ)), hle, ↓reduceIte]
    · simp only [(by linarith : (2 : ℚ) < α * (pointMultiplicity 𝒜 p : ℚ)), hle, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hpt, sum_singularPoints_eq_sum_concurrencyCount (localChernDrop · α)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [nsmul_eq_mul, mul_comm]

/-- Master discrepancy identity `3 e_orb(Y, Δ_α) - c₁²(Y, Δ_α) = -α²|𝒜| + ∑ w_Langer(r, α) t_r(𝒜)`.
-/
theorem three_mul_orbifoldEulerNumber_sub_blownUpC1Sq {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (α : ℚ) :
    3 * orbifoldEulerNumber 𝒜 α - blownUpC1Sq 𝒜 α = -α ^ 2 * (𝒜.card : ℚ) +
      ∑ r ∈ Finset.Icc 2 𝒜.card, langerWeight r α * (concurrencyCount 𝒜 r : ℚ) := by
  rw [orbifoldEulerNumber_def, blownUpC1Sq_eq_sum]
  have hpair := congrArg (α ^ 2 * ·) (sum_sq_sub_mul_concurrencyCount h𝒜)
  rw [Finset.mul_sum] at hpair
  have hcomb : ∑ r ∈ Finset.Icc 2 𝒜.card, (3 * ((α * (r : ℚ) - 1 + localOrbifoldEuler r α) *
        (concurrencyCount 𝒜 r : ℚ)) + localChernDrop r α * (concurrencyCount 𝒜 r : ℚ) -
        α ^ 2 * (((r : ℚ) ^ 2 - (r : ℚ)) * (concurrencyCount 𝒜 r : ℚ))) =
      ∑ r ∈ Finset.Icc 2 𝒜.card, langerWeight r α * (concurrencyCount 𝒜 r : ℚ) :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [localOrbifoldEuler_def, localChernDrop_def, langerWeight_def]; split_ifs <;> ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hcomb; linarith

/-- Admissibility predicate for a rational boundary weight `α ∈ [0, 1]` on `𝒜`. -/
def IsAdmissibleLangerWeight (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 3 ≤ α * (𝒜.card : ℚ) ∧
    ∀ p : ℙ K (Fin 3 → K), 1 ≤ α * ((𝒜.card : ℚ) - (pointMultiplicity 𝒜 p : ℚ))
theorem isAdmissibleLangerWeight_def (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    IsAdmissibleLangerWeight 𝒜 α ↔ 0 ≤ α ∧ α ≤ 1 ∧ 3 ≤ α * (𝒜.card : ℚ) ∧
      ∀ p : ℙ K (Fin 3 → K), 1 ≤ α * ((𝒜.card : ℚ) - (pointMultiplicity 𝒜 p : ℚ)) := by rfl
@[simp, grind =]
theorem isAdmissibleLangerWeight_iff (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ) :
    IsAdmissibleLangerWeight 𝒜 α ↔ 0 ≤ α ∧ α ≤ 1 ∧ 3 ≤ α * (𝒜.card : ℚ) ∧
      ∀ p : ℙ K (Fin 3 → K), 1 ≤ α * ((𝒜.card : ℚ) - (pointMultiplicity 𝒜 p : ℚ)) := by rfl

private lemma sum_ite_mem_eq_card_filter_mul (S : Finset (Subspace K (Fin 3 → K)))
    (p₀ : ℙ K (Fin 3 → K)) (c₁ c₂ : ℚ) [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p₀ ∈ L] :
    ∑ L ∈ S, (if p₀ ∈ L then c₁ else c₂) =
      ((S.filter fun L ↦ p₀ ∈ L).card : ℚ) * c₁ + ((S.filter fun L ↦ p₀ ∉ L).card : ℚ) * c₂ := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun L ↦ p₀ ∈ L)]; congr 1
  · rw [Finset.sum_congr rfl (g := fun _ ↦ c₁) fun _ hL ↦ by simp [(Finset.mem_filter.mp hL).2],
      Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ c₂) fun _ hL ↦ by simp [(Finset.mem_filter.mp hL).2],
      Finset.sum_const, nsmul_eq_mul]
private lemma card_filter_notMem_eq_sub_mult (𝒜 : Finset (Subspace K (Fin 3 → K)))
    (p₀ : ℙ K (Fin 3 → K)) [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p₀ ∈ L] :
    ((𝒜.filter fun L ↦ p₀ ∉ L).card : ℚ) = (𝒜.card : ℚ) - (pointMultiplicity 𝒜 p₀ : ℚ) := by
  have hq : ((𝒜.filter fun L ↦ p₀ ∈ L).card : ℚ) + ((𝒜.filter fun L ↦ p₀ ∉ L).card : ℚ) =
      (𝒜.card : ℚ) := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := 𝒜) (p₀ ∈ ·)
  rw [← pointMultiplicity_def] at hq; linarith

/-- **Langer's `ℚ`-effectiveness decomposition**: for any projective line arrangement `𝒜` over any
field `K` and any admissible weight `α`, `logCanonicalClass 𝒜 α` decomposes as a nonnegative
rational combination of strict transforms and exceptional divisors. -/
theorem exists_effective_decomposition_logCanonicalClass {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) {α : ℚ} (hα : IsAdmissibleLangerWeight 𝒜 α) :
    ∃ (w : Subspace K (Fin 3 → K) → ℚ) (e : blownUpLocus 𝒜 α → ℚ),
      (∀ L ∈ 𝒜, 0 ≤ w L) ∧ (∀ q : blownUpLocus 𝒜 α, 0 ≤ e q) ∧
      logCanonicalClass 𝒜 α = (∑ L ∈ 𝒜, w L • strictTransformClass 𝒜 α L) + (0, e) := by classical
  have hx : ∃ x : Subspace K (Fin 3 → K) → ℚ, (∀ L ∈ 𝒜, x L ≤ α) ∧ (∑ L ∈ 𝒜, x L = 3) ∧
      ∀ q : blownUpLocus 𝒜 α, ∑ L ∈ 𝒜.filter (fun L ↦ q.val ∈ L), x L ≤ 2 := by
    rcases hα with ⟨hα0, hα1, h3, hgap⟩
    by_cases hhigh : ∃ p₀ ∈ singularPoints 𝒜, 2 * 𝒜.card < 3 * pointMultiplicity 𝒜 p₀
    · rcases hhigh with ⟨p₀, hp₀_sing, hp₀⟩
      have hr_q : (2 : ℚ) ≤ (pointMultiplicity 𝒜 p₀ : ℚ) := by
        exact_mod_cast (mem_singularPoints_iff h𝒜 p₀).mp hp₀_sing
      have hr_pos : (0 : ℚ) < (pointMultiplicity 𝒜 p₀ : ℚ) := by linarith
      have hp₀_q : 2 * (𝒜.card : ℚ) < 3 * (pointMultiplicity 𝒜 p₀ : ℚ) := by exact_mod_cast hp₀
      have hm_pos : (0 : ℚ) < (𝒜.card : ℚ) - (pointMultiplicity 𝒜 p₀ : ℚ) := by
        by_contra hle; linarith [hgap p₀, mul_nonpos_of_nonneg_of_nonpos hα0
          (by linarith : (𝒜.card : ℚ) - (pointMultiplicity 𝒜 p₀ : ℚ) ≤ 0)]
      let c₁ : ℚ := 2 / (pointMultiplicity 𝒜 p₀ : ℚ)
      let c₂ : ℚ := 1 / ((𝒜.card : ℚ) - (pointMultiplicity 𝒜 p₀ : ℚ))
      refine ⟨fun L ↦ if p₀ ∈ L then c₁ else c₂, fun L _ ↦ ?_, ?_, fun q ↦ ?_⟩
      · dsimp only; split_ifs
        · exact (div_le_iff₀ hr_pos).mpr (by nlinarith)
        · exact (div_le_iff₀ hm_pos).mpr (by linarith [hgap p₀])
      · rw [sum_ite_mem_eq_card_filter_mul 𝒜 p₀ c₁ c₂, ← pointMultiplicity_def,
          card_filter_notMem_eq_sub_mult]
        simp only [c₁, c₂, mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hm_pos.ne']; norm_num
      · let F := 𝒜.filter fun L ↦ q.val ∈ L; rw [sum_ite_mem_eq_card_filter_mul F]
        by_cases hqp : q.val = p₀
        · subst hqp
          rw [show (F.filter fun L ↦ q.val ∈ L) = F by ext L; simp [F],
            show (F.filter fun L ↦ q.val ∉ L) = ∅ by ext L; simp [F], ← pointMultiplicity_def]
          simp only [c₁, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero,
            mul_div_cancel₀ _ hr_pos.ne', le_rfl]
        · have hsub1 : ((F.filter fun L ↦ p₀ ∈ L).card : ℚ) ≤ 1 := by
            exact_mod_cast (Finset.card_le_one_iff.mpr fun {L₁ L₂} h₁ h₂ ↦ by
              simp only [F, Finset.mem_filter] at h₁ h₂; by_contra hne
              exact hqp ((existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ h₁.1.1) (h𝒜 L₂ h₂.1.1)
                hne).unique ⟨h₁.1.2, h₂.1.2⟩ ⟨h₁.2, h₂.2⟩))
          have hle_out : ((F.filter fun L ↦ p₀ ∉ L).card : ℚ) ≤
              (𝒜.card : ℚ) - (pointMultiplicity 𝒜 p₀ : ℚ) := by
            rw [← card_filter_notMem_eq_sub_mult]
            exact_mod_cast Finset.card_le_card fun L hL ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1, (Finset.mem_filter.mp hL).2⟩
          have hc1 : c₁ ≤ 1 := (div_le_iff₀ hr_pos).mpr (by linarith)
          have hc2 : ((F.filter fun L ↦ p₀ ∉ L).card : ℚ) * c₂ ≤ 1 := by
            simpa only [c₂, mul_div_cancel₀ _ hm_pos.ne'] using
              mul_le_mul_of_nonneg_right hle_out (by positivity : 0 ≤ c₂)
          nlinarith [(by positivity : 0 ≤ c₁)]
    · push Not at hhigh; have hd_pos : (0 : ℚ) < (𝒜.card : ℚ) := by nlinarith
      refine ⟨fun _ ↦ 3 / (𝒜.card : ℚ), fun _ _ ↦ (div_le_iff₀ hd_pos).mpr (by linarith),
        by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne'], fun q ↦ ?_⟩
      have hle_q : 3 * (pointMultiplicity 𝒜 q.val : ℚ) ≤ 2 * (𝒜.card : ℚ) := by
        exact_mod_cast hhigh q.val ((mem_blownUpLocus_iff 𝒜 α q.val).mp q.property).1
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hd_pos,
        ← pointMultiplicity_def]; linarith
  obtain ⟨x, hx_le, hx_sum, hx_pt⟩ := hx
  refine ⟨fun L ↦ α - x L, fun q ↦ 2 - ∑ L ∈ 𝒜.filter (fun L ↦ q.val ∈ L), x L,
    fun L hL ↦ sub_nonneg.mpr (hx_le L hL), fun q ↦ sub_nonneg.mpr (hx_pt q), ?_⟩
  ext
  · simp only [logCanonicalClass_fst, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      strictTransformClass_def, smul_eq_mul, mul_one, add_zero, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hx_sum]; ring
  · rename_i q
    simp only [logCanonicalClass_snd, Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply,
      Prod.smul_snd, strictTransformClass_def, Pi.smul_apply, smul_eq_mul, mul_ite, mul_neg,
      mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← pointMultiplicity_def]; ring

/-- Closed-form discrepancy `3 e_orb - c₁² = α²|𝒜|(|𝒜| - 3)/2` for general-position line
arrangements (`m_𝒜(p) ≤ 2` everywhere) over any field `K`. -/
theorem three_mul_orbifoldEulerNumber_sub_blownUpC1Sq_of_le_two
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hle2 : ∀ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p ≤ 2) {α : ℚ} (hα1 : α ≤ 1) :
    3 * orbifoldEulerNumber 𝒜 α - blownUpC1Sq 𝒜 α =
      α ^ 2 * (𝒜.card : ℚ) * ((𝒜.card : ℚ) - 3) / 2 := by
  rw [three_mul_orbifoldEulerNumber_sub_blownUpC1Sq h𝒜 α]
  rcases lt_or_ge 𝒜.card 2 with hd2 | hd2
  · interval_cases hcard : 𝒜.card <;> simp; ring
  · have hsingle : ∀ f : ℕ → ℚ, (∑ r ∈ Finset.Icc 2 𝒜.card, f r * (concurrencyCount 𝒜 r : ℚ)) =
        f 2 * (concurrencyCount 𝒜 2 : ℚ) := fun f ↦ Finset.sum_eq_single 2
      (fun r hr hne ↦ by
        have hz : concurrencyCount 𝒜 r = 0 := by
          rw [concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hpr; have := hle2 p; have := (Finset.mem_Icc.mp hr).1; omega
        simp [hz]) (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, hd2⟩)))
    have hsum1 := hsingle (fun r ↦ (r : ℚ) ^ 2 - (r : ℚ)); have hsum2 := hsingle (langerWeight · α)
    have hpair := sum_sq_sub_mul_concurrencyCount h𝒜
    have ht2 : (concurrencyCount 𝒜 2 : ℚ) = ((𝒜.card : ℚ) ^ 2 - (𝒜.card : ℚ)) / 2 := by
      norm_num at hsum1; linarith
    have hw2 : langerWeight 2 α = α ^ 2 := by
      simp only [langerWeight_def, Nat.cast_ofNat, (by linarith : (2 : ℚ) * α ≤ 2), ↓reduceIte]
      ring
    rw [hsum2, hw2, ht2]; ring

/-- Unconditional general-position orbifold Bogomolov–Miyaoka–Yau inequality over every field `K`
when `|𝒜| ≥ 3`, `m_𝒜(p) ≤ 2` everywhere, and `α ≤ 1`. -/
theorem blownUpC1Sq_le_three_mul_orbifoldEulerNumber_of_le_two
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hd3 : 3 ≤ 𝒜.card) (hle2 : ∀ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p ≤ 2)
    {α : ℚ} (hα1 : α ≤ 1) : blownUpC1Sq 𝒜 α ≤ 3 * orbifoldEulerNumber 𝒜 α := by
  have hd_q : (3 : ℚ) ≤ (𝒜.card : ℚ) := by exact_mod_cast hd3
  have hsub := three_mul_orbifoldEulerNumber_sub_blownUpC1Sq_of_le_two h𝒜 hle2 hα1
  have : 0 ≤ (𝒜.card : ℚ) - 3 := by linarith
  linarith [(by positivity : 0 ≤ α ^ 2 * (𝒜.card : ℚ) * ((𝒜.card : ℚ) - 3) / 2)]

end Incidence

/-! ### Part 3: Concurrency equivalences and `SatisfiesLangerOrbifoldBMY` deductions -/

/-- Parametric predicate that `ℙ K (Fin 3 → K)` satisfies Langer's logarithmic orbifold
Bogomolov–Miyaoka–Yau inequality `c₁²(Y, Δ_α) ≤ 3 e_orb(Y, Δ_α)`. -/
def SatisfiesLangerOrbifoldBMY (K : Type*) [Field K] : Prop :=
  ∀ (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ),
    IsProjectiveLineArrangement 𝒜 → IsAdmissibleLangerWeight 𝒜 α →
      blownUpC1Sq 𝒜 α ≤ 3 * orbifoldEulerNumber 𝒜 α
theorem satisfiesLangerOrbifoldBMY_def (K : Type*) [Field K] :
    SatisfiesLangerOrbifoldBMY K ↔ ∀ (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ),
      IsProjectiveLineArrangement 𝒜 → IsAdmissibleLangerWeight 𝒜 α →
        blownUpC1Sq 𝒜 α ≤ 3 * orbifoldEulerNumber 𝒜 α := by rfl
@[simp, grind =]
theorem satisfiesLangerOrbifoldBMY_iff (K : Type*) [Field K] :
    SatisfiesLangerOrbifoldBMY K ↔ ∀ (𝒜 : Finset (Subspace K (Fin 3 → K))) (α : ℚ),
      IsProjectiveLineArrangement 𝒜 → IsAdmissibleLangerWeight 𝒜 α →
        blownUpC1Sq 𝒜 α ≤ 3 * orbifoldEulerNumber 𝒜 α := by rfl

section ConcurrencyAndPolarity

variable {K : Type*} [Field K]

private lemma sum_Icc_two_eq_head_add_tail {d : ℕ} (hd : 4 ≤ d) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 2 d, g k = g 2 + g 3 + g 4 + ∑ k ∈ Finset.Icc 5 d, g k := by
  have hsplit : Finset.Icc 2 d = ({2, 3, 4} : Finset ℕ) ∪ Finset.Icc 5 d := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1; rw [Finset.mem_Icc] at h2; omega),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- Equivalence between the Bojanowski–Pokora and quadratic concurrency inequalities. -/
theorem bojanowskiPokora_iff_quadratic_concurrency (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    ((𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card,
          ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) ≤
        (concurrencyCount 𝒜 2 : ℚ) + (3 / 4 : ℚ) * (concurrencyCount 𝒜 3 : ℚ)) ↔
      4 * (𝒜.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 𝒜.card,
        (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ) := by
  have hdecomp : ∑ k ∈ Finset.Icc 2 𝒜.card,
        (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ) =
      4 * (concurrencyCount 𝒜 2 : ℚ) + 3 * (concurrencyCount 𝒜 3 : ℚ) -
        4 * ∑ k ∈ Finset.Icc 5 𝒜.card,
          ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) := by
    rcases lt_or_ge 𝒜.card 4 with hd4 | hd4
    · interval_cases hcard : 𝒜.card
      · simp [concurrencyCount_eq_zero_of_card_lt 𝒜 (by omega : 𝒜.card < 2),
          concurrencyCount_eq_zero_of_card_lt 𝒜 (by omega : 𝒜.card < 3)]
      · simp [concurrencyCount_eq_zero_of_card_lt 𝒜 (by omega : 𝒜.card < 2),
          concurrencyCount_eq_zero_of_card_lt 𝒜 (by omega : 𝒜.card < 3)]
      · rw [(by decide : Finset.Icc 2 2 = {2}), (by decide : Finset.Icc 5 2 = ∅),
          Finset.sum_singleton, Finset.sum_empty,
          concurrencyCount_eq_zero_of_card_lt 𝒜 (by omega : 𝒜.card < 3)]; norm_num
      · rw [(by decide : Finset.Icc 2 3 = {2, 3}), (by decide : Finset.Icc 5 3 = ∅),
          Finset.sum_pair (by decide), Finset.sum_empty]; ring
    · rw [sum_Icc_two_eq_head_add_tail hd4, Finset.mul_sum]
      have htail : ∑ k ∈ Finset.Icc 5 𝒜.card,
            4 * (((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ)) =
          -∑ k ∈ Finset.Icc 5 𝒜.card,
            (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      norm_num at htail ⊢; linarith
  rw [hdecomp]; constructor <;> intro h <;> linarith

/-- Equivalence between the quadratic concurrency bound and Langer's concurrency inequality. -/
theorem quadratic_concurrency_iff_langer_concurrency {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    (4 * (𝒜.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 𝒜.card,
        (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ)) ↔
      (𝒜.card : ℚ) * ((𝒜.card : ℚ) + 3) / 3 ≤
        ∑ k ∈ Finset.Icc 2 𝒜.card, (k : ℚ) * (concurrencyCount 𝒜 k : ℚ) := by
  have hpair := sum_sq_sub_mul_concurrencyCount h𝒜
  have hadd : (∑ k ∈ Finset.Icc 2 𝒜.card,
        (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ)) +
      (∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ)) =
      3 * ∑ k ∈ Finset.Icc 2 𝒜.card, (k : ℚ) * (concurrencyCount 𝒜 k : ℚ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  constructor <;> intro h <;> linarith [hpair, hadd]

private lemma alpha_sq_mul_card_le_sum_of_bmy (hBMY : SatisfiesLangerOrbifoldBMY K)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {α : ℚ} (hα : IsAdmissibleLangerWeight 𝒜 α) :
    α ^ 2 * (𝒜.card : ℚ) ≤
      ∑ r ∈ Finset.Icc 2 𝒜.card, langerWeight r α * (concurrencyCount 𝒜 r : ℚ) := by
  have h0 := sub_nonneg.mpr (hBMY 𝒜 α h𝒜 hα)
  rw [three_mul_orbifoldEulerNumber_sub_blownUpC1Sq h𝒜 α] at h0; linarith
private lemma exists_pt_mult_ge_one {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hcard : 1 ≤ 𝒜.card) :
    ∃ p : ℙ K (Fin 3 → K), 1 ≤ pointMultiplicity 𝒜 p := by classical
  rcases Finset.card_pos.mp (by omega : 0 < 𝒜.card) with ⟨L, hL⟩
  obtain ⟨p, _, _, hp, _⟩ := exists_ne_mem_of_finrank_two (h𝒜 L hL)
  exact ⟨p, by
    rw [pointMultiplicity_def]; exact Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hp⟩⟩⟩
private lemma exists_pt_mult_ge_two {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.card) :
    ∃ p : ℙ K (Fin 3 → K), 2 ≤ pointMultiplicity 𝒜 p := by
  rcases Finset.one_lt_card_iff.mp (by omega : 1 < 𝒜.card) with ⟨L₁, L₂, hL₁, hL₂, hne⟩
  rcases existsUnique_mem_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne with ⟨p, hp, _⟩
  exact ⟨p, (two_le_pointMultiplicity_iff 𝒜 p).mpr ⟨L₁, hL₁, L₂, hL₂, hne, hp.1, hp.2⟩⟩

/-- Bojanowski–Pokora quadratic concurrency inequality from `SatisfiesLangerOrbifoldBMY K`. -/
theorem bojanowskiPokora_quadratic_ineq_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    4 * (𝒜.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 𝒜.card,
      (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ) := by
  rcases lt_or_ge 𝒜.card 3 with hd3 | hd3
  · interval_cases hcard : 𝒜.card
    · simp
    · rcases exists_pt_mult_ge_one h𝒜 (by omega) with ⟨p, hp⟩; have := hmult p; omega
    · rcases exists_pt_mult_ge_two h𝒜 (by omega) with ⟨p, hp⟩; have := hmult p; omega
  · have hd_q : (3 : ℚ) ≤ (𝒜.card : ℚ) := by exact_mod_cast hd3
    have hd_pos : (0 : ℚ) < (𝒜.card : ℚ) := by linarith
    let α : ℚ := 3 / (𝒜.card : ℚ)
    have hadm : IsAdmissibleLangerWeight 𝒜 α :=
      ⟨by positivity, (div_le_iff₀ hd_pos).mpr (by linarith),
        by simp [α, div_mul_cancel₀ _ hd_pos.ne'], fun p ↦ by
          have : 3 * (pointMultiplicity 𝒜 p : ℚ) ≤ 2 * (𝒜.card : ℚ) := by exact_mod_cast hmult p
          simp only [α, div_mul_eq_mul_div, le_div_iff₀ hd_pos]; linarith⟩
    have hgen := alpha_sq_mul_card_le_sum_of_bmy hBMY h𝒜 hadm
    have hsimp : ∑ r ∈ Finset.Icc 2 𝒜.card, langerWeight r α * (concurrencyCount 𝒜 r : ℚ) =
        (α ^ 2 / 4) * ∑ r ∈ Finset.Icc 2 𝒜.card,
          (4 * (r : ℚ) - (r : ℚ) ^ 2) * (concurrencyCount 𝒜 r : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases ht : concurrencyCount 𝒜 r = 0
      · simp [ht]
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero ht) with ⟨p, hp⟩
        have : 3 * (pointMultiplicity 𝒜 p : ℚ) ≤ 2 * (𝒜.card : ℚ) := by exact_mod_cast hmult p
        have hrα : (r : ℚ) * α ≤ 2 := by
          rw [← (Finset.mem_filter.mp hp).2]
          simp only [α, ← mul_div_assoc, div_le_iff₀ hd_pos]; linarith
        simp only [langerWeight_def, hrα, ↓reduceIte]; ring
    rw [hsimp] at hgen; nlinarith [(by positivity : 0 < α ^ 2 / 4)]

/-- Bojanowski–Pokora line-arrangement inequality from `SatisfiesLangerOrbifoldBMY K`. -/
theorem bojanowskiPokora_ineq_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card,
        ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (3 / 4 : ℚ) * (concurrencyCount 𝒜 3 : ℚ) :=
  (bojanowskiPokora_iff_quadratic_concurrency 𝒜).mpr
    (bojanowskiPokora_quadratic_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 hmult)

/-- Langer's concurrency inequality `∑ k t_k ≥ d(d + 3)/3` from `SatisfiesLangerOrbifoldBMY K`. -/
theorem langer_concurrency_ineq_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    (𝒜.card : ℚ) * ((𝒜.card : ℚ) + 3) / 3 ≤
      ∑ k ∈ Finset.Icc 2 𝒜.card, (k : ℚ) * (concurrencyCount 𝒜 k : ℚ) :=
  (quadratic_concurrency_iff_langer_concurrency h𝒜).mp
    (bojanowskiPokora_quadratic_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 hmult)

private lemma four_le_card_of_mult_le_sub_two {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), (pointMultiplicity 𝒜 p : ℤ) ≤ (𝒜.card : ℤ) - 2) :
    4 ≤ 𝒜.card := by
  by_contra hlt; interval_cases hcard : 𝒜.card
  · have := hmult (mk K ![1, 0, 0] (by intro h; simpa using congr_fun h 0)); omega
  · rcases exists_pt_mult_ge_one h𝒜 (by omega) with ⟨p, hp⟩; have := hmult p; omega
  all_goals (rcases exists_pt_mult_ge_two h𝒜 (by omega) with ⟨p, hp⟩; have := hmult p; omega)

/-- Hirzebruch's 1983 inequality `d + ∑_{k=5}^d (k - 4) t_k ≤ t₂ + t₃` from
`SatisfiesLangerOrbifoldBMY K`. -/
theorem hirzebruch_1983_ineq_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), (pointMultiplicity 𝒜 p : ℤ) ≤ (𝒜.card : ℤ) - 2) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card, ((k : ℚ) - 4) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (concurrencyCount 𝒜 3 : ℚ) := by
  have hd4 := four_le_card_of_mult_le_sub_two h𝒜 hmult
  rcases lt_or_ge 𝒜.card 6 with hd6 | hd6
  · have hbp := bojanowskiPokora_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜
      fun p ↦ by have := hmult p; omega
    have hle := Finset.sum_le_sum (s := Finset.Icc 5 𝒜.card) fun k _ ↦
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ((k : ℚ) - 4)] :
        (k : ℚ) - 4 ≤ (1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ))
        (Nat.cast_nonneg (concurrencyCount 𝒜 k))
    linarith [(Nat.cast_nonneg _ : (0 : ℚ) ≤ (concurrencyCount 𝒜 3 : ℚ))]
  · have hgen := alpha_sq_mul_card_le_sum_of_bmy hBMY h𝒜 (α := 1 / 2) ⟨by norm_num, by norm_num,
      by have : (6 : ℚ) ≤ (𝒜.card : ℚ) := by exact_mod_cast hd6
         linarith,
      fun p ↦ by have : (pointMultiplicity 𝒜 p : ℚ) ≤ (𝒜.card : ℚ) - 2 := by exact_mod_cast hmult p
                 linarith⟩
    rw [sum_Icc_two_eq_head_add_tail hd4] at hgen
    have htail : ∑ r ∈ Finset.Icc 5 𝒜.card, langerWeight r (1 / 2) * (concurrencyCount 𝒜 r : ℚ) =
        -(1 / 4 : ℚ) * ∑ r ∈ Finset.Icc 5 𝒜.card, ((r : ℚ) - 4) * (concurrencyCount 𝒜 r : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr5 : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      simp only [langerWeight_def, (by linarith : ¬(r : ℚ) * (1 / 2 : ℚ) ≤ 2), ↓reduceIte]; ring
    rw [htail] at hgen; simp only [langerWeight_def] at hgen; norm_num at hgen
    linarith [hgen, (Nat.cast_nonneg _ : (0 : ℚ) ≤ (concurrencyCount 𝒜 3 : ℚ))]

/-- Hirzebruch's 1986 inequality `d + ∑_{k=5}^d (2k - 9) t_k ≤ t₂ + (3/4) t₃` from
`SatisfiesLangerOrbifoldBMY K`. -/
theorem hirzebruch_1986_ineq_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ K (Fin 3 → K), (pointMultiplicity 𝒜 p : ℤ) ≤ (𝒜.card : ℤ) - 3) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card, (2 * (k : ℚ) - 9) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (3 / 4 : ℚ) * (concurrencyCount 𝒜 3 : ℚ) := by
  have hd4 := four_le_card_of_mult_le_sub_two h𝒜 fun p ↦ by have := hmult p; omega
  rcases lt_or_ge 𝒜.card 9 with hd9 | hd9
  · rcases lt_or_ge 𝒜.card 5 with hd5 | hd5
    · rcases exists_pt_mult_ge_two h𝒜 (by omega) with ⟨p, hp⟩; have := hmult p; omega
    · have hbp := bojanowskiPokora_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜
        fun p ↦ by have := hmult p; omega
      have hle := Finset.sum_le_sum (s := Finset.Icc 5 𝒜.card) fun k _ ↦
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ((k : ℚ) - 6)] :
          2 * (k : ℚ) - 9 ≤ (1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ))
          (Nat.cast_nonneg (concurrencyCount 𝒜 k))
      linarith
  · have hgen := alpha_sq_mul_card_le_sum_of_bmy hBMY h𝒜 (α := 1 / 3) ⟨by norm_num, by norm_num,
      by have : (9 : ℚ) ≤ (𝒜.card : ℚ) := by exact_mod_cast hd9
         linarith,
      fun p ↦ by have : (pointMultiplicity 𝒜 p : ℚ) ≤ (𝒜.card : ℚ) - 3 := by exact_mod_cast hmult p
                 linarith⟩
    rw [sum_Icc_two_eq_head_add_tail hd4] at hgen
    have hhead : langerWeight 2 (1 / 3) * (concurrencyCount 𝒜 2 : ℚ) +
        langerWeight 3 (1 / 3) * (concurrencyCount 𝒜 3 : ℚ) +
        langerWeight 4 (1 / 3) * (concurrencyCount 𝒜 4 : ℚ) =
        (1 / 9 : ℚ) * (concurrencyCount 𝒜 2 : ℚ) + (1 / 12 : ℚ) * (concurrencyCount 𝒜 3 : ℚ) := by
      simp only [langerWeight_def]; norm_num
    have htail : ∑ r ∈ Finset.Icc 5 𝒜.card, langerWeight r (1 / 3) * (concurrencyCount 𝒜 r : ℚ) ≤
        -(1 / 9 : ℚ) * ∑ r ∈ Finset.Icc 5 𝒜.card,
          (2 * (r : ℚ) - 9) * (concurrencyCount 𝒜 r : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr; rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rcases lt_or_ge r 7 with hr7 | hr7
      · interval_cases r <;> (simp only [langerWeight_def]; norm_num)
      · have hr7_q : (7 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr7
        simp only [langerWeight_def, (by linarith : ¬(r : ℚ) * (1 / 3 : ℚ) ≤ 2), ↓reduceIte]
        linarith
    linarith [hgen, hhead, htail,
      (by ring : ((1 / 3 : ℚ) ^ 2) * (𝒜.card : ℚ) = (1 / 9 : ℚ) * (𝒜.card : ℚ))]

/-! ### Part 4: Projective point-line polarity and planar affine point configurations -/

/-- Dual projective line arrangement `{p^⊥ : p ∈ S}` associated to a finite point set `S`. -/
noncomputable def dualLineArrangement (S : Finset (ℙ K (Fin 3 → K))) :
    Finset (Subspace K (Fin 3 → K)) := by classical exact S.image dualLine
theorem dualLineArrangement_def (S : Finset (ℙ K (Fin 3 → K)))
    [DecidableEq (Subspace K (Fin 3 → K))] :
    dualLineArrangement S = S.image dualLine := by classical ext L; simp [dualLineArrangement]

/-- `dualLineArrangement S` is always a projective line arrangement. -/
theorem isProjectiveLineArrangement_dualLineArrangement (S : Finset (ℙ K (Fin 3 → K))) :
    IsProjectiveLineArrangement (dualLineArrangement S) := by classical
  intro L hL; rw [dualLineArrangement_def, Finset.mem_image] at hL
  rcases hL with ⟨p, _, rfl⟩; exact finrank_submodule_dualLine p

@[simp, grind =]
theorem card_dualLineArrangement (S : Finset (ℙ K (Fin 3 → K))) :
    (dualLineArrangement S).card = S.card := by classical
  rw [dualLineArrangement_def, Finset.card_image_of_injective S dualLine_injective]

/-- Number of points of `S` lying on a projective subspace `L ⊆ ℙ K (Fin 3 → K)`. -/
noncomputable def projPointCount (S : Finset (ℙ K (Fin 3 → K))) (L : Subspace K (Fin 3 → K)) : ℕ :=
  by classical exact (S.filter fun p ↦ p ∈ L).card
theorem projPointCount_def (S : Finset (ℙ K (Fin 3 → K))) (L : Subspace K (Fin 3 → K))
    [DecidablePred fun p : ℙ K (Fin 3 → K) ↦ p ∈ L] :
    projPointCount S L = (S.filter fun p ↦ p ∈ L).card := by classical
  dsimp only [projPointCount]; congr 1; ext p; simp

@[simp, grind =]
theorem pointMultiplicity_dualLineArrangement (S : Finset (ℙ K (Fin 3 → K))) (p : ℙ K (Fin 3 → K)) :
    pointMultiplicity (dualLineArrangement S) p = projPointCount S (dualLine p) := by classical
  rw [pointMultiplicity_def, projPointCount_def, dualLineArrangement_def]
  exact card_filter_image_of_injOn (dualLine_injective.injOn) fun q _ ↦ orthogonal_comm

/-- Finite set of projective lines determined by distinct pairs of points in `S`. -/
noncomputable def determinedProjLines (S : Finset (ℙ K (Fin 3 → K))) :
    Finset (Subspace K (Fin 3 → K)) := by
  classical exact S.offDiag.image fun pq ↦ joinLine pq.1 pq.2
theorem determinedProjLines_def (S : Finset (ℙ K (Fin 3 → K)))
    [DecidableEq (Subspace K (Fin 3 → K))] :
    determinedProjLines S = S.offDiag.image fun pq ↦ joinLine pq.1 pq.2 := by classical
  ext L; simp [determinedProjLines]

/-- Number `t_r(S)` of projective lines determined by `S` containing `r` points of `S`. -/
noncomputable def projLineMultiplicityCount (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) : ℕ :=
  ((determinedProjLines S).filter fun L ↦ projPointCount S L = r).card
theorem projLineMultiplicityCount_def (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) :
    projLineMultiplicityCount S r =
      ((determinedProjLines S).filter fun L ↦ projPointCount S L = r).card := by rfl

private lemma joinLine_eq_of_finrank_two {p q : ℙ K (Fin 3 → K)} {L : Subspace K (Fin 3 → K)}
    (hpq : p ≠ q) (hL : Module.finrank K L.submodule = 2) (hp : p ∈ L) (hq : q ∈ L) :
    joinLine p q = L := Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
  (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hp, hq⟩))
  ((finrank_submodule_joinLine_eq_two_iff.mpr hpq).trans hL.symm)

@[simp, grind =]
theorem projLineMultiplicityCount_eq_concurrencyCount (S : Finset (ℙ K (Fin 3 → K))) (r : ℕ) :
    projLineMultiplicityCount S r = concurrencyCount (dualLineArrangement S) r := by classical
  have hdet : determinedProjLines S = (singularPoints (dualLineArrangement S)).image dualLine := by
    ext L; rw [determinedProjLines_def, Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩; rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      obtain ⟨a, ha⟩ := exists_dualLine_eq_of_finrank_two
        (finrank_submodule_joinLine_eq_two_iff.mpr hne)
      refine ⟨a, ?_, ha.symm⟩
      rw [mem_singularPoints_iff (isProjectiveLineArrangement_dualLineArrangement S),
        pointMultiplicity_dualLineArrangement, projPointCount_def, Nat.succ_le_iff,
        Finset.one_lt_card_iff]
      exact ⟨p, q, Finset.mem_filter.mpr ⟨hp, ha ▸ mem_joinLine_left p q⟩,
        Finset.mem_filter.mpr ⟨hq, ha ▸ mem_joinLine_right p q⟩, hne⟩
    · rintro ⟨a, ha, rfl⟩
      rw [mem_singularPoints_iff (isProjectiveLineArrangement_dualLineArrangement S),
        pointMultiplicity_dualLineArrangement, projPointCount_def, Nat.succ_le_iff,
        Finset.one_lt_card_iff] at ha
      rcases ha with ⟨p, q, hp, hq, hne⟩; simp only [Finset.mem_filter] at hp hq
      exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hne⟩,
        joinLine_eq_of_finrank_two hne (finrank_submodule_dualLine a) hp.2 hq.2⟩
  rw [projLineMultiplicityCount_def, concurrencyCount_def, hdet]
  exact card_filter_image_of_injOn dualLine_injective.injOn fun a _ ↦ by
    rw [pointMultiplicity_dualLineArrangement]

/-- All five collinearity inequalities for finite projective point configurations over any field
`K` satisfying `SatisfiesLangerOrbifoldBMY K`. -/
theorem langer_point_polarity_ineqs_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) (S : Finset (ℙ K (Fin 3 → K))) :
    ((∀ L : Subspace K (Fin 3 → K), Module.finrank K L.submodule = 2 →
        3 * projPointCount S L ≤ 2 * S.card) →
      (S.card : ℚ) * ((S.card : ℚ) + 3) / 3 ≤
          ∑ k ∈ Finset.Icc 2 S.card, (k : ℚ) * (projLineMultiplicityCount S k : ℚ) ∧
        4 * (S.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 S.card,
          (4 * (k : ℚ) - (k : ℚ) ^ 2) * (projLineMultiplicityCount S k : ℚ) ∧
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) + (3 / 4 : ℚ) * (projLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ L : Subspace K (Fin 3 → K), Module.finrank K L.submodule = 2 →
          (projPointCount S L : ℤ) ≤ (S.card : ℤ) - 2) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((k : ℚ) - 4) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) + (projLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ L : Subspace K (Fin 3 → K), Module.finrank K L.submodule = 2 →
          (projPointCount S L : ℤ) ≤ (S.card : ℤ) - 3) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            (2 * (k : ℚ) - 9) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (projLineMultiplicityCount S 3 : ℚ)) := by
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  refine ⟨fun hcol ↦ ?_, fun hcol ↦ ?_, fun hcol ↦ ?_⟩
  · have hm : ∀ p, 3 * pointMultiplicity (dualLineArrangement S) p ≤
        2 * (dualLineArrangement S).card := fun p ↦ by
      simpa using hcol (dualLine p) (finrank_submodule_dualLine p)
    exact ⟨by simpa using langer_concurrency_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 hm,
      by simpa using bojanowskiPokora_quadratic_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 hm,
      by simpa using bojanowskiPokora_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 hm⟩
  · simpa using hirzebruch_1983_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 fun p ↦ by
      simpa using hcol (dualLine p) (finrank_submodule_dualLine p)
  · simpa using hirzebruch_1986_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 fun p ↦ by
      simpa using hcol (dualLine p) (finrank_submodule_dualLine p)

/-- Standard affine chart embedding `(x, y) ↦ [x : y : 1]` of `K × K` into `ℙ K (Fin 3 → K)`. -/
def affineEmbed (p : K × K) : ℙ K (Fin 3 → K) :=
  mk K ![p.1, p.2, 1] (by intro h; simpa using congr_fun h 2)
theorem affineEmbed_def (p : K × K) :
    affineEmbed p = mk K ![p.1, p.2, 1] (by intro h; simpa using congr_fun h 2) := by rfl

/-- The affine chart embedding `affineEmbed : K × K → ℙ K (Fin 3 → K)` is injective. -/
theorem affineEmbed_injective : Function.Injective (affineEmbed (K := K)) := by
  intro p q h; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
  have h2 : c = 1 := by simpa using congr_fun hc 2
  subst h2; exact Prod.ext (by simpa using congr_fun hc 0 : q.1 = p.1).symm
    (by simpa using congr_fun hc 1 : q.2 = p.2).symm

/-- Number of points of a finite planar set `S : Finset (K × K)` on an affine subspace `ℓ`. -/
noncomputable def affinePointCount (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) : ℕ := by
  classical exact (S.filter fun p ↦ p ∈ ℓ).card
theorem affinePointCount_def (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K))
    [DecidablePred fun p : K × K ↦ p ∈ ℓ] :
    affinePointCount S ℓ = (S.filter fun p ↦ p ∈ ℓ).card := by classical
  dsimp only [affinePointCount]; congr 1; ext p; simp

/-- Finite set of affine lines `affineSpan K {p, q}` determined by distinct points in `S`. -/
noncomputable def determinedAffineLines (S : Finset (K × K)) :
    Finset (AffineSubspace K (K × K)) := by
  classical exact S.offDiag.image fun pq ↦ affineSpan K ({pq.1, pq.2} : Set (K × K))
theorem determinedAffineLines_def (S : Finset (K × K))
    [DecidableEq (AffineSubspace K (K × K))] :
    determinedAffineLines S = S.offDiag.image fun pq ↦ affineSpan K ({pq.1, pq.2} : Set (K × K)) :=
  by classical ext ℓ; simp [determinedAffineLines]

/-- Number `t_r(S)` of affine lines determined by `S : Finset (K × K)` with `r` points of `S`. -/
noncomputable def affineLineMultiplicityCount (S : Finset (K × K)) (r : ℕ) : ℕ :=
  ((determinedAffineLines S).filter fun ℓ ↦ affinePointCount S ℓ = r).card
theorem affineLineMultiplicityCount_def (S : Finset (K × K)) (r : ℕ) :
    affineLineMultiplicityCount S r =
      ((determinedAffineLines S).filter fun ℓ ↦ affinePointCount S ℓ = r).card := by rfl

private lemma affineEmbed_mem_joinLine_iff (p q z : K × K) :
    affineEmbed z ∈ joinLine (affineEmbed p) (affineEmbed q) ↔
      z ∈ affineSpan K ({p, q} : Set (K × K)) := by
  have hspan : z ∈ affineSpan K ({p, q} : Set (K × K)) ↔ ∃ t : K, z = (1 - t) • p + t • q := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair K p q),
      direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]; constructor
    · rintro ⟨t, ht⟩; refine ⟨-t, ?_⟩; rw [vsub_eq_sub] at ht
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      · have h0 := congrArg Prod.fst ht; simp at h0; linear_combination -h0
      · have h1 := congrArg Prod.snd ht; simp at h1; linear_combination -h1
    · rintro ⟨t, rfl⟩; exact ⟨-t, by ext <;> (simp [vsub_eq_sub]; ring)⟩
  rw [hspan, affineEmbed_def, affineEmbed_def, affineEmbed_def, ← Subspace.mem_submodule_iff,
    submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup]; constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h2 : a + b = 1 := by simpa using congr_fun huv 2
    have h0 : a * p.1 + b * q.1 = z.1 := by simpa using congr_fun huv 0
    have h1 : a * p.2 + b * q.2 = z.2 := by simpa using congr_fun huv 1
    exact ⟨b, Prod.ext (by simp; linear_combination -h0 + p.1 * h2)
      (by simp; linear_combination -h1 + p.2 * h2)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(1 - t) • ![p.1, p.2, 1], Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      t • ![q.1, q.2, 1], Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      funext fun i ↦ by fin_cases i <;> simp⟩
private lemma finrank_direction_affineSpan_pair {p q : K × K} (hpq : p ≠ q) :
    Module.finrank K (affineSpan K ({p, q} : Set (K × K))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

/-- The affine chart embedding preserves determined-line multiplicity counts identically. -/
theorem affineLineMultiplicityCount_eq_projLineMultiplicityCount (S : Finset (K × K)) (r : ℕ)
    [DecidableEq (ℙ K (Fin 3 → K))] :
    affineLineMultiplicityCount S r = projLineMultiplicityCount (S.image affineEmbed) r := by
  classical
  let projOf : AffineSubspace K (K × K) → Subspace K (Fin 3 → K) := fun ℓ ↦
    Subspace.span (affineEmbed '' (ℓ : Set (K × K)))
  have hprojOf : ∀ {p q : K × K}, p ≠ q →
      projOf (affineSpan K ({p, q} : Set (K × K))) = joinLine (affineEmbed p) (affineEmbed q) :=
    fun {_ _} _ ↦ le_antisymm
      (Subspace.span_le_subspace_iff.mpr fun _ ⟨_, hz, hx⟩ ↦
        hx ▸ (affineEmbed_mem_joinLine_iff ..).mpr hz)
      (joinLine_le_iff.mpr ⟨Subspace.subset_span _ ⟨_, left_mem_affineSpan_pair K _ _, rfl⟩,
        Subspace.subset_span _ ⟨_, right_mem_affineSpan_pair K _ _, rfl⟩⟩)
  have hinj : Set.InjOn projOf (determinedAffineLines S) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [Finset.mem_coe, determinedAffineLines_def, Finset.mem_image] at hℓ₁ hℓ₂
    rcases hℓ₁ with ⟨⟨p₁, q₁⟩, h₁, rfl⟩; rcases hℓ₂ with ⟨⟨p₂, q₂⟩, h₂, rfl⟩
    have hne₁ := (Finset.mem_offDiag.mp h₁).2.2; have hne₂ := (Finset.mem_offDiag.mp h₂).2.2
    rw [hprojOf hne₁, hprojOf hne₂] at heq
    have hp₁ := (affineEmbed_mem_joinLine_iff p₂ q₂ p₁).mp (heq ▸ mem_joinLine_left _ _)
    have hq₁ := (affineEmbed_mem_joinLine_iff p₂ q₂ q₁).mp (heq ▸ mem_joinLine_right _ _)
    exact AffineSubspace.ext_of_direction_eq (Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset hp₁ hq₁)))
      ((finrank_direction_affineSpan_pair hne₁).trans
        (finrank_direction_affineSpan_pair hne₂).symm))
      ⟨p₁, left_mem_affineSpan_pair K p₁ q₁, hp₁⟩
  have hdet : determinedProjLines (S.image affineEmbed) =
      (determinedAffineLines S).image projOf := by
    ext L; rw [determinedProjLines_def, Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩; rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hne (congrArg affineEmbed h)
      exact ⟨affineSpan K ({p, q} : Set (K × K)), by
        rw [determinedAffineLines_def, Finset.mem_image]
        exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩, hprojOf hpq⟩
    · rintro ⟨ℓ, hℓ, rfl⟩; rw [determinedAffineLines_def, Finset.mem_image] at hℓ
      rcases hℓ with ⟨⟨p, q⟩, hpq, rfl⟩; rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      exact ⟨(affineEmbed p, affineEmbed q), Finset.mem_offDiag.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq,
         affineEmbed_injective.ne hne⟩, (hprojOf hne).symm⟩
  rw [affineLineMultiplicityCount_def, projLineMultiplicityCount_def, hdet]
  refine (card_filter_image_of_injOn hinj fun ℓ hℓ ↦ ?_).symm
  rw [determinedAffineLines_def, Finset.mem_image] at hℓ
  rcases hℓ with ⟨⟨p, q⟩, hpq, rfl⟩; have hne := (Finset.mem_offDiag.mp hpq).2.2
  rw [hprojOf hne, projPointCount_def, affinePointCount_def,
    card_filter_image_of_injOn affineEmbed_injective.injOn fun z _ ↦
      affineEmbed_mem_joinLine_iff _ _ z]

private lemma projPointCount_affineEmbed_le (S : Finset (K × K)) [DecidableEq (ℙ K (Fin 3 → K))]
    {L : Subspace K (Fin 3 → K)} (hL : Module.finrank K L.submodule = 2) :
    ∃ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 ∧
      projPointCount (S.image affineEmbed) L ≤ affinePointCount S ℓ := by classical
  let F := S.filter fun p ↦ affineEmbed p ∈ L
  have hcard : projPointCount (S.image affineEmbed) L = F.card :=
    (projPointCount_def ..).trans (card_filter_image_of_injOn affineEmbed_injective.injOn
      fun _ _ ↦ Iff.rfl)
  rcases lt_or_ge F.card 2 with hF2 | hF2
  · rcases Finset.eq_empty_or_nonempty F with hFe | ⟨p, hp⟩
    · exact ⟨affineSpan K ({(0, 0), (1, 0)} : Set (K × K)),
        finrank_direction_affineSpan_pair (by simp), by rw [hcard, hFe]; simp⟩
    · have hpq : p ≠ (p.1 + 1, p.2) := fun h ↦ one_ne_zero (by
        have := congrArg Prod.fst h; linear_combination -this)
      refine ⟨affineSpan K ({p, (p.1 + 1, p.2)} : Set (K × K)),
        finrank_direction_affineSpan_pair hpq, ?_⟩
      rw [hcard, affinePointCount_def]
      have h1 : 1 ≤ (S.filter fun z ↦ z ∈ affineSpan K ({p, (p.1 + 1, p.2)} : Set (K × K))).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hp).1, left_mem_affineSpan_pair K p _⟩⟩
      omega
  · rcases Finset.one_lt_card_iff.mp (by omega : 1 < F.card) with ⟨p, q, hp, hq, hpq⟩
    simp only [F, Finset.mem_filter] at hp hq
    have hLeq := joinLine_eq_of_finrank_two (affineEmbed_injective.ne hpq) hL hp.2 hq.2
    refine ⟨affineSpan K ({p, q} : Set (K × K)), finrank_direction_affineSpan_pair hpq, ?_⟩
    rw [hcard, affinePointCount_def]
    exact Finset.card_le_card fun z hz ↦ by
      simp only [F, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, (affineEmbed_mem_joinLine_iff p q z).mp (hLeq ▸ hz.2)⟩

/-- All five collinearity inequalities for finite planar affine point sets `S : Finset (K × K)`
over any field `K` satisfying `SatisfiesLangerOrbifoldBMY K`. -/
theorem langer_affine_point_ineqs_of_satisfiesLangerOrbifoldBMY
    (hBMY : SatisfiesLangerOrbifoldBMY K) (S : Finset (K × K)) :
    ((∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
        3 * affinePointCount S ℓ ≤ 2 * S.card) →
      (S.card : ℚ) * ((S.card : ℚ) + 3) / 3 ≤
          ∑ k ∈ Finset.Icc 2 S.card, (k : ℚ) * (affineLineMultiplicityCount S k : ℚ) ∧
        4 * (S.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 S.card,
          (4 * (k : ℚ) - (k : ℚ) ^ 2) * (affineLineMultiplicityCount S k : ℚ) ∧
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (affineLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
          (affinePointCount S ℓ : ℤ) ≤ (S.card : ℤ) - 2) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((k : ℚ) - 4) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) + (affineLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
          (affinePointCount S ℓ : ℤ) ≤ (S.card : ℤ) - 3) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            (2 * (k : ℚ) - 9) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (affineLineMultiplicityCount S 3 : ℚ)) := by classical
  have hproj := langer_point_polarity_ineqs_of_satisfiesLangerOrbifoldBMY hBMY (S.image affineEmbed)
  have hcard : (S.image affineEmbed).card = S.card :=
    Finset.card_image_of_injective S affineEmbed_injective
  simp only [hcard, ← affineLineMultiplicityCount_eq_projLineMultiplicityCount] at hproj
  refine ⟨fun hcol ↦ hproj.1 fun L hL ↦ ?_, fun hcol ↦ hproj.2.1 fun L hL ↦ ?_,
    fun hcol ↦ hproj.2.2 fun L hL ↦ ?_⟩ <;>
    (obtain ⟨ℓ, hℓ, hle⟩ := projPointCount_affineEmbed_le S hL; have := hcol ℓ hℓ; omega)

end ConcurrencyAndPolarity

/-! ### Part 5: Functorial field base change and subfield descent -/

section FieldBaseChange

variable {K L : Type*} [Field K] [Field L]

private def coordBaseChange (σ : K →+* L) : (Fin 3 → K) →ₛₗ[σ] (Fin 3 → L) where
  toFun v i := σ (v i)
  map_add' _ _ := funext fun _ ↦ map_add σ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul σ _ _

/-- Functorial map `ℙ K (Fin 3 → K) → ℙ L (Fin 3 → L)` induced by a field homomorphism `σ`. -/
def mapProjPoint (σ : K →+* L) : ℙ K (Fin 3 → K) → ℙ L (Fin 3 → L) :=
  Projectivization.map (coordBaseChange σ)
    (fun _ _ h ↦ funext fun i ↦ σ.injective (congr_fun h i))
@[simp] theorem mapProjPoint_mk (σ : K →+* L) {v : Fin 3 → K} (hv : v ≠ 0) :
    mapProjPoint σ (mk K v hv) =
      mk L (σ ∘ v) (fun h ↦ hv (funext fun i ↦ σ.injective (by simpa using congr_fun h i))) := by
  rfl

/-- `mapProjPoint σ` is injective for every field homomorphism `σ : K →+* L`. -/
theorem mapProjPoint_injective (σ : K →+* L) : Function.Injective (mapProjPoint σ) := by
  intro p q h; induction p using ind with | h u hu => induction q using ind with | h v hv =>
  rw [mapProjPoint_mk, mapProjPoint_mk, mk_eq_mk_iff'] at h; rw [mk_eq_mk_iff']
  rcases h with ⟨a, ha⟩; rcases Function.ne_iff.mp hu with ⟨i₀, hui₀⟩
  have hai₀ : a * σ (v i₀) = σ (u i₀) := congr_fun ha i₀
  have hvi₀ : v i₀ ≠ 0 := fun hv0 ↦ by
    simp [hv0, map_zero] at hai₀; exact hui₀ (σ.injective (hai₀.symm.trans (map_zero σ).symm))
  have ha_eq : a = σ (u i₀ / v i₀) := by
    rw [map_div₀, eq_div_iff ((map_ne_zero σ).mpr hvi₀)]; exact hai₀
  exact ⟨u i₀ / v i₀, funext fun i ↦ σ.injective <| by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ← ha_eq]; exact congr_fun ha i⟩

private lemma orthogonal_mapProjPoint_iff (σ : K →+* L) (a p : ℙ K (Fin 3 → K)) :
    (mapProjPoint σ a).orthogonal (mapProjPoint σ p) ↔ a.orthogonal p := by
  induction a using ind with | h u hu => induction p using ind with | h v hv =>
  rw [mapProjPoint_mk, mapProjPoint_mk, orthogonal_mk, orthogonal_mk,
    show (σ ∘ u) ⬝ᵥ (σ ∘ v) = σ (u ⬝ᵥ v) by simp [dotProduct, Fin.sum_univ_three],
    map_eq_zero_iff σ σ.injective]
/-- Base change of a projective line along a field homomorphism `σ : K →+* L`. -/
noncomputable def mapProjLine (σ : K →+* L) (M : Subspace K (Fin 3 → K)) :
    Subspace L (Fin 3 → L) := by
  classical exact if h : Module.finrank K M.submodule = 2 then
    dualLine (mapProjPoint σ (exists_dualLine_eq_of_finrank_two h).choose) else ⊥
@[simp] theorem mapProjLine_dualLine (σ : K →+* L) (a : ℙ K (Fin 3 → K)) :
    mapProjLine σ (dualLine a) = dualLine (mapProjPoint σ a) := by
  classical have h := finrank_submodule_dualLine a; simp only [mapProjLine, h, ↓reduceDIte]
  rw [dualLine_injective (exists_dualLine_eq_of_finrank_two h).choose_spec.symm]
theorem mem_mapProjLine_iff (σ : K →+* L) {M : Subspace K (Fin 3 → K)}
    (hM : Module.finrank K M.submodule = 2) (p : ℙ K (Fin 3 → K)) :
    mapProjPoint σ p ∈ mapProjLine σ M ↔ p ∈ M := by
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two hM
  rw [mapProjLine_dualLine, mem_dualLine_iff, mem_dualLine_iff, orthogonal_mapProjPoint_iff]
/-- Base change of a projective line arrangement along a field homomorphism `σ : K →+* L`. -/
noncomputable def baseChangeArrangement (σ : K →+* L) (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    Finset (Subspace L (Fin 3 → L)) := by classical exact 𝒜.image (mapProjLine σ)
theorem baseChangeArrangement_def (σ : K →+* L) (𝒜 : Finset (Subspace K (Fin 3 → K)))
    [DecidableEq (Subspace L (Fin 3 → L))] :
    baseChangeArrangement σ 𝒜 = 𝒜.image (mapProjLine σ) := by
  classical ext L'; simp [baseChangeArrangement]
private lemma injOn_mapProjLine (σ : K →+* L) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : Set.InjOn (mapProjLine σ) 𝒜 := by
  intro M₁ hM₁ M₂ hM₂ hEq
  obtain ⟨a₁, rfl⟩ := exists_dualLine_eq_of_finrank_two (h𝒜 M₁ hM₁)
  obtain ⟨a₂, rfl⟩ := exists_dualLine_eq_of_finrank_two (h𝒜 M₂ hM₂)
  rw [mapProjLine_dualLine, mapProjLine_dualLine] at hEq
  exact congrArg dualLine (mapProjPoint_injective σ (dualLine_injective hEq))
private lemma card_baseChangeArrangement (σ : K →+* L) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : (baseChangeArrangement σ 𝒜).card = 𝒜.card := by classical
  exact Finset.card_image_of_injOn (injOn_mapProjLine σ h𝒜)
private lemma isProjectiveLineArrangement_baseChange (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    IsProjectiveLineArrangement (baseChangeArrangement σ 𝒜) := by classical
  intro M' hM'; rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two (h𝒜 M hM)
  rw [mapProjLine_dualLine]; exact finrank_submodule_dualLine _
private lemma pointMultiplicity_baseChange_mapProjPoint (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (p : ℙ K (Fin 3 → K)) :
    pointMultiplicity (baseChangeArrangement σ 𝒜) (mapProjPoint σ p) = pointMultiplicity 𝒜 p := by
  classical
  rw [pointMultiplicity_def, pointMultiplicity_def, baseChangeArrangement]
  exact card_filter_image_of_injOn (injOn_mapProjLine σ h𝒜) fun M hM ↦
    mem_mapProjLine_iff σ (h𝒜 M hM) p
private lemma singularPoints_baseChange (σ : K →+* L) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    singularPoints (baseChangeArrangement σ 𝒜) =
      by classical exact (singularPoints 𝒜).image (mapProjPoint σ) := by classical
  have h𝒜' := isProjectiveLineArrangement_baseChange σ h𝒜
  ext q; rw [mem_singularPoints_iff h𝒜', Finset.mem_image]; constructor
  · intro h2
    rcases (two_le_pointMultiplicity_iff _ q).mp h2 with ⟨M₁', hM₁', M₂', hM₂', hne', hq₁, hq₂⟩
    rcases Finset.mem_image.mp hM₁' with ⟨M₁, hM₁, rfl⟩
    rcases Finset.mem_image.mp hM₂' with ⟨M₂, hM₂, rfl⟩
    have hne : M₁ ≠ M₂ := fun h ↦ hne' (congrArg (mapProjLine σ) h)
    rcases existsUnique_mem_of_finrank_two_ne (h𝒜 M₁ hM₁) (h𝒜 M₂ hM₂) hne with ⟨p, hp, _⟩
    have hqp : q = mapProjPoint σ p :=
      (existsUnique_mem_of_finrank_two_ne (h𝒜' _ hM₁') (h𝒜' _ hM₂') hne').unique ⟨hq₁, hq₂⟩
        ⟨(mem_mapProjLine_iff σ (h𝒜 M₁ hM₁) p).mpr hp.1,
         (mem_mapProjLine_iff σ (h𝒜 M₂ hM₂) p).mpr hp.2⟩
    exact ⟨p, (mem_singularPoints_iff h𝒜 p).mpr
      ((two_le_pointMultiplicity_iff 𝒜 p).mpr ⟨M₁, hM₁, M₂, hM₂, hne, hp.1, hp.2⟩), hqp.symm⟩
  · rintro ⟨p, hp, rfl⟩
    rw [pointMultiplicity_baseChange_mapProjPoint σ h𝒜 p]; exact (mem_singularPoints_iff h𝒜 p).mp hp

/-- Field base change along `σ : K →+* L` preserves all concurrency counts `t_r(𝒜)`. -/
theorem concurrencyCount_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) (r : ℕ) :
    concurrencyCount (baseChangeArrangement σ 𝒜) r = concurrencyCount 𝒜 r := by classical
  rw [concurrencyCount_def, concurrencyCount_def, singularPoints_baseChange σ h𝒜]
  exact card_filter_image_of_injOn (mapProjPoint_injective σ).injOn fun p _ ↦ by
    rw [pointMultiplicity_baseChange_mapProjPoint σ h𝒜 p]

/-- Field base change preserves `blownUpC1Sq` identically. -/
theorem blownUpC1Sq_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) (α : ℚ) :
    blownUpC1Sq (baseChangeArrangement σ 𝒜) α = blownUpC1Sq 𝒜 α := by
  rw [blownUpC1Sq_eq_sum, blownUpC1Sq_eq_sum, card_baseChangeArrangement σ h𝒜]
  simp only [concurrencyCount_baseChangeArrangement σ h𝒜]

/-- Field base change preserves `orbifoldEulerNumber` identically. -/
theorem orbifoldEulerNumber_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) (α : ℚ) :
    orbifoldEulerNumber (baseChangeArrangement σ 𝒜) α = orbifoldEulerNumber 𝒜 α := by
  rw [orbifoldEulerNumber_def, orbifoldEulerNumber_def, card_baseChangeArrangement σ h𝒜]
  simp only [concurrencyCount_baseChangeArrangement σ h𝒜]

/-- **Functorial subfield descent**: if `ℙ²_L` satisfies `SatisfiesLangerOrbifoldBMY L` and there is
a field homomorphism `σ : K →+* L`, then `ℙ²_K` satisfies `SatisfiesLangerOrbifoldBMY K`. -/
theorem satisfiesLangerOrbifoldBMY_of_ringHom (σ : K →+* L)
    (hL : SatisfiesLangerOrbifoldBMY L) : SatisfiesLangerOrbifoldBMY K := by classical
  intro 𝒜 α h𝒜 ⟨hα0, hα1, h3, hgap⟩
  rw [← blownUpC1Sq_baseChangeArrangement σ h𝒜 α,
    ← orbifoldEulerNumber_baseChangeArrangement σ h𝒜 α]
  have hcard := card_baseChangeArrangement σ h𝒜
  refine hL _ α (isProjectiveLineArrangement_baseChange σ h𝒜)
    ⟨hα0, hα1, by rwa [hcard], fun q ↦ ?_⟩
  rw [hcard]; by_cases hq : q ∈ singularPoints (baseChangeArrangement σ 𝒜)
  · rw [singularPoints_baseChange σ h𝒜, Finset.mem_image] at hq
    rcases hq with ⟨p, _, rfl⟩
    rw [pointMultiplicity_baseChange_mapProjPoint σ h𝒜 p]; exact hgap p
  · have hd3 : 3 ≤ 𝒜.card := by exact_mod_cast (by nlinarith : (3 : ℚ) ≤ (𝒜.card : ℚ))
    have hnot2 := mt (mem_singularPoints_iff (isProjectiveLineArrangement_baseChange σ h𝒜) q).mpr hq
    rcases exists_pt_mult_ge_two h𝒜 (by omega) with ⟨p₀, hp₀⟩
    have hle_q : (pointMultiplicity (baseChangeArrangement σ 𝒜) q : ℚ) ≤
        (pointMultiplicity 𝒜 p₀ : ℚ) := by exact_mod_cast (by omega : _ ≤ _)
    nlinarith [hgap p₀]

end FieldBaseChange

/-! ### Part 6: Langer's logarithmic orbifold BMY theorem and its consequences -/

/-- **Langer's Logarithmic Orbifold Bogomolov–Miyaoka–Yau Inequality** (Adrian Langer 2003,
*Proc. London Math. Soc.* (3) 86(2), 358–396): `ℙ ℂ (Fin 3 → ℂ)` satisfies `c₁²(Y, Δ_α) ≤ 3 e_orb`
for every projective line arrangement and every admissible rational weight `α ∈ [0, 1]`. -/
theorem langer_orbifold_bogomolovMiyaokaYau : SatisfiesLangerOrbifoldBMY ℂ := by
  intro 𝒜 α h𝒜 ⟨hα0, hα1, h3, hgap⟩
  have h := langer_discrepancy_nonneg_complex h𝒜 (pointMultiplicity 𝒜)
    (fun p _ ↦ pointMultiplicity_def 𝒜 p) (mem_singularPoints_iff h𝒜) hα0 hα1 h3 hgap
  have hs := sum_singularPoints_eq_sum_concurrencyCount (𝒜 := 𝒜) (langerWeight · α)
  simp only [langerWeight_def, nsmul_eq_mul, mul_comm (concurrencyCount 𝒜 _ : ℚ)] at hs
  have heq := three_mul_orbifoldEulerNumber_sub_blownUpC1Sq h𝒜 α
  simp only [langerWeight_def] at heq
  linarith
/-- Direct inequality form of Langer's orbifold Bogomolov–Miyaoka–Yau theorem on `ℙ²(ℂ)`. -/
theorem langer_orbifold_bogomolovMiyaokaYau_ineq
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜) {α : ℚ}
    (hα : IsAdmissibleLangerWeight 𝒜 α) :
    blownUpC1Sq 𝒜 α ≤ 3 * orbifoldEulerNumber 𝒜 α :=
  langer_orbifold_bogomolovMiyaokaYau 𝒜 α h𝒜 hα
/-- Langer's concurrency inequality `∑ k t_k ≥ d(d + 3)/3` in `ℙ²(ℂ)`. -/
theorem langer_concurrency_ineq_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ ℂ (Fin 3 → ℂ), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    (𝒜.card : ℚ) * ((𝒜.card : ℚ) + 3) / 3 ≤
      ∑ k ∈ Finset.Icc 2 𝒜.card, (k : ℚ) * (concurrencyCount 𝒜 k : ℚ) :=
  langer_concurrency_ineq_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau h𝒜 hmult
/-- Bojanowski–Pokora quadratic concurrency inequality in `ℙ²(ℂ)`. -/
theorem bojanowskiPokora_quadratic_ineq_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ ℂ (Fin 3 → ℂ), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    4 * (𝒜.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 𝒜.card,
      (4 * (k : ℚ) - (k : ℚ) ^ 2) * (concurrencyCount 𝒜 k : ℚ) :=
  bojanowskiPokora_quadratic_ineq_of_satisfiesLangerOrbifoldBMY
    langer_orbifold_bogomolovMiyaokaYau h𝒜 hmult
/-- Bojanowski–Pokora line-arrangement inequality in `ℙ²(ℂ)`. -/
theorem bojanowskiPokora_ineq_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ ℂ (Fin 3 → ℂ), 3 * pointMultiplicity 𝒜 p ≤ 2 * 𝒜.card) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card,
        ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (3 / 4 : ℚ) * (concurrencyCount 𝒜 3 : ℚ) :=
  bojanowskiPokora_ineq_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau h𝒜 hmult
/-- Hirzebruch's 1983 inequality in `ℙ²(ℂ)`. -/
theorem hirzebruch_1983_ineq_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ ℂ (Fin 3 → ℂ), (pointMultiplicity 𝒜 p : ℤ) ≤ (𝒜.card : ℤ) - 2) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card, ((k : ℚ) - 4) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (concurrencyCount 𝒜 3 : ℚ) :=
  hirzebruch_1983_ineq_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau h𝒜 hmult
/-- Hirzebruch's 1986 inequality in `ℙ²(ℂ)`. -/
theorem hirzebruch_1986_ineq_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hmult : ∀ p : ℙ ℂ (Fin 3 → ℂ), (pointMultiplicity 𝒜 p : ℤ) ≤ (𝒜.card : ℤ) - 3) :
    (𝒜.card : ℚ) + ∑ k ∈ Finset.Icc 5 𝒜.card, (2 * (k : ℚ) - 9) * (concurrencyCount 𝒜 k : ℚ) ≤
      (concurrencyCount 𝒜 2 : ℚ) + (3 / 4 : ℚ) * (concurrencyCount 𝒜 3 : ℚ) :=
  hirzebruch_1986_ineq_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau h𝒜 hmult
/-- All five collinearity inequalities for finite point sets `S : Finset (ℙ ℂ (Fin 3 → ℂ))`. -/
theorem langer_point_polarity_ineqs_complex (S : Finset (ℙ ℂ (Fin 3 → ℂ))) :
    ((∀ L : Subspace ℂ (Fin 3 → ℂ), Module.finrank ℂ L.submodule = 2 →
        3 * projPointCount S L ≤ 2 * S.card) →
      (S.card : ℚ) * ((S.card : ℚ) + 3) / 3 ≤
          ∑ k ∈ Finset.Icc 2 S.card, (k : ℚ) * (projLineMultiplicityCount S k : ℚ) ∧
        4 * (S.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 S.card,
          (4 * (k : ℚ) - (k : ℚ) ^ 2) * (projLineMultiplicityCount S k : ℚ) ∧
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) + (3 / 4 : ℚ) * (projLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ L : Subspace ℂ (Fin 3 → ℂ), Module.finrank ℂ L.submodule = 2 →
          (projPointCount S L : ℤ) ≤ (S.card : ℤ) - 2) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((k : ℚ) - 4) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) + (projLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ L : Subspace ℂ (Fin 3 → ℂ), Module.finrank ℂ L.submodule = 2 →
          (projPointCount S L : ℤ) ≤ (S.card : ℤ) - 3) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            (2 * (k : ℚ) - 9) * (projLineMultiplicityCount S k : ℚ) ≤
          (projLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (projLineMultiplicityCount S 3 : ℚ)) :=
  langer_point_polarity_ineqs_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau S
/-- All five collinearity inequalities for finite planar affine point sets `S : Finset (ℂ × ℂ)`. -/
theorem langer_affine_point_ineqs_complex (S : Finset (ℂ × ℂ)) :
    ((∀ ℓ : AffineSubspace ℂ (ℂ × ℂ), Module.finrank ℂ ℓ.direction = 1 →
        3 * affinePointCount S ℓ ≤ 2 * S.card) →
      (S.card : ℚ) * ((S.card : ℚ) + 3) / 3 ≤
          ∑ k ∈ Finset.Icc 2 S.card, (k : ℚ) * (affineLineMultiplicityCount S k : ℚ) ∧
        4 * (S.card : ℚ) ≤ ∑ k ∈ Finset.Icc 2 S.card,
          (4 * (k : ℚ) - (k : ℚ) ^ 2) * (affineLineMultiplicityCount S k : ℚ) ∧
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (k : ℚ)) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (affineLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ ℓ : AffineSubspace ℂ (ℂ × ℂ), Module.finrank ℂ ℓ.direction = 1 →
          (affinePointCount S ℓ : ℤ) ≤ (S.card : ℤ) - 2) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            ((k : ℚ) - 4) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) + (affineLineMultiplicityCount S 3 : ℚ)) ∧
      ((∀ ℓ : AffineSubspace ℂ (ℂ × ℂ), Module.finrank ℂ ℓ.direction = 1 →
          (affinePointCount S ℓ : ℤ) ≤ (S.card : ℤ) - 3) →
        (S.card : ℚ) + ∑ k ∈ Finset.Icc 5 S.card,
            (2 * (k : ℚ) - 9) * (affineLineMultiplicityCount S k : ℚ) ≤
          (affineLineMultiplicityCount S 2 : ℚ) +
            (3 / 4 : ℚ) * (affineLineMultiplicityCount S 3 : ℚ)) :=
  langer_affine_point_ineqs_of_satisfiesLangerOrbifoldBMY langer_orbifold_bogomolovMiyaokaYau S
/-- Subfield descent from `ℂ`: any field `K` with a homomorphism `K →+* ℂ` satisfies BMY. -/
theorem satisfiesLangerOrbifoldBMY_of_ringHom_complex
    {K : Type*} [Field K] (σ : K →+* ℂ) : SatisfiesLangerOrbifoldBMY K :=
  satisfiesLangerOrbifoldBMY_of_ringHom σ langer_orbifold_bogomolovMiyaokaYau
/-- The real projective plane `ℙ ℝ (Fin 3 → ℝ)` satisfies `SatisfiesLangerOrbifoldBMY ℝ`. -/
theorem satisfiesLangerOrbifoldBMY_real : SatisfiesLangerOrbifoldBMY ℝ :=
  satisfiesLangerOrbifoldBMY_of_ringHom_complex Complex.ofRealHom
/-- The rational projective plane `ℙ ℚ (Fin 3 → ℚ)` satisfies `SatisfiesLangerOrbifoldBMY ℚ`. -/
theorem satisfiesLangerOrbifoldBMY_rat : SatisfiesLangerOrbifoldBMY ℚ :=
  satisfiesLangerOrbifoldBMY_of_ringHom_complex (algebraMap ℚ ℂ)

/-! ### Part 7: Base-case (under standard Lean axioms) witnesses and characteristic-2 sharpness
counterexamples -/

private noncomputable def cPt100 : ℙ ℂ (Fin 3 → ℂ) :=
  mk ℂ ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
private noncomputable def cPt010 : ℙ ℂ (Fin 3 → ℂ) :=
  mk ℂ ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
private noncomputable def cPt001 : ℙ ℂ (Fin 3 → ℂ) :=
  mk ℂ ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
private noncomputable def cPt111 : ℙ ℂ (Fin 3 → ℂ) :=
  mk ℂ ![1, 1, 1] (by intro h; simpa using congr_fun h 0)
private lemma cPt_ne_of_det2 {u v : Fin 3 → ℂ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) : mk ℂ u hu ≠ mk ℂ v hv := by
  intro h; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ u v hu hv).mp h
  have hi := congr_fun hc i; have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  exact hd (by linear_combination -v j * hi + v i * hj)
private lemma cPt_pairwise_ne :
    cPt100 ≠ cPt010 ∧ cPt100 ≠ cPt001 ∧ cPt100 ≠ cPt111 ∧
      cPt010 ≠ cPt001 ∧ cPt010 ≠ cPt111 ∧ cPt001 ≠ cPt111 :=
  ⟨cPt_ne_of_det2 0 1 (by norm_num), cPt_ne_of_det2 0 2 (by norm_num),
   cPt_ne_of_det2 0 1 (by norm_num), cPt_ne_of_det2 1 2 (by norm_num),
   cPt_ne_of_det2 0 1 (by norm_num), cPt_ne_of_det2 0 2 (by norm_num)⟩
private lemma mem_dualLine_cPt_iff {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    (cPt100 ∈ dualLine (mk ℂ v hv) ↔ v 0 = 0) ∧ (cPt010 ∈ dualLine (mk ℂ v hv) ↔ v 1 = 0) ∧
    (cPt001 ∈ dualLine (mk ℂ v hv) ↔ v 2 = 0) ∧
    (cPt111 ∈ dualLine (mk ℂ v hv) ↔ v 0 + v 1 + v 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [cPt100, cPt010, cPt001, cPt111, mem_dualLine_iff, orthogonal_mk, dotProduct,
      Fin.sum_univ_three]
private noncomputable def complexQuadPts : Finset (ℙ ℂ (Fin 3 → ℂ)) := by
  classical exact {cPt100, cPt010, cPt001, cPt111}
private lemma card_complexQuadPts : complexQuadPts.card = 4 := by classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := cPt_pairwise_ne
  simp [complexQuadPts, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
private lemma pointMultiplicity_dualLine_complexQuadPts_le_two (p : ℙ ℂ (Fin 3 → ℂ)) :
    pointMultiplicity (dualLineArrangement complexQuadPts) p ≤ 2 := by classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := cPt_pairwise_ne
  induction p using ind with | h v hv =>
  rw [pointMultiplicity_dualLineArrangement, projPointCount_def, Finset.card_eq_sum_ones,
    Finset.sum_filter, complexQuadPts,
    Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  simp only [mem_dualLine_cPt_iff hv]; split_ifs with h0 h1 h2 h3
  all_goals first | omega | (exfalso; apply hv; funext i; fin_cases i <;> simp_all)

/-- Negative witness showing `{⊤}` is not a projective line arrangement in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem not_isProjectiveLineArrangement_singleton_top :
    ¬ IsProjectiveLineArrangement ({⊤} : Finset (Subspace ℂ (Fin 3 → ℂ))) := by
  intro h; have h2 := h ⊤ (Finset.mem_singleton_self ⊤)
  rw [Subspace.submodule.map_top, finrank_top, Module.finrank_fin_fun] at h2; omega

/-- Base-case (under standard Lean axioms) witness 1: the 3-line general-position coordinate
  triangle
in
`ℙ ℂ (Fin 3 → ℂ)` is admissible at `α = 1`, non-admissible at `α = 1/2`, and attains exact
equality `c₁²(Y, Δ_α) = 3 e_orb(Y, Δ_α)` for every `α ≤ 1`. -/
theorem complex_triangle_langerBMY_witness :
    ∃ 𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 3 ∧
        (∀ p : ℙ ℂ (Fin 3 → ℂ), pointMultiplicity 𝒜 p ≤ 2) ∧
        IsAdmissibleLangerWeight 𝒜 1 ∧ ¬ IsAdmissibleLangerWeight 𝒜 (1 / 2) ∧
        ∀ α : ℚ, α ≤ 1 → blownUpC1Sq 𝒜 α = 3 * orbifoldEulerNumber 𝒜 α := by classical
  obtain ⟨h01, h02, _, h12, _, _⟩ := cPt_pairwise_ne
  let S : Finset (ℙ ℂ (Fin 3 → ℂ)) := {cPt100, cPt010, cPt001}
  have hcard : (dualLineArrangement S).card = 3 := by
    rw [card_dualLineArrangement]; simp [S, Finset.card_insert_of_notMem, h01, h02, h12]
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  have hle2 : ∀ p : ℙ ℂ (Fin 3 → ℂ), pointMultiplicity (dualLineArrangement S) p ≤ 2 := fun p ↦ by
    have hsub : S ⊆ complexQuadPts := by intro x hx; simp [S, complexQuadPts] at hx ⊢; tauto
    have hle := Finset.card_le_card (Finset.filter_subset_filter (· ∈ dualLine p) hsub)
    rw [← projPointCount_def, ← projPointCount_def, ← pointMultiplicity_dualLineArrangement,
      ← pointMultiplicity_dualLineArrangement] at hle
    exact hle.trans (pointMultiplicity_dualLine_complexQuadPts_le_two p)
  refine ⟨dualLineArrangement S, h𝒜, hcard, hle2, ?_, ?_, fun α hα ↦ ?_⟩
  · rw [isAdmissibleLangerWeight_iff, hcard]
    refine ⟨by norm_num, by norm_num, by norm_num, fun p ↦ ?_⟩
    have h2 := Nat.cast_le (α := ℚ).mpr (hle2 p); push_cast at h2 ⊢; linarith
  · rw [isAdmissibleLangerWeight_iff, hcard]; rintro ⟨_, _, h3, _⟩; norm_num at h3
  · have hsub := three_mul_orbifoldEulerNumber_sub_blownUpC1Sq_of_le_two h𝒜 hle2 hα
    rw [hcard] at hsub; push_cast at hsub; linarith

/-- Base-case (under standard Lean axioms) witness 2: the 4-line general-position quadrangle in `ℙ ℂ
(Fin 3 → ℂ)`
is admissible for every `α ∈ [3/4, 1]` and satisfies strict inequality
`c₁²(Y, Δ_α) < 3 e_orb(Y, Δ_α)` for every nonzero `α ≤ 1`. -/
theorem complex_quadrangle_langerBMY_witness :
    ∃ 𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 4 ∧
        (∀ p : ℙ ℂ (Fin 3 → ℂ), pointMultiplicity 𝒜 p ≤ 2) ∧
        (∀ α : ℚ, 3 / 4 ≤ α → α ≤ 1 → IsAdmissibleLangerWeight 𝒜 α) ∧
        ∀ α : ℚ, α ≠ 0 → α ≤ 1 → blownUpC1Sq 𝒜 α < 3 * orbifoldEulerNumber 𝒜 α := by
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement complexQuadPts
  have hcard : (dualLineArrangement complexQuadPts).card = 4 :=
    (card_dualLineArrangement _).trans card_complexQuadPts
  have hle2 := pointMultiplicity_dualLine_complexQuadPts_le_two
  refine ⟨dualLineArrangement complexQuadPts, h𝒜, hcard, hle2, fun α h34 h1 ↦ ?_, fun α hne h1 ↦ ?_⟩
  · rw [isAdmissibleLangerWeight_iff, hcard]
    refine ⟨by linarith, h1, by push_cast; linarith, fun q ↦ ?_⟩
    have h2 := Nat.cast_le (α := ℚ).mpr (hle2 q); push_cast at h2 ⊢; nlinarith
  · have hsub := three_mul_orbifoldEulerNumber_sub_blownUpC1Sq_of_le_two h𝒜 hle2 h1
    rw [hcard] at hsub; have hpos : 0 < α ^ 2 := sq_pos_of_ne_zero hne; push_cast at hsub; linarith
/-- **Sharpness (under standard Lean axioms) counterexample**: the 7-line Fano plane arrangement in
`ℙ (ZMod 2) (Fin 3 → ZMod 2)` falsifies `SatisfiesLangerOrbifoldBMY (ZMod 2)`. -/
theorem not_satisfiesLangerOrbifoldBMY_zmod_two : ¬ SatisfiesLangerOrbifoldBMY (ZMod 2) := by
  classical
  intro hBMY; let P := ℙ (ZMod 2) (Fin 3 → ZMod 2); have _ : Fintype P := Fintype.ofFinite P
  have hPcard : Fintype.card P = 7 := by
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank (ZMod 2) (Fin 3 → ZMod 2)
      (by simp : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3),
      show Nat.card (ZMod 2) = 2 by simp]; decide
  have hord : Configuration.ProjectivePlane.order P P = 2 := by
    have hpts := Configuration.ProjectivePlane.card_points P P; rw [hPcard] at hpts; nlinarith
  let 𝒜 := dualLineArrangement (Finset.univ : Finset P)
  have h𝒜 : IsProjectiveLineArrangement 𝒜 := isProjectiveLineArrangement_dualLineArrangement _
  have hcard : 𝒜.card = 7 := by rw [card_dualLineArrangement, Finset.card_univ, hPcard]
  have hmult3 : ∀ p : P, pointMultiplicity 𝒜 p = 3 := fun p ↦ by
    rw [pointMultiplicity_dualLineArrangement, projPointCount_def, ← Fintype.card_subtype,
      Fintype.card_eq_nat_card]
    have hlc : Nat.card {q : P // p ∈ q} = 3 := by
      simpa [Configuration.lineCount, hord] using Configuration.ProjectivePlane.lineCount_eq P p
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ orthogonal_comm)).trans hlc
  have hineq := langer_concurrency_ineq_of_satisfiesLangerOrbifoldBMY hBMY h𝒜 fun p ↦ by
    rw [hmult3 p, hcard]; decide
  have ht3 : concurrencyCount 𝒜 3 = 7 := by
    rw [concurrencyCount_def, show singularPoints 𝒜 = Finset.univ from
      Finset.ext fun p ↦ by simp [mem_singularPoints_iff h𝒜, hmult3],
      Finset.filter_true_of_mem fun p _ ↦ hmult3 p, Finset.card_univ, hPcard]
  have hsum : ∑ k ∈ Finset.Icc (2 : ℕ) 7, (k : ℚ) * (concurrencyCount 𝒜 k : ℚ) = 21 := by
    rw [Finset.sum_eq_single 3 (fun k _ hne ↦ by
      rw [concurrencyCount_def, Finset.filter_eq_empty_iff.mpr fun p _ hp ↦
        hne (hp.symm.trans (hmult3 p))]; simp) (fun h ↦ False.elim (h (by decide))), ht3]
    norm_num
  rw [hcard, hsum] at hineq; norm_num at hineq
/-- **Characteristic-2 sharpness obstruction**: no field `K` of characteristic `2` satisfies
`SatisfiesLangerOrbifoldBMY K`, showing that characteristic zero is essential. -/
theorem not_satisfiesLangerOrbifoldBMY_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    ¬ SatisfiesLangerOrbifoldBMY K := fun hK ↦
  not_satisfiesLangerOrbifoldBMY_zmod_two
    (satisfiesLangerOrbifoldBMY_of_ringHom (ZMod.castHom dvd_rfl K) hK)
end Projectivization

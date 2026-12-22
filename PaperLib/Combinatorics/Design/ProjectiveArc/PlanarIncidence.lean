module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic

import PaperLib.Combinatorics.Design.ProjectiveArc.Quotient
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Planar Projective Incidence and Near-Maximal Line Counting in `PG(2, q)`

This module develops line/pencil cardinalities in the projective plane
`PG(2, q) = ℙ F (Fin 3 → F)` over a finite field `F` of cardinality `q = Nat.card F`, general
first- and second-moment hyperplane double-counting identities in `ℙ F (Fin k → F)`, and the
complete line-counting theory for planar `((s + 1) * (q + 1), s + 2)`-arcs:

1. **Planar line and pencil geometry (`PG(2, q)`)**:
   cardinality `q + 1` of lines, unique join lines `joinLine P Q`, unique intersection points of
   distinct lines, `q^2 + q + 1` points and lines in the plane, and `q + 1` lines through a point.
2. **Hyperplane double-counting identities (`PG(k - 1, q)`)**:
   first- and second-moment incidence sums `sum_hyperplanes_inter_ncard` and
   `sum_hyperplanes_inter_pair_ncard`, together with off-arc point pencil counting
   `sum_hyperplanes_through_inter_fin_three`.
3. **Planar `((s + 1) * (q + 1), s + 2)`-arc line counts**:
   unique tangent line at each arc point `P ∈ K` (`exists_unique_tangent_through_point_fin_three`),
   the `{0, s + 1, s + 2}` line-intersection trichotomy
   (`ncard_inter_mem_of_isProjectiveArc_fin_three`), exact tangent count `q + 1`
   (`ncard_tangents_of_isProjectiveArc_fin_three`), external-line identity
   `(s + 2) * b₀ + q * (s + 1) = q^2` (`ncard_externals_of_isProjectiveArc_fin_three`), off-arc
   point line counts (`offArc_line_counts_of_isProjectiveArc_fin_three`), and first/second external
   moments (`external_moment_identities_fin_three`).

## Main results

* `PaperLib.Projectivization.ncard_hyperplane_fin_three`,
  `PaperLib.Projectivization.isProjectiveHyperplane_joinLine_fin_three`,
  `PaperLib.Projectivization.eq_joinLine_of_isProjectiveHyperplane_fin_three`,
  `PaperLib.Projectivization.exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three`,
  `PaperLib.Projectivization.ncard_univ_fin_three`,
  `PaperLib.Projectivization.ncard_hyperplanes_fin_three`,
  `PaperLib.Projectivization.ncard_hyperplanes_through_fin_three`: planar line and pencil geometry.
* `PaperLib.Projectivization.sum_hyperplanes_inter_ncard`,
  `PaperLib.Projectivization.sum_hyperplanes_inter_pair_ncard`,
  `PaperLib.Projectivization.sum_hyperplanes_through_inter_fin_three`: hyperplane incidence double
  counting.
* `PaperLib.Projectivization.exists_unique_tangent_through_point_fin_three`,
  `PaperLib.Projectivization.ncard_inter_mem_of_isProjectiveArc_fin_three`,
  `PaperLib.Projectivization.ncard_tangents_of_isProjectiveArc_fin_three`,
  `PaperLib.Projectivization.ncard_externals_of_isProjectiveArc_fin_three`,
  `PaperLib.Projectivization.offArc_line_counts_of_isProjectiveArc_fin_three`,
  `PaperLib.Projectivization.external_moment_identities_fin_three`: planar arc line-intersection
  counts and moment identities.

## References

* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* P. Dembowski, *Finite Geometries*, Springer, 1968, `doi:10.1007/978-3-642-62012-6`.
* B. Segre, *Ovals in a Finite Projective Plane*, Canad. J. Math. **7** (1955), 414–416,
  `doi:10.4153/cjm-1955-045-x`.
* J. W. P. Hirschfeld and L. Storme, *The packing problem in statistics, coding theory and
  finite projective spaces*, J. Statist. Plann. Inference **72** (1998), 355–380,
  `doi:10.1016/s0378-3758(98)00043-3`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = {x : α | P x}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext x; simp

private lemma finite_subspace (F : Type*) [Field F] [Finite F] (k : ℕ) :
    Finite (Projectivization.Subspace F (Fin k → F)) := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Projectivization.Subspace F (Fin k → F) →
    Set (ℙ F (Fin k → F)))
    SetLike.coe_injective

@[instance_reducible]
private noncomputable def fintypePointFinThree (F : Type*) [Field F] [Finite F] :
    Fintype (ℙ F (Fin 3 → F)) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  exact Fintype.ofFinite _

@[instance_reducible]
private noncomputable def fintypeSubspaceFinThree (F : Type*) [Field F] [Finite F] :
    Fintype (Projectivization.Subspace F (Fin 3 → F)) :=
  @Fintype.ofFinite _ (finite_subspace F 3)

private lemma exists_unique_pos_of_sum_eq_one {α : Type*} (s : Finset α)
    (f : α → ℕ) (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  classical
  have hex : ∃ x₀ ∈ s, 0 < f x₀ := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ x ∈ s, f x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx)
    omega
  obtain ⟨x₀, hx₀s, hx₀pos⟩ := hex
  have hx₀le : f x₀ ≤ 1 := by
    have h1 : f x₀ ≤ ∑ x ∈ s, f x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx₀s
    omega
  refine ⟨x₀, hx₀s, by omega, fun x hxs hxne ↦ ?_⟩
  have h2 : f x₀ + f x ≤ ∑ y ∈ s, f y := by
    rw [← Finset.sum_pair hxne.symm]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hx₀s,
      Finset.singleton_subset_iff.mpr hxs⟩)
  omega

section PlanarLines

variable {F : Type*} [Field F] [Finite F]

/-- Every hyperplane `H` in `ℙ F (Fin 3 → F)` has cardinality `Nat.card F + 1`. -/
theorem ncard_hyperplane_fin_three {H : Projectivization.Subspace F (Fin 3 →
    F)} (hH : IsProjectiveHyperplane H) :
    (H : Set (ℙ F (Fin 3 → F))).ncard = Nat.card F + 1 := by
  have hdim : Module.finrank F H.submodule = 2 := by
    have := hH.finrank_submodule
    rw [Module.finrank_fin_fun] at this
    omega
  let f : ℙ F H.submodule → ℙ F (Fin 3 → F) :=
    Projectivization.map H.submodule.subtype H.submodule.subtype_injective
  have hf_inj : Function.Injective f :=
    Projectivization.map_injective H.submodule.subtype H.submodule.subtype_injective
  have hf_range : Set.range f = (H : Set (ℙ F (Fin 3 → F))) := by
    ext P
    constructor
    · rintro ⟨Q, rfl⟩
      induction Q using Projectivization.ind with | h w hw =>
      dsimp only [f]
      rw [SetLike.mem_coe, Projectivization.map_mk, ← Subspace.mem_submodule_iff]
      exact w.property
    · intro hP
      induction P using Projectivization.ind with | h v hv =>
      have hvH : v ∈ H.submodule := (Subspace.mem_submodule_iff H hv).mpr hP
      have hv0 : (⟨v, hvH⟩ : H.submodule) ≠ 0 := fun h0 ↦ hv (congrArg Subtype.val h0)
      exact ⟨mk F ⟨v, hvH⟩ hv0, Projectivization.map_mk _ _ _ _⟩
  rw [← hf_range, Set.ncard_range_of_injective hf_inj, card_of_finrank_two F H.submodule hdim]

omit [Finite F] in
/-- Two distinct points `P₁ ≠ P₂` in `ℙ F (Fin 3 → F)` determine a hyperplane `joinLine P₁ P₂`. -/
theorem isProjectiveHyperplane_joinLine_fin_three {P₁ P₂ : ℙ F (Fin 3 → F)} (hne : P₁ ≠ P₂) :
    IsProjectiveHyperplane (joinLine P₁ P₂) := by
  rw [isProjectiveHyperplane_iff, finrank_submodule_joinLine_eq_two_iff.mpr hne,
    Module.finrank_fin_fun]

omit [Finite F] in
/-- Any hyperplane containing two distinct points `P₁ ≠ P₂` in `ℙ F (Fin 3 → F)` equals
`joinLine P₁ P₂`. -/
theorem eq_joinLine_of_isProjectiveHyperplane_fin_three {P₁ P₂ : ℙ F (Fin 3 → F)} (hne : P₁ ≠ P₂)
    {H : Projectivization.Subspace F (Fin 3 →
      F)} (hH : IsProjectiveHyperplane H) (h1 : P₁ ∈ H) (h2 : P₂ ∈ H) :
    H = joinLine P₁ P₂ := by
  apply Subspace.submodule.injective
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨h1, h2⟩)
  · rw [finrank_submodule_joinLine_eq_two_iff.mpr hne]
    have := hH.finrank_submodule
    rw [Module.finrank_fin_fun] at this
    omega

omit [Finite F] in
/-- Any two distinct hyperplanes (lines) in `ℙ F (Fin 3 → F)` intersect in a unique point. -/
theorem exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three
    {H₁ H₂ : Projectivization.Subspace F (Fin 3 → F)}
    (h1 : IsProjectiveHyperplane H₁) (h2 : IsProjectiveHyperplane H₂) (hne : H₁ ≠ H₂) :
    ∃! Q : ℙ F (Fin 3 → F), Q ∈ H₁ ∧ Q ∈ H₂ := by
  have h1d : Module.finrank F H₁.submodule = 2 := by
    have := h1.finrank_submodule; rw [Module.finrank_fin_fun] at this; omega
  have h2d : Module.finrank F H₂.submodule = 2 := by
    have := h2.finrank_submodule; rw [Module.finrank_fin_fun] at this; omega
  have hsup : H₁.submodule ⊔ H₂.submodule = ⊤ := by
    by_contra hntop
    have hlt := Submodule.finrank_lt hntop
    rw [Module.finrank_fin_fun] at hlt
    have hle1 : 2 ≤ Module.finrank F ↥(H₁.submodule ⊔ H₂.submodule) :=
      h1d ▸ Submodule.finrank_mono le_sup_left
    have hdim_eq : Module.finrank F ↥(H₁.submodule ⊔ H₂.submodule) = 2 := by omega
    have heq1 := Submodule.eq_of_le_of_finrank_eq
      (le_sup_left : H₁.submodule ≤ H₁.submodule ⊔ H₂.submodule) (h1d.trans hdim_eq.symm)
    have heq2 := Submodule.eq_of_le_of_finrank_eq
      (le_sup_right : H₂.submodule ≤ H₁.submodule ⊔ H₂.submodule) (h2d.trans hdim_eq.symm)
    exact hne (Subspace.submodule.injective (heq1.trans heq2.symm))
  have hinf : Module.finrank F ↥(H₁.submodule ⊓ H₂.submodule) = 1 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq H₁.submodule H₂.submodule
    rw [hsup, finrank_top, Module.finrank_fin_fun, h1d, h2d] at hg
    omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := ↥(H₁.submodule ⊓ H₂.submodule))).mp (by omega)
  have hv0' : v ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
  let Q := mk F v hv0'
  have hQ1 : Q ∈ H₁ := (Subspace.mem_submodule_iff H₁ hv0').mp hv.1
  have hQ2 : Q ∈ H₂ := (Subspace.mem_submodule_iff H₂ hv0').mp hv.2
  refine ⟨Q, ⟨hQ1, hQ2⟩, fun Q' ⟨hQ'1, hQ'2⟩ ↦ ?_⟩
  by_contra hQQ'
  have heq1 := eq_joinLine_of_isProjectiveHyperplane_fin_three hQQ' h1 hQ'1 hQ1
  have heq2 := eq_joinLine_of_isProjectiveHyperplane_fin_three hQQ' h2 hQ'2 hQ2
  exact hne (heq1.trans heq2.symm)

/-- Total cardinality of `ℙ F (Fin 3 → F)` is `q ^ 2 + q + 1` where `q = Nat.card F`. -/
theorem ncard_univ_fin_three :
    (Set.univ : Set (ℙ F (Fin 3 → F))).ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [Set.ncard_univ, Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun _)]
  simp [Finset.sum_range_succ]
  ring

/-- Total number of hyperplanes (lines) in `ℙ F (Fin 3 → F)` is
`Nat.card F ^ 2 + Nat.card F + 1`. -/
theorem ncard_hyperplanes_fin_three :
    {H : Projectivization.Subspace F (Fin 3 → F) | IsProjectiveHyperplane H}.ncard =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [ncard_hyperplanes 3]
  simp [Finset.sum_range_succ]
  ring

/-- The set of hyperplanes in `ℙ F (Fin 3 → F)` containing a point `P` has cardinality
`Nat.card F + 1`. -/
theorem ncard_hyperplanes_through_fin_three (P : ℙ F (Fin 3 → F)) :
    {H : Projectivization.Subspace F (Fin 3 →
      F) | IsProjectiveHyperplane H ∧ P ∈ H}.ncard = Nat.card F + 1 := by
  rw [ncard_hyperplanes_through P]
  simp [Finset.sum_range_succ]
  ring

end PlanarLines

section IncidenceDoubleCounting

variable {F : Type*} [Field F] [Finite F]

/-- First-moment incidence identity: summing `(K ∩ H).ncard` over all hyperplanes `H` of
`ℙ F (Fin k → F)` equals `K.ncard * (∑ i ∈ range (k - 1), q ^ i)`. -/
theorem sum_hyperplanes_inter_ncard {k : ℕ}
    (K : Set (ℙ F (Fin k → F))) (hyps : Finset (Projectivization.Subspace F (Fin k → F)))
    (hhyps : ∀ H, H ∈ hyps ↔ IsProjectiveHyperplane H) :
    ∑ H ∈ hyps, (K ∩ (H : Set (ℙ F (Fin k → F)))).ncard =
      K.ncard * (∑ i ∈ Finset.range (k - 1), Nat.card F ^ i) := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  let Kf := (Set.toFinite K).toFinset
  have hKf : ∀ H : Projectivization.Subspace F (Fin k → F),
      (K ∩ (H : Set (ℙ F (Fin k → F)))).ncard = ∑ P ∈ Kf, if P ∈ H then 1 else 0 := fun H ↦ by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1; ext P; simp [Kf]
  simp_rw [hKf]
  rw [Finset.sum_comm]
  have hinner : ∀ P ∈ Kf,
      (∑ H ∈ hyps, if P ∈ H then 1 else 0) =
        ∑ i ∈ Finset.range (k - 1), Nat.card F ^ i := fun P _ ↦ by
    rw [← Finset.card_filter, ← ncard_hyperplanes_through P, ← Set.ncard_coe_finset]
    congr 1; ext H; simp [hhyps H]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset]

private lemma finset_card_mul_sub_one_eq_sum {α : Type*} [DecidableEq α] (A : Finset α) :
    A.card * (A.card - 1) = ∑ x ∈ A, ∑ y ∈ A, if x ≠ y then 1 else 0 := by
  have h1 : ∀ x ∈ A, (∑ y ∈ A, if x ≠ y then 1 else 0) = A.card - 1 := fun x hx ↦ by
    rw [← Finset.card_filter, show A.filter (x ≠ ·) = A.erase x by
      ext y; simp [Finset.mem_erase, ne_comm, and_comm], Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

/-- Second-moment incidence identity: summing `(K ∩ H).ncard * ((K ∩ H).ncard - 1)` over all
hyperplanes `H` of `ℙ F (Fin k → F)` equals
`K.ncard * (K.ncard - 1) * (∑ i ∈ range (k - 2), q ^ i)`. -/
theorem sum_hyperplanes_inter_pair_ncard {k : ℕ}
    (K : Set (ℙ F (Fin k → F))) (hyps : Finset (Projectivization.Subspace F (Fin k → F)))
    (hhyps : ∀ H, H ∈ hyps ↔ IsProjectiveHyperplane H) :
    ∑ H ∈ hyps, (K ∩ (H : Set (ℙ F (Fin k → F)))).ncard *
        ((K ∩ (H : Set (ℙ F (Fin k → F)))).ncard - 1) =
      K.ncard * (K.ncard - 1) * (∑ i ∈ Finset.range (k - 2), Nat.card F ^ i) := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  let Kf := (Set.toFinite K).toFinset
  have hKf : ∀ H : Projectivization.Subspace F (Fin k → F),
      (K ∩ (H : Set (ℙ F (Fin k → F)))).ncard *
          ((K ∩ (H : Set (ℙ F (Fin k → F)))).ncard - 1) =
        ∑ P ∈ Kf, ∑ Q ∈ Kf, if P ≠ Q ∧ P ∈ H ∧ Q ∈ H then 1 else 0 := fun H ↦ by
    let A := Kf.filter fun P ↦ P ∈ H
    have hA_card : A.card = (K ∩ (H : Set (ℙ F (Fin k → F)))).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext P; simp [A, Kf]
    rw [← hA_card, finset_card_mul_sub_one_eq_sum]
    have houter : (∑ P ∈ A, ∑ Q ∈ A, if P ≠ Q then 1 else 0) =
        ∑ P ∈ Kf, ∑ Q ∈ A, if P ≠ Q ∧ P ∈ H then 1 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases hPH : P ∈ H <;> simp [hPH]
    rw [houter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hQH : Q ∈ H <;> simp [hQH]
  simp_rw [hKf]
  rw [Finset.sum_comm]
  have hinner : ∀ P ∈ Kf,
      (∑ H ∈ hyps, ∑ Q ∈ Kf, if P ≠ Q ∧ P ∈ H ∧ Q ∈ H then 1 else 0) =
        (K.ncard - 1) * (∑ i ∈ Finset.range (k - 2), Nat.card F ^ i) := fun P hP ↦ by
    rw [Finset.sum_comm]
    have hQ : ∀ Q ∈ Kf,
        (∑ H ∈ hyps, if P ≠ Q ∧ P ∈ H ∧ Q ∈ H then 1 else 0) =
          if P ≠ Q then ∑ i ∈ Finset.range (k - 2), Nat.card F ^ i else 0 := fun Q _ ↦ by
      by_cases hPQ : P ≠ Q
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hPQ h]
        have hiff : ∀ H : Projectivization.Subspace F (Fin k → F),
            (P ≠ Q ∧ P ∈ H ∧ Q ∈ H) ↔ (P ∈ H ∧ Q ∈ H) := fun _ ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨hPQ, h⟩⟩
        simp_rw [hiff]
        rw [← Finset.card_filter, ← ncard_hyperplanes_through_pair hPQ, ← Set.ncard_coe_finset]
        congr 1; ext H; simp [hhyps H]
      · simp [hPQ]
    rw [Finset.sum_congr rfl hQ, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      show Kf.filter (P ≠ ·) = Kf.erase P by ext Q; simp [Finset.mem_erase, ne_comm, and_comm],
      Finset.card_erase_of_mem hP, ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset, mul_assoc]

/-- Partitioning `K ⊆ ℙ F (Fin 3 → F)` along the pencil of lines through an off-arc point `Q ∉ K`:
summing `(K ∩ H).ncard` over all lines `H` containing `Q` equals `K.ncard`. -/
theorem sum_hyperplanes_through_inter_fin_three (K : Set (ℙ F (Fin 3 → F)))
    {Q : ℙ F (Fin 3 → F)} (hQK : Q ∉ K)
    (hypsQ : Finset (Projectivization.Subspace F (Fin 3 → F)))
    (hhypsQ : ∀ H, H ∈ hypsQ ↔ IsProjectiveHyperplane H ∧ Q ∈ H) :
    ∑ H ∈ hypsQ, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard = K.ncard := by
  classical
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  let Kf := (Set.toFinite K).toFinset
  have hKf : ∀ H : Projectivization.Subspace F (Fin 3 → F),
      (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard = ∑ P ∈ Kf, if P ∈ H then 1 else 0 := fun H ↦ by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1; ext P; simp [Kf]
  simp_rw [hKf]
  rw [Finset.sum_comm]
  have hinner : ∀ P ∈ Kf, (∑ H ∈ hypsQ, if P ∈ H then 1 else 0) = 1 := fun P hPK ↦ by
    have hPQ : P ≠ Q := fun heq ↦ hQK (heq ▸ (Set.toFinite K).mem_toFinset.mp hPK)
    rw [← Finset.card_filter]
    have hset : ((hypsQ.filter fun H ↦ P ∈ H : Finset _) : Set (Projectivization.Subspace F (Fin 3 →
      F))) =
        {joinLine P Q} := by
      ext H
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hhypsQ H, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hH, hQ⟩, hP⟩ ↦ eq_joinLine_of_isProjectiveHyperplane_fin_three hPQ hH hP hQ,
        fun h ↦ h ▸ ⟨⟨isProjectiveHyperplane_joinLine_fin_three hPQ, mem_joinLine_right _ _⟩,
          mem_joinLine_left _ _⟩⟩
    rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset]

end IncidenceDoubleCounting

section PlanarArcLineCounts

variable {F : Type*} [Field F] [Finite F]

/-- **Planar arc-point tangent uniqueness**: for an `((s + 1) * (q + 1), s + 2)`-arc `K` in
`ℙ F (Fin 3 → F)` and any point `P ∈ K`, there is a unique tangent line `H₀` through `P` (meeting
`K` in `s + 1` points), and every other line `H ≠ H₀` through `P` is a secant line. -/
theorem exists_unique_tangent_through_point_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    {P : ℙ F (Fin 3 → F)} (hPK : P ∈ K) :
    ∃! H₀ : Projectivization.Subspace F (Fin 3 → F),
      IsProjectiveHyperplane H₀ ∧ P ∈ H₀ ∧ IsTangentHyperplane K (s + 2) H₀ ∧
      (K ∩ H₀).ncard = s + 1 ∧
      ∀ H : Projectivization.Subspace F (Fin 3 → F), IsProjectiveHyperplane H → P ∈ H → H ≠ H₀ →
        IsSecantHyperplane K (s + 2) H := by
  classical
  have hK_iff := isProjectiveArc_iff.mp hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ := fintypePointFinThree F
  let _ := fintypeSubspaceFinThree F
  let Kf := (Set.toFinite K).toFinset
  let Kpf := Kf.erase P
  have hP_Kf : P ∈ Kf := (Set.toFinite K).mem_toFinset.mpr hPK
  have hKpf_card : Kpf.card = (s + 1) * (Nat.card F + 1) - 1 := by
    rw [Finset.card_erase_of_mem hP_Kf, ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset,
      hK_iff.2.2.1]
  let hypsP := Finset.univ.filter fun L : Projectivization.Subspace F (Fin 3 →
    F) ↦ IsProjectiveHyperplane L ∧ P ∈ L
  have hhypsP_card : hypsP.card = Nat.card F + 1 := by
    rw [card_filter_eq_ncard, ncard_hyperplanes_through_fin_three P]
  have hsum : ∑ L ∈ hypsP, ((K ∩ (L : Set _)).ncard - 1) =
      (s + 1) * (Nat.card F + 1) - 1 := by
    have hterm : ∀ L ∈ hypsP, (K ∩ (L : Set _)).ncard - 1 =
        ∑ Q ∈ Kpf, if Q ∈ L then 1 else 0 := fun L hL ↦ by
      have hPL : P ∈ L := (Finset.mem_filter.mp hL).2.2
      let AL := Kf.filter fun Q ↦ Q ∈ L
      have hAL_card : AL.card = (K ∩ (L : Set _)).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext Q; simp [AL, Kf]
      have hPAL : P ∈ AL := Finset.mem_filter.mpr ⟨hP_Kf, hPL⟩
      rw [← hAL_card, ← Finset.card_erase_of_mem hPAL, ← Finset.card_filter]
      congr 1; ext Q; simp [AL, Kpf, Finset.mem_erase, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ Q ∈ Kpf, (∑ L ∈ hypsP, if Q ∈ L then 1 else 0) = 1 := fun Q hQ ↦ by
      have hQP : Q ≠ P := (Finset.mem_erase.mp hQ).1
      rw [← Finset.card_filter]
      have hset : ((hypsP.filter fun L ↦ Q ∈ L : Finset _) : Set _) = {joinLine Q P} := by
        ext L
        simp only [Finset.coe_filter, hypsP, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨hL, h2⟩, h1⟩ ↦ eq_joinLine_of_isProjectiveHyperplane_fin_three hQP hL h1 h2,
          fun h ↦ h ▸ ⟨⟨isProjectiveHyperplane_joinLine_fin_three hQP, mem_joinLine_right _ _⟩,
            mem_joinLine_left _ _⟩⟩
      rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one, hKpf_card]
  have hle : ∀ L ∈ hypsP, (K ∩ (L : Set _)).ncard - 1 ≤ s + 1 := fun L hL ↦ by
    have hle_r := hK_iff.2.2.2.1 L (Finset.mem_filter.mp hL).2.1
    omega
  have hpos_L : ∀ L ∈ hypsP, 1 ≤ (K ∩ (L : Set _)).ncard := fun L hL ↦
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPK, (Finset.mem_filter.mp hL).2.2⟩
  have hgap : ∑ L ∈ hypsP, (s + 1 - ((K ∩ (L : Set _)).ncard - 1)) = 1 := by
    have h1 : ∑ L ∈ hypsP, ((s + 1 - ((K ∩ (L : Set _)).ncard - 1)) +
        ((K ∩ (L : Set _)).ncard - 1)) = ∑ _L ∈ hypsP, (s + 1) :=
      Finset.sum_congr rfl fun L hL ↦ Nat.sub_add_cancel (hle L hL)
    rw [Finset.sum_add_distrib, Finset.sum_const, hhypsP_card, smul_eq_mul, hsum,
      mul_comm (Nat.card F + 1)] at h1
    have hpos_prod : 1 ≤ (s + 1) * (Nat.card F + 1) :=
      Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos _)
    omega
  obtain ⟨H₀, hH₀_mem, hH₀_gap, hH₀_uniq⟩ := exists_unique_pos_of_sum_eq_one hypsP _ hgap
  obtain ⟨hH₀_hyp, hPH₀⟩ := (Finset.mem_filter.mp hH₀_mem).2
  have hH₀_le := hle H₀ hH₀_mem
  have hH₀_pos := hpos_L H₀ hH₀_mem
  have hH₀_card : (K ∩ (H₀ : Set _)).ncard = s + 1 := by omega
  have hH₀_tan : IsTangentHyperplane K (s + 2) H₀ :=
    isTangentHyperplane_iff.mpr ⟨hH₀_hyp, by omega, by omega⟩
  have hsec : ∀ H : Projectivization.Subspace F (Fin 3 → F), IsProjectiveHyperplane H → P ∈ H →
    H ≠ H₀ →
      IsSecantHyperplane K (s + 2) H := fun H hH hPH hHne ↦ by
    have hHm : H ∈ hypsP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hPH⟩
    have hz := hH₀_uniq H hHm hHne
    have hHl := hle H hHm
    have hHp := hpos_L H hHm
    exact isSecantHyperplane_iff.mpr ⟨hH, by omega⟩
  refine ⟨H₀, ⟨hH₀_hyp, hPH₀, hH₀_tan, hH₀_card, hsec⟩, ?_⟩
  rintro H ⟨hH_hyp, hPH, hH_tan, -, -⟩
  by_contra hne
  have hs := isSecantHyperplane_iff.mp (hsec H hH_hyp hPH hne)
  have ht := isTangentHyperplane_iff.mp hH_tan
  omega

/-- **Line-intersection trichotomy**: every hyperplane `H` in `ℙ F (Fin 3 → F)` meets an
`((s + 1) * (q + 1), s + 2)`-arc `K` in `0`, `s + 1`, or `s + 2` points. -/
theorem ncard_inter_mem_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    {H : Projectivization.Subspace F (Fin 3 → F)} (hH : IsProjectiveHyperplane H) :
    (K ∩ H).ncard ∈ ({0, s + 1, s + 2} : Set ℕ) := by
  by_cases h0 : (K ∩ H).ncard = 0
  · simp [h0]
  · have hne : (K ∩ (H : Set (ℙ F (Fin 3 → F)))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact h0 (by simp [hempty])
    obtain ⟨P, hPK, hPH⟩ := hne
    obtain ⟨H₀, ⟨_, -, -, hH₀_card, hsec⟩, _⟩ :=
      exists_unique_tangent_through_point_fin_three hK hPK
    by_cases heq : H = H₀
    · subst heq
      simp [hH₀_card]
    · have hs := isSecantHyperplane_iff.mp (hsec H hH hPH heq)
      simp [hs.2]

omit [Finite F] in
private lemma hyperplane_trichotomy_one {K : Set (ℙ F (Fin 3 → F))} {s : ℕ}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    {H : Projectivization.Subspace F (Fin 3 → F)} (hH : IsProjectiveHyperplane H)
    [Decidable (IsSecantHyperplane K (s + 2) H)]
    [Decidable (IsTangentHyperplane K (s + 2) H)]
    [Decidable (IsExternalHyperplane K H)] :
    (if IsSecantHyperplane K (s + 2) H then 1 else 0) +
      (if IsTangentHyperplane K (s + 2) H then 1 else 0) +
      (if IsExternalHyperplane K H then 1 else 0) = 1 := by
  rcases isSecant_or_isTangent_or_isExternal_of_isProjectiveArc hK hH with h1 | h2 | h3
  · have hs := isSecantHyperplane_iff.mp h1
    have hn2 : ¬ IsTangentHyperplane K (s + 2) H := fun ht ↦ by
      have := (isTangentHyperplane_iff.mp ht).2.2; omega
    have hn3 : ¬ IsExternalHyperplane K H := fun he ↦ by
      have := (isExternalHyperplane_iff.mp he).2; omega
    simp only [h1, ↓reduceIte, hn2, hn3]
  · have ht := isTangentHyperplane_iff.mp h2
    have hn1 : ¬ IsSecantHyperplane K (s + 2) H := fun hs ↦ by
      have := (isSecantHyperplane_iff.mp hs).2; omega
    have hn3 : ¬ IsExternalHyperplane K H := fun he ↦ by
      have := (isExternalHyperplane_iff.mp he).2; omega
    simp only [hn1, ↓reduceIte, h2, hn3]
  · have he := isExternalHyperplane_iff.mp h3
    have hn1 : ¬ IsSecantHyperplane K (s + 2) H := fun hs ↦ by
      have := (isSecantHyperplane_iff.mp hs).2; omega
    have hn2 : ¬ IsTangentHyperplane K (s + 2) H := fun ht ↦ by
      have := (isTangentHyperplane_iff.mp ht).2.1; omega
    simp only [hn1, ↓reduceIte, hn2, h3]

private lemma hyperplane_inter_trichotomy_split {K : Set (ℙ F (Fin 3 → F))} {s : ℕ}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    {H : Projectivization.Subspace F (Fin 3 → F)} (hH : IsProjectiveHyperplane H)
    [Decidable (IsSecantHyperplane K (s + 2) H)]
    [Decidable (IsTangentHyperplane K (s + 2) H)] :
    (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      (if IsSecantHyperplane K (s + 2) H then s + 2 else 0) +
        (if IsTangentHyperplane K (s + 2) H then s + 1 else 0) := by
  have hmem := ncard_inter_mem_of_isProjectiveArc_fin_three hK hH
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h0 | h1 | h2
  · have hn1 : ¬ IsSecantHyperplane K (s + 2) H := fun hs ↦ by
      have := (isSecantHyperplane_iff.mp hs).2; omega
    have hn2 : ¬ IsTangentHyperplane K (s + 2) H := fun ht ↦ by
      have := (isTangentHyperplane_iff.mp ht).2.1; omega
    simp only [hn1, ↓reduceIte, hn2, h0]
  · have hn1 : ¬ IsSecantHyperplane K (s + 2) H := fun hs ↦ by
      have := (isSecantHyperplane_iff.mp hs).2; omega
    have ht : IsTangentHyperplane K (s + 2) H :=
      isTangentHyperplane_iff.mpr ⟨hH, by omega, by omega⟩
    simp only [hn1, ↓reduceIte, ht, zero_add, h1]
  · have hs : IsSecantHyperplane K (s + 2) H := isSecantHyperplane_iff.mpr ⟨hH, h2⟩
    have hn2 : ¬ IsTangentHyperplane K (s + 2) H := fun ht ↦ by
      have := (isTangentHyperplane_iff.mp ht).2.2; omega
    simp only [hs, ↓reduceIte, hn2, add_zero, h2]

/-- Every `((s + 1) * (q + 1), s + 2)`-arc in `ℙ F (Fin 3 → F)` has exactly `Nat.card F + 1`
tangent lines (each meeting `K` in `s + 1` points). -/
theorem ncard_tangents_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2)) :
    {H : Projectivization.Subspace F (Fin 3 →
      F) | IsTangentHyperplane K (s + 2) H}.ncard = Nat.card F + 1 := by
  classical
  have hK_iff := isProjectiveArc_iff.mp hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ := fintypePointFinThree F
  let _ := fintypeSubspaceFinThree F
  let Kf := (Set.toFinite K).toFinset
  let Tf := Finset.univ.filter (IsTangentHyperplane K (s + 2))
  have hT_card : ∀ H ∈ Tf, (K ∩ (H : Set _)).ncard = s + 1 := fun H hH ↦ by
    have hT := isTangentHyperplane_iff.mp (Finset.mem_filter.mp hH).2
    have hmem := ncard_inter_mem_of_isProjectiveArc_fin_three hK hT.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | h2 <;> [exact absurd h0 (by have := hT.2.1; omega);
      exact h1; exact absurd h2 (by have := hT.2.2; omega)]
  have hP_uniq : ∀ P ∈ Kf, ∃! H ∈ Tf, P ∈ H := fun P hPK ↦ by
    have hPK' : P ∈ K := (Set.toFinite K).mem_toFinset.mp hPK
    obtain ⟨H₀, ⟨_, hPH₀, hT₀, -, hsec₀⟩, _⟩ :=
      exists_unique_tangent_through_point_fin_three hK hPK'
    refine ⟨H₀, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩, hPH₀⟩, ?_⟩
    rintro H ⟨hHTf, hPH⟩
    have hT := isTangentHyperplane_iff.mp (Finset.mem_filter.mp hHTf).2
    by_contra hne
    have hs := isSecantHyperplane_iff.mp (hsec₀ H hT.1 hPH hne)
    linarith [hs, hT.2.2]
  have hsum_left : ∑ H ∈ Tf, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      (s + 1) * Tf.card := by
    rw [Finset.sum_congr rfl fun H hH ↦ hT_card H hH, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_count : ∑ H ∈ Tf, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard = K.ncard := by
    have hKf : ∀ H : Projectivization.Subspace F (Fin 3 → F),
        (K ∩ (H : Set _)).ncard = ∑ P ∈ Kf, if P ∈ H then 1 else 0 := fun H ↦ by
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1; ext P; simp [Kf]
    simp_rw [hKf]
    rw [Finset.sum_comm]
    have h1 : ∀ P ∈ Kf, (∑ H ∈ Tf, if P ∈ H then 1 else 0) = 1 := fun P hPK ↦ by
      obtain ⟨H₀, ⟨hH₀, hPH₀⟩, huniq⟩ := hP_uniq P hPK
      rw [Finset.sum_eq_single H₀]
      · simp [hPH₀]
      · intro H hH hne
        have hnot : P ∉ H := fun hPH ↦ hne (huniq H ⟨hH, hPH⟩)
        simp [hnot]
      · intro hnot; exact absurd hH₀ hnot
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset]
  rw [hK_iff.2.2.1] at hsum_count
  have hTf_eq : Tf.card = Nat.card F + 1 :=
    Nat.mul_left_cancel (by omega : 0 < s + 1) (hsum_left.symm.trans hsum_count)
  rw [← hTf_eq, card_filter_eq_ncard]

/-- External-line count identity for an `((s + 1) * (q + 1), s + 2)`-arc in `ℙ F (Fin 3 → F)`:
`(s + 2) * b₀ + q * (s + 1) = q ^ 2`, where `b₀` is the number of external lines. -/
theorem ncard_externals_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2)) :
    (s + 2) * {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H}.ncard +
        Nat.card F * (s + 1) =
      Nat.card F ^ 2 := by
  classical
  have hK_iff := isProjectiveArc_iff.mp hK
  let _ := fintypeSubspaceFinThree F
  let hyps := (Finset.univ : Finset (Projectivization.Subspace F (Fin 3 →
    F))).filter IsProjectiveHyperplane
  let secF := hyps.filter fun H ↦ IsSecantHyperplane K (s + 2) H
  let tanF := hyps.filter fun H ↦ IsTangentHyperplane K (s + 2) H
  let extF := hyps.filter fun H ↦ IsExternalHyperplane K H
  have htan_eq : tanF.card = {H | IsTangentHyperplane K (s + 2) H}.ncard := by
    rw [← card_filter_eq_ncard]
    congr 1; ext H; simp [tanF, hyps, isTangentHyperplane_iff]
  have hext_eq : extF.card = {H | IsExternalHyperplane K H}.ncard := by
    rw [← card_filter_eq_ncard]
    congr 1; ext H; simp [extF, hyps, isExternalHyperplane_iff]
  have htotal : secF.card + tanF.card + extF.card = Nat.card F ^ 2 + Nat.card F + 1 := by
    have hsum : ∑ H ∈ hyps, ((if IsSecantHyperplane K (s + 2) H then 1 else 0) +
        (if IsTangentHyperplane K (s + 2) H then 1 else 0) +
        (if IsExternalHyperplane K H then 1 else 0)) = hyps.card := by
      rw [Finset.sum_congr rfl fun H hH ↦
          hyperplane_trichotomy_one hK (Finset.mem_filter.mp hH).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    rw [← ncard_hyperplanes_fin_three, ← card_filter_eq_ncard IsProjectiveHyperplane]
    exact hsum
  have hsum_inc : ∑ H ∈ hyps, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      (s + 1) * (Nat.card F + 1) * (Nat.card F + 1) := by
    have h := sum_hyperplanes_inter_ncard K hyps (fun H ↦ by simp [hyps])
    rw [hK_iff.2.2.1] at h
    simpa [Finset.sum_range_succ, add_comm] using h
  have hsum_split : ∑ H ∈ hyps, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      (s + 2) * secF.card + (s + 1) * tanF.card := by
    rw [Finset.sum_congr rfl fun H hH ↦
        hyperplane_inter_trichotomy_split hK (Finset.mem_filter.mp hH).2,
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_comm _ (s + 2), mul_comm _ (s + 1)]
    rfl
  have htan : tanF.card = Nat.card F + 1 :=
    htan_eq.trans (ncard_tangents_of_isProjectiveArc_fin_three hK)
  rw [← hext_eq]
  zify at htotal hsum_inc hsum_split htan ⊢
  linear_combination (s + 2 : ℤ) * htotal - htan + hsum_split - hsum_inc

/-- Off-arc point line counts: for an `((s + 1) * (q + 1), s + 2)`-arc `K` in `ℙ F (Fin 3 → F)`
and any point `Q ∉ K`, the counts `x, y, e` of secant, tangent, and external lines through `Q`
satisfy `x + y + e = q + 1`, `x = (s + 1) * e`, and `y + (s + 2) * e = q + 1`. -/
theorem offArc_line_counts_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    {Q : ℙ F (Fin 3 → F)} (hQK : Q ∉ K) :
    let x := {H : Projectivization.Subspace F (Fin 3 →
      F) | IsSecantHyperplane K (s + 2) H ∧ Q ∈ H}.ncard
    let y := {H : Projectivization.Subspace F (Fin 3 →
      F) | IsTangentHyperplane K (s + 2) H ∧ Q ∈ H}.ncard
    let e := {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H ∧ Q ∈ H}.ncard
    x + y + e = Nat.card F + 1 ∧ x = (s + 1) * e ∧ y + (s + 2) * e = Nat.card F + 1 := by
  classical
  intro x y e
  have hK_iff := isProjectiveArc_iff.mp hK
  let _ := fintypeSubspaceFinThree F
  let hypsQ := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 3 →
    F) ↦ IsProjectiveHyperplane H ∧ Q ∈ H
  have hhypsQ_hyp : ∀ H ∈ hypsQ, IsProjectiveHyperplane H := fun H hH ↦
    ((Finset.mem_filter.mp hH).2 : IsProjectiveHyperplane H ∧ Q ∈ H).1
  have hhypsQ : hypsQ.card = Nat.card F + 1 := by
    rw [card_filter_eq_ncard, ncard_hyperplanes_through_fin_three Q]
  have hx_card : (hypsQ.filter fun H ↦ IsSecantHyperplane K (s + 2) H).card = x := by
    dsimp only [x]; rw [← card_filter_eq_ncard]; congr 1; ext H
    simp [hypsQ, isSecantHyperplane_iff]; tauto
  have hy_card : (hypsQ.filter fun H ↦ IsTangentHyperplane K (s + 2) H).card = y := by
    dsimp only [y]; rw [← card_filter_eq_ncard]; congr 1; ext H
    simp [hypsQ, isTangentHyperplane_iff]; tauto
  have he_card : (hypsQ.filter fun H ↦ IsExternalHyperplane K H).card = e := by
    dsimp only [e]; rw [← card_filter_eq_ncard]; congr 1; ext H
    simp [hypsQ, isExternalHyperplane_iff]; tauto
  have htot : x + y + e = Nat.card F + 1 := by
    have hsum : ∑ H ∈ hypsQ, ((if IsSecantHyperplane K (s + 2) H then 1 else 0) +
        (if IsTangentHyperplane K (s + 2) H then 1 else 0) +
        (if IsExternalHyperplane K H then 1 else 0)) = hypsQ.card := by
      rw [Finset.sum_congr rfl fun H hH ↦
          hyperplane_trichotomy_one hK (hhypsQ_hyp H hH),
        Finset.sum_const, smul_eq_mul, mul_one]
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    rw [← hx_card, ← hy_card, ← he_card, ← hhypsQ]
    exact hsum
  have hsum_inc : ∑ H ∈ hypsQ, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      (s + 1) * (Nat.card F + 1) := by
    rw [← hK_iff.2.2.1]
    exact sum_hyperplanes_through_inter_fin_three K hQK hypsQ (fun H ↦ by simp [hypsQ])
  have hsum_split : (s + 2) * x + (s + 1) * y = (s + 1) * (Nat.card F + 1) := by
    rw [← hsum_inc, Finset.sum_congr rfl fun H hH ↦
        hyperplane_inter_trichotomy_split hK (hhypsQ_hyp H hH),
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, ← hx_card, ← hy_card, mul_comm _ (s + 2),
      mul_comm _ (s + 1)]
  refine ⟨htot, ?_, ?_⟩
  · zify at htot hsum_split ⊢; linear_combination hsum_split - (s + 1 : ℤ) * htot
  · zify at htot hsum_split ⊢; linear_combination (s + 2 : ℤ) * htot - hsum_split

/-- First and second moment identities for the external-line counts `e(Q)` across off-arc points
`Q ∉ K` of an `((s + 1) * (q + 1), s + 2)`-arc `K` in `ℙ F (Fin 3 → F)`. -/
theorem external_moment_identities_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2))
    (Kcf : Finset (ℙ F (Fin 3 → F))) (hKcf_mem : ∀ Q, Q ∈ Kcf ↔ Q ∉ K) :
    let b₀ := {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H}.ncard
    let eFn : ℙ F (Fin 3 → F) → ℕ := fun Q ↦
      {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H ∧ Q ∈ H}.ncard
    Kcf.card + (s + 1) * (Nat.card F + 1) = Nat.card F ^ 2 + Nat.card F + 1 ∧
      (∑ Q ∈ Kcf, eFn Q) = b₀ * (Nat.card F + 1) ∧
      (s + 2) * (∑ Q ∈ Kcf, eFn Q ^ 2) = Nat.card F * (∑ Q ∈ Kcf, eFn Q) := by
  classical
  intro b₀ eFn
  have hK_iff := isProjectiveArc_iff.mp hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ := fintypePointFinThree F
  let _ := fintypeSubspaceFinThree F
  let Ef := Finset.univ.filter (IsExternalHyperplane K)
  have hb₀_card : Ef.card = b₀ := card_filter_eq_ncard (IsExternalHyperplane K)
  have hKcf_card : Kcf.card + (s + 1) * (Nat.card F + 1) = Nat.card F ^ 2 + Nat.card F + 1 := by
    let Kf := Finset.univ.filter fun Q : ℙ F (Fin 3 → F) ↦ Q ∈ K
    have hKf : Kf.card = (s + 1) * (Nat.card F + 1) := by
      rw [card_filter_eq_ncard]; exact hK_iff.2.2.1
    have hdisj : Disjoint Kcf Kf := by
      rw [Finset.disjoint_left]; intro Q h1 h2
      exact (hKcf_mem Q).mp h1 (Finset.mem_filter.mp h2).2
    have hunion : Kcf ∪ Kf = Finset.univ := by
      ext Q; simp only [Finset.mem_union, hKcf_mem Q, Kf, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    have hpart := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      ncard_univ_fin_three, hKf] at hpart
    exact hpart.symm
  have hsum_e : (∑ Q ∈ Kcf, eFn Q) = b₀ * (Nat.card F + 1) := by
    have heQ : ∀ Q ∈ Kcf, eFn Q = ∑ H ∈ Ef, if Q ∈ H then 1 else 0 := fun Q _ ↦ by
      dsimp only [eFn]
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1; ext H; simp [Ef, and_comm]
    rw [Finset.sum_congr rfl heQ, Finset.sum_comm]
    have hH_sub : ∀ H ∈ Ef, ∀ Q : ℙ F (Fin 3 → F), Q ∈ H → Q ∈ Kcf := fun H hH Q hQH ↦ by
      rw [hKcf_mem Q]
      intro hQK
      have hE := isExternalHyperplane_iff.mp (Finset.mem_filter.mp hH).2
      have hpos : 0 < (K ∩ (H : Set _)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨Q, hQK, hQH⟩
      omega
    have hinner : ∀ H ∈ Ef, (∑ Q ∈ Kcf, if Q ∈ H then 1 else 0) = Nat.card F + 1 :=
      fun H hH ↦ by
        have hE := isExternalHyperplane_iff.mp (Finset.mem_filter.mp hH).2
        rw [← Finset.card_filter, ← ncard_hyperplane_fin_three hE.1, ← Set.ncard_coe_finset]
        congr 1; ext Q; simp only [Finset.coe_filter, Set.mem_ofPred_eq, SetLike.mem_coe]
        exact ⟨fun ⟨_, hQH⟩ ↦ hQH, fun hQH ↦ ⟨hH_sub H hH Q hQH, hQH⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hb₀_card]
  have hsum_e_pair : (∑ Q ∈ Kcf, eFn Q * (eFn Q - 1)) = b₀ * (b₀ - 1) := by
    have he2Q : ∀ Q ∈ Kcf, eFn Q * (eFn Q - 1) =
        ∑ H₁ ∈ Ef, ∑ H₂ ∈ Ef, if H₁ ≠ H₂ ∧ Q ∈ H₁ ∧ Q ∈ H₂ then 1 else 0 := fun Q _ ↦ by
      let E_Q := Ef.filter fun H ↦ Q ∈ H
      have hEQ_card : E_Q.card = eFn Q := by
        dsimp only [eFn]
        rw [← Set.ncard_coe_finset]; congr 1; ext H; simp [E_Q, Ef, and_comm]
      rw [← hEQ_card, finset_card_mul_sub_one_eq_sum]
      have houter : (∑ H₁ ∈ E_Q, ∑ H₂ ∈ E_Q, if H₁ ≠ H₂ then 1 else 0) =
          ∑ H₁ ∈ Ef, ∑ H₂ ∈ E_Q, if H₁ ≠ H₂ ∧ Q ∈ H₁ then 1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
        by_cases hQ1 : Q ∈ H₁ <;> simp [hQ1]
      rw [houter]
      refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
      by_cases hQ2 : Q ∈ H₂ <;> simp [hQ2]
    rw [Finset.sum_congr rfl he2Q, Finset.sum_comm]
    have hinner : ∀ H₁ ∈ Ef,
        (∑ Q ∈ Kcf, ∑ H₂ ∈ Ef, if H₁ ≠ H₂ ∧ Q ∈ H₁ ∧ Q ∈ H₂ then 1 else 0) = b₀ - 1 :=
      fun H₁ hH₁ ↦ by
        rw [Finset.sum_comm]
        have hH₂ : ∀ H₂ ∈ Ef,
            (∑ Q ∈ Kcf, if H₁ ≠ H₂ ∧ Q ∈ H₁ ∧ Q ∈ H₂ then 1 else 0) =
              if H₁ ≠ H₂ then 1 else 0 := fun H₂ hH₂ ↦ by
          by_cases hne : H₁ ≠ H₂
          · have hE1 := isExternalHyperplane_iff.mp (Finset.mem_filter.mp hH₁).2
            have hE2 := isExternalHyperplane_iff.mp (Finset.mem_filter.mp hH₂).2
            obtain ⟨Q₀, ⟨hQ01, hQ02⟩, huniq⟩ :=
              exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three hE1.1 hE2.1 hne
            have hQ0Kcf : Q₀ ∈ Kcf := by
              rw [hKcf_mem Q₀]
              intro hQK
              have hpos : 0 < (K ∩ (H₁ : Set _)).ncard :=
                (Set.ncard_pos (Set.toFinite _)).mpr ⟨Q₀, hQK, hQ01⟩
              omega
            rw [Finset.sum_eq_single Q₀]
            · simp [hne, hQ01, hQ02]
            · intro Q _ hQne
              have hnot : ¬ (H₁ ≠ H₂ ∧ Q ∈ H₁ ∧ Q ∈ H₂) := fun ⟨_, h1, h2⟩ ↦
                hQne (huniq Q ⟨h1, h2⟩)
              simp [hnot]
            · intro hnot; exact absurd hQ0Kcf hnot
          · simp [hne]
        rw [Finset.sum_congr rfl hH₂, ← Finset.card_filter,
          show Ef.filter (H₁ ≠ ·) = Ef.erase H₁ by
            ext H₂; simp [Finset.mem_erase, ne_comm, and_comm],
          Finset.card_erase_of_mem hH₁, hb₀_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hb₀_card]
  have hsum_e2 : (∑ Q ∈ Kcf, eFn Q ^ 2) = b₀ * (b₀ + Nat.card F) := by
    have hsq : ∀ Q ∈ Kcf, eFn Q ^ 2 = eFn Q * (eFn Q - 1) + eFn Q := fun Q _ ↦ by
      rcases eFn Q with _ | e
      · simp
      · rw [Nat.add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, hsum_e_pair, hsum_e]
    rcases b₀ with _ | b₀'
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have hb₀_eq := ncard_externals_of_isProjectiveArc_fin_three hK
  change (s + 2) * b₀ + Nat.card F * (s + 1) = Nat.card F ^ 2 at hb₀_eq
  refine ⟨hKcf_card, hsum_e, ?_⟩
  rw [hsum_e2, hsum_e]
  zify at hb₀_eq ⊢
  linear_combination (b₀ : ℤ) * hb₀_eq

end PlanarArcLineCounts

end PaperLib.Projectivization

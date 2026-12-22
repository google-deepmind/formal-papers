module

public import PaperLib.Statistics.MultipleTesting.ReferenceFamily

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Subadditive Interpolation, Coherent Envelopes, and Closed Testing

Deterministic and frequentist theory of false-discovery confidence envelopes in multiple
hypothesis testing on a finite hypothesis index type `ι` (`[Fintype ι] [DecidableEq ι]`):

1. **Goeman–Hemerik–Solari subadditive interpolation operator and coherence**:
   `Statistics.ghsOp` maps `V : Finset ι → ℕ` to `S ↦ min_{U : Finset ι} (V U + V (S \ U))`, and
   `Statistics.IsCoherentEnvelope V` asserts `ghsOp V = V`. Under `V ∅ = 0`, we prove the
   three-way Goeman–Hemerik–Solari `List.TFAE` equivalence between coherence, disjoint
   monotonicity and subadditivity, and full monotonicity and subadditivity, together with
   coherence of `jerBound` and `dbnrBound` and sharpness witnesses for `V ∅ = 0` and
   non-idempotence of `ghsOp`.
2. **Iterated subadditive stabilization (Xu–Solari–Goeman)**:
   `Statistics.xsgOp V` iterates `ghsOp` by `∑ S, V S` steps, stabilizing under `V ∅ = 0` to the
   greatest coherent minorant of `V`, agreeing with every fixed iterate, and preserving
   simultaneous `1 - α` confidence-envelope coverage (`IsConfidenceEnvelope.ghsOp`,
   `IsConfidenceEnvelope.xsgOp`).
3. **Closed testing envelopes and simultaneous coverage**:
   `Statistics.supersetFinset`, `Statistics.IsLocalTestFamily`, `Statistics.closedTestingBound`,
   and `Statistics.IsClosedTestingEnvelope` formalize the Marcus–Peritz–Gabriel and
   Goeman–Solari closed testing envelope `S ↦ max_{A ⊆ S} { #A | min_{U ⊇ A} φ U = 0 }`, its
   coherence, attainment, representation equivalences, simultaneous `1 - α` coverage
   (`Statistics.closedTestingBound_coverage`, `Statistics.isConfidenceEnvelope_closedTestingBound`),
   and nontrivial witnesses (including a coherent cardinality-bounded envelope on `Fin 3`
   admitting no closed testing representation).

## Main declarations

- `Statistics.ghsOp`, `Statistics.ghsOp_def`, `Statistics.ghsOp_le_add`,
  `Statistics.exists_eq_ghsOp`, `Statistics.ghsOp_eq_inf'_powerset_of_monotone`,
  `Statistics.ghsOp_le_self_of_apply_empty_eq_zero`,
  `Statistics.ghsOp_empty_of_apply_empty_eq_zero`, `Statistics.ghsOp_mono`,
  `Statistics.ghsOp_le_card_of_le_card`, `Statistics.IsCoherentEnvelope`,
  `Statistics.isCoherentEnvelope_def`, `Statistics.isCoherentEnvelope_iff`,
  `Statistics.IsCoherentEnvelope.ghsOp_eq`, `Statistics.isCoherentEnvelope_tfae`,
  `Statistics.isCoherentEnvelope_iff_disjoint_le_and_union_le`,
  `Statistics.isCoherentEnvelope_iff_monotone_and_subadditive`,
  `Statistics.isCoherentEnvelope_jerBound`, `Statistics.isCoherentEnvelope_dbnrBound`,
  `Statistics.isCoherentEnvelope_falseDiscoveries`,
  `Statistics.exists_monotone_subadditive_not_isCoherentEnvelope`,
  `Statistics.exists_isCoherentEnvelope_not_monotone`, `Statistics.exists_ghsOp_not_idempotent`.
- `Statistics.xsgOp`, `Statistics.xsgOp_def`, `Statistics.iterate_ghsOp_apply_empty`,
  `Statistics.iterate_ghsOp_antitone`, `Statistics.isCoherentEnvelope_xsgOp`,
  `Statistics.iterate_ghsOp_eq_xsgOp_of_ge`, `Statistics.iterate_ghsOp_eq_xsgOp_of_fixed`,
  `Statistics.xsgOp_le_self`, `Statistics.xsgOp_le_ghsOp`,
  `Statistics.le_xsgOp_of_isCoherentEnvelope`, `Statistics.xsgOp_mono`, `Statistics.xsgOp_idem`,
  `Statistics.IsConfidenceEnvelope.ghsOp`, `Statistics.IsConfidenceEnvelope.xsgOp`.
- `Statistics.supersetFinset`, `Statistics.mem_supersetFinset_iff`,
  `Statistics.self_mem_supersetFinset`, `Statistics.supersetFinset_nonempty`,
  `Statistics.IsLocalTestFamily`, `Statistics.isLocalTestFamily_iff`,
  `Statistics.isLocalTestFamily_iff_eq_zero_or_one`, `Statistics.closedTestingBound`,
  `Statistics.closedTestingBound_def`, `Statistics.inf'_supersetFinset_eq_zero_iff`,
  `Statistics.IsLocalTestFamily.inf'_supersetFinset_eq_one_iff`,
  `Statistics.closedTestingBound_eq_sup_exists_superset`, `Statistics.closedTestingBound_empty`,
  `Statistics.closedTestingBound_le_card`, `Statistics.closedTestingBound_mono`,
  `Statistics.closedTestingBound_union_le`, `Statistics.isCoherentEnvelope_closedTestingBound`,
  `Statistics.exists_subset_eq_closedTestingBound_of_exists_eq_zero`,
  `Statistics.IsClosedTestingEnvelope`, `Statistics.isClosedTestingEnvelope_iff`,
  `Statistics.isClosedTestingEnvelope_iff_exists`,
  `Statistics.isClosedTestingEnvelope_iff_exists_normalized`,
  `Statistics.IsClosedTestingEnvelope.isCoherentEnvelope`,
  `Statistics.IsClosedTestingEnvelope.le_card`, `Statistics.closedTestingBound_coverage`,
  `Statistics.isConfidenceEnvelope_closedTestingBound`,
  `Statistics.exists_isCoherentEnvelope_le_card_not_isClosedTestingEnvelope`.

## References

* Romain Périer, Gilles Blanchard, Guillermo Durand, *On strongly coherent confidence envelopes
  for the false discoveries*, arXiv:2610.22601 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Goeman–Hemerik–Solari subadditive interpolation operator and coherence -/

section GhsOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Goeman–Hemerik–Solari subadditive interpolation operator mapping a set function
`V : Finset ι → ℕ` to `S ↦ min_{U : Finset ι} (V U + V (S \ U))`. -/
@[expose]
def ghsOp (V : Finset ι → ℕ) (S : Finset ι) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun U : Finset ι ↦ V U + V (S \ U)

theorem ghsOp_def (V : Finset ι → ℕ) (S : Finset ι) :
    ghsOp V S = Finset.univ.inf' Finset.univ_nonempty fun U : Finset ι ↦ V U + V (S \ U) :=
  rfl

/-- Every splitting `U` yields an upper bound `ghsOp V S ≤ V U + V (S \ U)`. -/
theorem ghsOp_le_add (V : Finset ι → ℕ) (S U : Finset ι) :
    ghsOp V S ≤ V U + V (S \ U) :=
  Finset.inf'_le (fun U : Finset ι ↦ V U + V (S \ U)) (Finset.mem_univ U)

theorem le_ghsOp_iff {V : Finset ι → ℕ} {S : Finset ι} {n : ℕ} :
    n ≤ ghsOp V S ↔ ∀ U : Finset ι, n ≤ V U + V (S \ U) := by
  simp [ghsOp, Finset.le_inf'_iff]

/-- The minimum defining `ghsOp V S` is attained at some subset `U : Finset ι`. -/
theorem exists_eq_ghsOp (V : Finset ι → ℕ) (S : Finset ι) :
    ∃ U : Finset ι, V U + V (S \ U) = ghsOp V S := by
  obtain ⟨U, -, hU⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun U : Finset ι ↦ V U + V (S \ U)
  exact ⟨U, hU.symm⟩

/-- For a monotone set function `V`, the minimum in `ghsOp V S` may be restricted to subsets
`U ∈ S.powerset`. -/
theorem ghsOp_eq_inf'_powerset_of_monotone {V : Finset ι → ℕ} (hV : Monotone V) (S : Finset ι) :
    ghsOp V S = S.powerset.inf' S.powerset_nonempty fun U ↦ V U + V (S \ U) := by
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun U _ ↦ ghsOp_le_add V S U)
    (le_ghsOp_iff.mpr fun U ↦ ?_)
  have hle :
      (S.powerset.inf' S.powerset_nonempty fun W ↦ V W + V (S \ W)) ≤
        V (S ∩ U) + V (S \ (S ∩ U)) :=
    Finset.inf'_le (fun W ↦ V W + V (S \ W)) (Finset.mem_powerset.mpr Finset.inter_subset_left)
  have hsdiff : S \ (S ∩ U) = S \ U := by ext x; simp
  rw [hsdiff] at hle
  exact hle.trans (add_le_add (hV Finset.inter_subset_right) le_rfl)

/-- Under `V ∅ = 0`, the Goeman–Hemerik–Solari operator never increases `V`. -/
theorem ghsOp_le_self_of_apply_empty_eq_zero {V : Finset ι → ℕ} (h0 : V ∅ = 0) (S : Finset ι) :
    ghsOp V S ≤ V S := by
  simpa [h0] using ghsOp_le_add V S S

/-- Under `V ∅ = 0`, `ghsOp V` also vanishes at `∅`. -/
theorem ghsOp_empty_of_apply_empty_eq_zero {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    ghsOp V ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((ghsOp_le_self_of_apply_empty_eq_zero h0 ∅).trans_eq h0)

/-- The Goeman–Hemerik–Solari operator `ghsOp` is monotone in the pointwise order on set
functions. -/
theorem ghsOp_mono : Monotone (ghsOp : (Finset ι → ℕ) → (Finset ι → ℕ)) :=
  fun V₁ _ hle S ↦ le_ghsOp_iff.mpr fun U ↦
    (ghsOp_le_add V₁ S U).trans (add_le_add (hle U) (hle (S \ U)))

/-- If `V` is bounded above by cardinality, then so is `ghsOp V`. -/
theorem ghsOp_le_card_of_le_card {V : Finset ι → ℕ} (hcard : ∀ S : Finset ι, V S ≤ #S)
    (S : Finset ι) : ghsOp V S ≤ #S :=
  (ghsOp_le_self_of_apply_empty_eq_zero (Nat.eq_zero_of_le_zero (by simpa using hcard ∅)) S).trans
    (hcard S)

/-- A set function `V : Finset ι → ℕ` is a coherent envelope (in the sense of Goeman, Hemerik,
and Solari) if it is a fixed point of `ghsOp`. -/
@[expose]
def IsCoherentEnvelope (V : Finset ι → ℕ) : Prop :=
  ghsOp V = V

theorem isCoherentEnvelope_def (V : Finset ι → ℕ) :
    IsCoherentEnvelope V ↔ ghsOp V = V :=
  Iff.rfl

theorem isCoherentEnvelope_iff (V : Finset ι → ℕ) :
    IsCoherentEnvelope V ↔ ∀ S : Finset ι, ghsOp V S = V S :=
  funext_iff

/-- A coherent envelope is fixed by `ghsOp`. -/
theorem IsCoherentEnvelope.ghsOp_eq {V : Finset ι → ℕ} (hV : IsCoherentEnvelope V) :
    ghsOp V = V :=
  hV

theorem IsCoherentEnvelope.ghsOp_apply {V : Finset ι → ℕ} (hV : IsCoherentEnvelope V)
    (S : Finset ι) : ghsOp V S = V S :=
  congrFun hV S

/-- Goeman–Hemerik–Solari coherence characterization: under the normalization `V ∅ = 0`, coherence
is equivalent to disjoint monotonicity and subadditivity, and also to full monotonicity and
subadditivity. -/
theorem isCoherentEnvelope_tfae {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    List.TFAE
      [ IsCoherentEnvelope V,
        ∀ S₁ S₂ : Finset ι, Disjoint S₁ S₂ → V S₁ ≤ V (S₁ ∪ S₂) ∧ V (S₁ ∪ S₂) ≤ V S₁ + V S₂,
        Monotone V ∧ ∀ S₁ S₂ : Finset ι, V (S₁ ∪ S₂) ≤ V S₁ + V S₂ ] := by
  tfae_have 1 → 3 := by
    intro hV
    have hmono : Monotone V := by
      intro S₁ S₂ hsub
      have h := ghsOp_le_add V S₁ S₂
      rw [hV.ghsOp_apply S₁, Finset.sdiff_eq_empty_iff_subset.mpr hsub, h0, add_zero] at h
      exact h
    refine ⟨hmono, fun S₁ S₂ ↦ ?_⟩
    have h := ghsOp_le_add V (S₁ ∪ S₂) S₁
    rw [hV.ghsOp_apply (S₁ ∪ S₂)] at h
    have hsdiff : (S₁ ∪ S₂) \ S₁ ⊆ S₂ := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hmem, hnot⟩
      exact (Finset.mem_union.mp hmem).resolve_left hnot
    exact h.trans (add_le_add le_rfl (hmono hsdiff))
  tfae_have 3 → 2 := fun ⟨hmono, hsub⟩ S₁ S₂ _ ↦ ⟨hmono Finset.subset_union_left, hsub S₁ S₂⟩
  tfae_have 2 → 1 := by
    intro hdisj
    have hmono : Monotone V := by
      intro A B hAB
      have h := (hdisj A (B \ A) Finset.disjoint_sdiff).1
      rwa [Finset.union_sdiff_of_subset hAB] at h
    rw [isCoherentEnvelope_iff]
    intro S
    apply le_antisymm (ghsOp_le_self_of_apply_empty_eq_zero h0 S)
    rw [le_ghsOp_iff]
    intro U
    have hunion : (S ∩ U) ∪ (S \ U) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hS ↦
        if hU : x ∈ U then Or.inl ⟨hS, hU⟩ else Or.inr ⟨hS, hU⟩⟩
    have hdisjSU : Disjoint (S ∩ U) (S \ U) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have h := (hdisj (S ∩ U) (S \ U) hdisjSU).2
    rw [hunion] at h
    exact h.trans (add_le_add (hmono Finset.inter_subset_right) le_rfl)
  tfae_finish

/-- Under `V ∅ = 0`, `V` is coherent if and only if `V S₁ ≤ V (S₁ ∪ S₂) ≤ V S₁ + V S₂` holds for
all disjoint `S₁, S₂`. -/
theorem isCoherentEnvelope_iff_disjoint_le_and_union_le {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    IsCoherentEnvelope V ↔
      ∀ S₁ S₂ : Finset ι, Disjoint S₁ S₂ → V S₁ ≤ V (S₁ ∪ S₂) ∧ V (S₁ ∪ S₂) ≤ V S₁ + V S₂ :=
  (isCoherentEnvelope_tfae h0).out 1 2

/-- Under `V ∅ = 0`, `V` is coherent if and only if it is monotone and subadditive. -/
theorem isCoherentEnvelope_iff_monotone_and_subadditive {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    IsCoherentEnvelope V ↔ Monotone V ∧ ∀ S₁ S₂ : Finset ι, V (S₁ ∪ S₂) ≤ V S₁ + V S₂ :=
  (isCoherentEnvelope_tfae h0).out 1 3

/-- A coherent envelope vanishing at `∅` is monotone. -/
theorem IsCoherentEnvelope.monotone {V : Finset ι → ℕ} (hV : IsCoherentEnvelope V) (h0 : V ∅ = 0) :
    Monotone V :=
  ((isCoherentEnvelope_iff_monotone_and_subadditive h0).mp hV).1

/-- A coherent envelope vanishing at `∅` is subadditive on unions. -/
theorem IsCoherentEnvelope.union_le {V : Finset ι → ℕ} (hV : IsCoherentEnvelope V) (h0 : V ∅ = 0)
    (S₁ S₂ : Finset ι) : V (S₁ ∪ S₂) ≤ V S₁ + V S₂ :=
  ((isCoherentEnvelope_iff_monotone_and_subadditive h0).mp hV).2 S₁ S₂

/-- The identically zero set function is coherent. -/
theorem isCoherentEnvelope_zero : IsCoherentEnvelope (0 : Finset ι → ℕ) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive rfl).mpr
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- The cardinality function `S ↦ #S` is a coherent envelope. -/
theorem isCoherentEnvelope_card : IsCoherentEnvelope (fun S : Finset ι ↦ #S) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive Finset.card_empty).mpr
    ⟨fun _ _ h ↦ Finset.card_le_card h, fun S₁ S₂ ↦ Finset.card_union_le S₁ S₂⟩

/-- Every `jerBound` envelope associated with a finite reference family `(R, ζ)` is coherent. -/
theorem isCoherentEnvelope_jerBound {κ : Type*} [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) : IsCoherentEnvelope (jerBound R ζ) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive (jerBound_empty R ζ)).mpr
    ⟨fun _ _ h ↦ jerBound_mono R ζ h, jerBound_union_le R ζ⟩

/-- Every `dbnrBound` envelope associated with a finite reference family `(R, ζ)` is coherent. -/
theorem isCoherentEnvelope_dbnrBound {κ : Type*} [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) : IsCoherentEnvelope (dbnrBound R ζ) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive (dbnrBound_empty R ζ)).mpr
    ⟨fun _ _ h ↦ dbnrBound_mono R ζ h, dbnrBound_union_le R ζ⟩

/-- The true false-discovery count `falseDiscoveries H μ` is a coherent set function. -/
theorem isCoherentEnvelope_falseDiscoveries {𝒳 : Type*} [MeasurableSpace 𝒳]
    (H : ι → Set (MeasureTheory.Measure 𝒳)) (μ : MeasureTheory.Measure 𝒳) :
    IsCoherentEnvelope (falseDiscoveries H μ) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive (falseDiscoveries_empty H μ)).mpr
    ⟨fun _ _ h ↦ falseDiscoveries_mono H μ h, fun S₁ S₂ ↦ by
      rw [falseDiscoveries_def, falseDiscoveries_def, falseDiscoveries_def,
        Finset.union_inter_distrib_right]
      exact Finset.card_union_le _ _⟩

end GhsOp

/-! ### Sharpness of `V ∅ = 0` and non-idempotence of `ghsOp` -/

section GhsCounterexamples

/-- Hypothesis sharpness for `isCoherentEnvelope_iff_monotone_and_subadditive`: the constant
function `1` on `Finset (Fin 2)` is monotone and subadditive (and satisfies the disjoint bounds),
yet fails to be coherent because `V ∅ = 1 ≠ 0`. -/
theorem exists_monotone_subadditive_not_isCoherentEnvelope :
    ∃ V : Finset (Fin 2) → ℕ,
      (∀ S₁ S₂ : Finset (Fin 2),
        Disjoint S₁ S₂ → V S₁ ≤ V (S₁ ∪ S₂) ∧ V (S₁ ∪ S₂) ≤ V S₁ + V S₂) ∧
      Monotone V ∧ (∀ S₁ S₂ : Finset (Fin 2), V (S₁ ∪ S₂) ≤ V S₁ + V S₂) ∧
      ¬ IsCoherentEnvelope V := by
  refine ⟨fun _ ↦ 1, fun _ _ _ ↦ ⟨le_rfl, Nat.le_add_right 1 1⟩, fun _ _ _ ↦ le_rfl,
    fun _ _ ↦ Nat.le_add_right 1 1, ?_⟩
  intro hcoh
  have hge : 2 ≤ ghsOp (fun _ : Finset (Fin 2) ↦ 1) ∅ := le_ghsOp_iff.mpr fun _ ↦ le_rfl
  have heq := hcoh.ghsOp_apply ∅
  omega

/-- Reverse hypothesis sharpness for `isCoherentEnvelope_iff_monotone_and_subadditive`: on
`Finset (Fin 2)`, the indicator of `∅` is fixed by `ghsOp`, yet has `V ∅ ≠ 0` and is not
monotone. -/
theorem exists_isCoherentEnvelope_not_monotone :
    ∃ V : Finset (Fin 2) → ℕ, IsCoherentEnvelope V ∧ V ∅ ≠ 0 ∧ ¬ Monotone V := by
  let V : Finset (Fin 2) → ℕ := fun S ↦ if S = ∅ then 1 else 0
  have huniv : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  refine ⟨V, (isCoherentEnvelope_iff V).mpr fun S ↦ ?_, by simp [V], fun hmono ↦ ?_⟩
  · by_cases hS : S = ∅
    · subst hS
      exact le_antisymm (by simpa [V, huniv] using ghsOp_le_add V ∅ Finset.univ)
        (le_ghsOp_iff.mpr fun U ↦ by simp [V])
    · rw [show V S = 0 by simp [V, hS]]
      apply Nat.eq_zero_of_le_zero
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hS
      by_cases hcard : #S = 1
      · obtain ⟨b, hb⟩ : ∃ b : Fin 2, b ≠ a := exists_ne a
        have hne2 : S \ {b} ≠ ∅ :=
          Finset.ne_empty_iff_nonempty.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, by simp [hb.symm]⟩⟩
        simpa [V, (Finset.singleton_nonempty b).ne_empty, hne2] using ghsOp_le_add V S {b}
      · have hne2 : S \ {a} ≠ ∅ := fun hemp ↦ by
          have hle1 : #S ≤ 1 :=
            (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans_eq
              (Finset.card_singleton a)
          have hpos : 0 < #S := Finset.card_pos.mpr ⟨a, ha⟩
          omega
        simpa [V, (Finset.singleton_nonempty a).ne_empty, hne2] using ghsOp_le_add V S {a}
  · have hle := hmono (Finset.empty_subset (Finset.univ : Finset (Fin 2)))
    simp [V, huniv] at hle

/-- The operator `ghsOp` is not idempotent, even among cardinality-bounded set functions on
`Finset (Fin 3)` vanishing at `∅`. -/
theorem exists_ghsOp_not_idempotent :
    ∃ V : Finset (Fin 3) → ℕ,
      (∀ S : Finset (Fin 3), V S ≤ #S) ∧ ghsOp (ghsOp V) ≠ ghsOp V := by
  let V : Finset (Fin 3) → ℕ := fun S ↦ if #S ≤ 1 then 0 else #S
  refine ⟨V, fun S ↦ by simp only [V]; split_ifs <;> omega, fun heq ↦ ?_⟩
  have h0 : ghsOp V {0} = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [V] using ghsOp_le_add V {0} {0})
  have h12 : ghsOp V {1, 2} = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := ghsOp_le_add V {1, 2} {1}
    have hsdiff : ({1, 2} : Finset (Fin 3)) \ {1} = {2} := by ext x; fin_cases x <;> simp
    rw [hsdiff] at h
    simpa [V] using h
  have huniv_ge : 2 ≤ ghsOp V Finset.univ := le_ghsOp_iff.mpr fun U ↦ by
    have hsum : #U + #(Finset.univ \ U) = 3 := by
      simpa [add_comm] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simp only [V]; split_ifs <;> omega
  have htwice : ghsOp (ghsOp V) Finset.univ = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := ghsOp_le_add (ghsOp V) (Finset.univ : Finset (Fin 3)) {0}
    have hsdiff : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by ext x; fin_cases x <;> simp
    rwa [hsdiff, h0, h12] at h
  have hfun := congrFun heq Finset.univ
  omega

end GhsCounterexamples

/-! ### Iterated subadditive stabilization (Xu–Solari–Goeman) -/

section XsgOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iterated Goeman–Hemerik–Solari stabilization `xsgOp V := ghsOp^[∑ S, V S] V`, which reaches
the greatest coherent minorant of `V` whenever `V ∅ = 0`. -/
@[expose]
def xsgOp (V : Finset ι → ℕ) : Finset ι → ℕ :=
  (ghsOp^[∑ S : Finset ι, V S]) V

theorem xsgOp_def (V : Finset ι → ℕ) :
    xsgOp V = (ghsOp^[∑ S : Finset ι, V S]) V :=
  rfl

/-- Every iterate of `ghsOp` preserves the boundary condition `V ∅ = 0`. -/
theorem iterate_ghsOp_apply_empty {V : Finset ι → ℕ} (h0 : V ∅ = 0) (r : ℕ) :
    (ghsOp^[r]) V ∅ = 0 := by
  induction r with
  | zero => exact h0
  | succ r ih => rw [Function.iterate_succ_apply']; exact ghsOp_empty_of_apply_empty_eq_zero ih

/-- One-step pointwise descent of `ghsOp` iterates under `V ∅ = 0`. -/
theorem iterate_ghsOp_succ_le {V : Finset ι → ℕ} (h0 : V ∅ = 0) (r : ℕ) :
    (ghsOp^[r + 1]) V ≤ (ghsOp^[r]) V := fun S ↦ by
  rw [Function.iterate_succ_apply']
  exact ghsOp_le_self_of_apply_empty_eq_zero (iterate_ghsOp_apply_empty h0 r) S

/-- Under `V ∅ = 0`, the iterates `r ↦ ghsOp^[r] V` form an antitone sequence. -/
theorem iterate_ghsOp_antitone {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    Antitone (fun r : ℕ ↦ (ghsOp^[r]) V) :=
  antitone_nat_of_succ_le (iterate_ghsOp_succ_le h0)

private lemma iterate_ghsOp_eq_of_fixed_le {V : Finset ι → ℕ} {r m : ℕ}
    (hfix : (ghsOp^[r + 1]) V = (ghsOp^[r]) V) (hrm : r ≤ m) :
    (ghsOp^[m]) V = (ghsOp^[r]) V := by
  have hfp : Function.IsFixedPt ghsOp ((ghsOp^[r]) V) := by
    rwa [Function.IsFixedPt, ← Function.iterate_succ_apply' ghsOp r V]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrm
  rw [add_comm, Function.iterate_add_apply]
  exact hfp.iterate k

/-- Xu–Solari–Goeman stabilization: under `V ∅ = 0`, `xsgOp V` is a coherent envelope. -/
theorem isCoherentEnvelope_xsgOp {V : Finset ι → ℕ} (h0 : V ∅ = 0) :
    IsCoherentEnvelope (xsgOp V) := by
  let s : ℕ → ℕ := fun r ↦ ∑ S : Finset ι, (ghsOp^[r]) V S
  have hstep : ∀ k : ℕ,
      (∃ r < k, (ghsOp^[r + 1]) V = (ghsOp^[r]) V) ∨ s k + k ≤ s 0 := fun k ↦ by
    induction k with
    | zero => exact Or.inr le_rfl
    | succ k ih =>
      rcases ih with ⟨r, hr, hfix⟩ | hle
      · exact Or.inl ⟨r, Nat.lt_succ_of_lt hr, hfix⟩
      · by_cases hfix : (ghsOp^[k + 1]) V = (ghsOp^[k]) V
        · exact Or.inl ⟨k, Nat.lt_succ_self k, hfix⟩
        · right
          have hpt := iterate_ghsOp_succ_le h0 k
          have hex : ∃ S ∈ (Finset.univ : Finset (Finset ι)),
              (ghsOp^[k + 1]) V S < (ghsOp^[k]) V S := by
            by_contra hno; push Not at hno
            exact hfix (funext fun S ↦ le_antisymm (hpt S) (hno S (Finset.mem_univ S)))
          have hlt : s (k + 1) < s k := Finset.sum_lt_sum (fun S _ ↦ hpt S) hex
          omega
  rcases hstep (s 0) with ⟨r, hr, hfix⟩ | hzero
  · have heq : xsgOp V = (ghsOp^[r]) V := iterate_ghsOp_eq_of_fixed_le hfix (le_of_lt hr)
    rwa [isCoherentEnvelope_def, heq, ← Function.iterate_succ_apply' ghsOp r V]
  · have hs0 : s (s 0) = 0 := by omega
    rw [show xsgOp V = 0 from funext fun S ↦ (Finset.sum_eq_zero_iff.mp hs0) S (Finset.mem_univ S)]
    exact isCoherentEnvelope_zero

/-- Any iterate at or past `∑ S, V S` equals `xsgOp V`. -/
theorem iterate_ghsOp_eq_xsgOp_of_ge {V : Finset ι → ℕ} (h0 : V ∅ = 0) {r : ℕ}
    (hr : ∑ S : Finset ι, V S ≤ r) : (ghsOp^[r]) V = xsgOp V :=
  let ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  hk ▸ add_comm (∑ S : Finset ι, V S) k ▸ Function.iterate_add_apply ghsOp k _ V ▸
    Function.IsFixedPt.iterate (isCoherentEnvelope_xsgOp h0) k

/-- Any fixed iterate of `ghsOp` (i.e. `(ghsOp^[r + 1]) V = (ghsOp^[r]) V`) equals `xsgOp V`. -/
theorem iterate_ghsOp_eq_xsgOp_of_fixed {V : Finset ι → ℕ} (h0 : V ∅ = 0) {r : ℕ}
    (hfix : (ghsOp^[r + 1]) V = (ghsOp^[r]) V) : (ghsOp^[r]) V = xsgOp V :=
  (iterate_ghsOp_eq_of_fixed_le hfix (le_max_left r (∑ S : Finset ι, V S))).symm.trans
    (iterate_ghsOp_eq_xsgOp_of_ge h0 (le_max_right r _))

/-- Under `V ∅ = 0`, `xsgOp V` vanishes at `∅`. -/
theorem xsgOp_apply_empty {V : Finset ι → ℕ} (h0 : V ∅ = 0) : xsgOp V ∅ = 0 :=
  iterate_ghsOp_apply_empty h0 (∑ S : Finset ι, V S)

/-- Under `V ∅ = 0`, `xsgOp V` is pointwise bounded above by `V`. -/
theorem xsgOp_le_self {V : Finset ι → ℕ} (h0 : V ∅ = 0) : xsgOp V ≤ V :=
  iterate_ghsOp_antitone h0 (Nat.zero_le _)

/-- Under `V ∅ = 0`, `xsgOp V` is pointwise bounded above by `ghsOp V`. -/
theorem xsgOp_le_ghsOp {V : Finset ι → ℕ} (h0 : V ∅ = 0) : xsgOp V ≤ ghsOp V :=
  (isCoherentEnvelope_xsgOp h0).ghsOp_eq ▸ ghsOp_mono (xsgOp_le_self h0)

/-- Every coherent minorant `W ≤ V` remains below every iterate `(ghsOp^[r]) V`. -/
theorem le_iterate_ghsOp_of_isCoherentEnvelope {W V : Finset ι → ℕ}
    (hW : IsCoherentEnvelope W) (hle : W ≤ V) (r : ℕ) : W ≤ (ghsOp^[r]) V := by
  induction r with
  | zero => exact hle
  | succ r ih => rw [Function.iterate_succ_apply']; exact hW.ghsOp_eq ▸ ghsOp_mono ih

/-- Universal property of `xsgOp`: `xsgOp V` dominates every coherent minorant `W ≤ V`. -/
theorem le_xsgOp_of_isCoherentEnvelope {W V : Finset ι → ℕ}
    (hW : IsCoherentEnvelope W) (hle : W ≤ V) : W ≤ xsgOp V :=
  le_iterate_ghsOp_of_isCoherentEnvelope hW hle (∑ S : Finset ι, V S)

/-- Monotonicity of `xsgOp` when the smaller set function vanishes at `∅`. -/
theorem xsgOp_mono {V₁ V₂ : Finset ι → ℕ} (h₁ : V₁ ∅ = 0) (hle : V₁ ≤ V₂) :
    xsgOp V₁ ≤ xsgOp V₂ :=
  le_xsgOp_of_isCoherentEnvelope (isCoherentEnvelope_xsgOp h₁) ((xsgOp_le_self h₁).trans hle)

/-- Every coherent envelope is fixed by `xsgOp`. -/
theorem xsgOp_eq_self_of_isCoherentEnvelope {V : Finset ι → ℕ} (hV : IsCoherentEnvelope V) :
    xsgOp V = V :=
  Function.IsFixedPt.iterate hV (∑ S : Finset ι, V S)

/-- Under `V ∅ = 0`, `xsgOp` is idempotent. -/
theorem xsgOp_idem {V : Finset ι → ℕ} (h0 : V ∅ = 0) : xsgOp (xsgOp V) = xsgOp V :=
  xsgOp_eq_self_of_isCoherentEnvelope (isCoherentEnvelope_xsgOp h0)

/-- If `V` is bounded above by cardinality, then so is `xsgOp V`. -/
theorem xsgOp_le_card_of_le_card {V : Finset ι → ℕ} (hcard : ∀ S : Finset ι, V S ≤ #S)
    (S : Finset ι) : xsgOp V S ≤ #S :=
  (xsgOp_le_self (Nat.eq_zero_of_le_zero (by simpa using hcard ∅)) S).trans (hcard S)

/-- Subadditive interpolation `ghsOp` preserves simultaneous `1 - α` confidence-envelope validity
over any family of finite measures when the interpolated coverage events are measurable. -/
theorem IsConfidenceEnvelope.ghsOp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {H : ι → Set (MeasureTheory.Measure 𝒳)} {ℱ : Set (MeasureTheory.Measure 𝒳)} {α : ℝ}
    {Vhat : 𝒳 → Finset ι → ℕ} (hV : IsConfidenceEnvelope H ℱ α Vhat)
    (hfin : ∀ μ ∈ ℱ, MeasureTheory.IsFiniteMeasure μ)
    (hm : ∀ μ ∈ ℱ, MeasurableSet
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Statistics.ghsOp (Vhat x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ Statistics.ghsOp (Vhat x)) := by
  intro μ hμ
  have : MeasureTheory.IsFiniteMeasure μ := hfin μ hμ
  refine ⟨hm μ hμ, (hV μ hμ).2.trans (MeasureTheory.measureReal_mono ?_)⟩
  intro x hx S
  calc
    falseDiscoveries H μ S = Statistics.ghsOp (falseDiscoveries H μ) S :=
      (congrFun (isCoherentEnvelope_falseDiscoveries H μ).ghsOp_eq S).symm
    _ ≤ Statistics.ghsOp (Vhat x) S := ghsOp_mono hx S

/-- Iterated Xu–Solari–Goeman stabilization `xsgOp` preserves simultaneous `1 - α`
confidence-envelope validity over any family of finite measures when the stabilized coverage events
are measurable. -/
theorem IsConfidenceEnvelope.xsgOp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {H : ι → Set (MeasureTheory.Measure 𝒳)} {ℱ : Set (MeasureTheory.Measure 𝒳)} {α : ℝ}
    {Vhat : 𝒳 → Finset ι → ℕ} (hV : IsConfidenceEnvelope H ℱ α Vhat)
    (hfin : ∀ μ ∈ ℱ, MeasureTheory.IsFiniteMeasure μ)
    (hm : ∀ μ ∈ ℱ, MeasurableSet
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Statistics.xsgOp (Vhat x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ Statistics.xsgOp (Vhat x)) := by
  intro μ hμ
  have : MeasureTheory.IsFiniteMeasure μ := hfin μ hμ
  refine ⟨hm μ hμ, (hV μ hμ).2.trans (MeasureTheory.measureReal_mono ?_)⟩
  intro x hx S
  exact le_xsgOp_of_isCoherentEnvelope (isCoherentEnvelope_falseDiscoveries H μ) hx S

end XsgOp

/-! ### Closed testing envelopes and simultaneous coverage -/

section LocalTestFamily

variable {ι : Type*}

/-- A family of binary local intersection tests `φ : Finset ι → ℕ`, taking values in `{0, 1}`
(where `1` denotes rejection and `0` denotes non-rejection). -/
@[expose]
def IsLocalTestFamily (φ : Finset ι → ℕ) : Prop :=
  ∀ U : Finset ι, φ U ≤ 1

theorem isLocalTestFamily_def (φ : Finset ι → ℕ) :
    IsLocalTestFamily φ ↔ ∀ U : Finset ι, φ U ≤ 1 :=
  Iff.rfl

theorem isLocalTestFamily_iff (φ : Finset ι → ℕ) :
    IsLocalTestFamily φ ↔ ∀ U : Finset ι, φ U ≤ 1 :=
  Iff.rfl

/-- Binary characterization of `IsLocalTestFamily`. -/
theorem isLocalTestFamily_iff_eq_zero_or_one (φ : Finset ι → ℕ) :
    IsLocalTestFamily φ ↔ ∀ U : Finset ι, φ U = 0 ∨ φ U = 1 :=
  forall_congr' fun _ ↦ by omega

/-- The identically zero test family is a binary local test family. -/
theorem isLocalTestFamily_zero : IsLocalTestFamily (0 : Finset ι → ℕ) :=
  fun _ ↦ Nat.zero_le 1

end LocalTestFamily

section ClosedTesting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of all supersets `U ⊇ A` in `Finset ι`. -/
@[expose]
def supersetFinset (A : Finset ι) : Finset (Finset ι) :=
  Finset.univ.filter fun U : Finset ι ↦ A ⊆ U

theorem supersetFinset_def (A : Finset ι) :
    supersetFinset A = Finset.univ.filter fun U : Finset ι ↦ A ⊆ U :=
  rfl

@[simp, grind =]
theorem mem_supersetFinset_iff {A U : Finset ι} :
    U ∈ supersetFinset A ↔ A ⊆ U := by
  simp [supersetFinset]

theorem self_mem_supersetFinset (A : Finset ι) : A ∈ supersetFinset A :=
  mem_supersetFinset_iff.mpr Finset.Subset.rfl

/-- Every `supersetFinset A` is nonempty, since `A ∈ supersetFinset A`. -/
theorem supersetFinset_nonempty (A : Finset ι) : (supersetFinset A).Nonempty :=
  ⟨A, self_mem_supersetFinset A⟩

/-- The Marcus–Peritz–Gabriel / Goeman–Solari closed testing false-discovery envelope associated
to a family of local tests `φ : Finset ι → ℕ`:
`closedTestingBound φ S = max_{A ⊆ S} { #A | min_{U ⊇ A} φ U = 0 }`. -/
@[expose]
def closedTestingBound (φ : Finset ι → ℕ) (S : Finset ι) : ℕ :=
  (S.powerset.filter fun A ↦
    (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 0).sup Finset.card

theorem closedTestingBound_def (φ : Finset ι → ℕ) (S : Finset ι) :
    closedTestingBound φ S =
      (S.powerset.filter fun A ↦
        (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 0).sup Finset.card :=
  rfl

/-- The minimum of `φ` over all supersets of `A` equals `0` if and only if some superset `U ⊇ A`
satisfies `φ U = 0`. -/
theorem inf'_supersetFinset_eq_zero_iff {φ : Finset ι → ℕ} {A : Finset ι} :
    (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 0 ↔
      ∃ U : Finset ι, A ⊆ U ∧ φ U = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hAU, hφU⟩ ↦
    Nat.eq_zero_of_le_zero ((Finset.inf'_le φ (mem_supersetFinset_iff.mpr hAU)).trans_eq hφU)⟩
  obtain ⟨U, hU, hφU⟩ := Finset.exists_mem_eq_inf' (supersetFinset_nonempty A) φ
  exact ⟨U, mem_supersetFinset_iff.mp hU, hφU.symm.trans h⟩

/-- For a binary local test family `φ`, the minimum of `φ` over all supersets of `A` equals `1` if
and only if every superset `U ⊇ A` is rejected (`φ U = 1`). -/
theorem IsLocalTestFamily.inf'_supersetFinset_eq_one_iff {φ : Finset ι → ℕ}
    (hφ : IsLocalTestFamily φ) {A : Finset ι} :
    (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 1 ↔
      ∀ U : Finset ι, A ⊆ U → φ U = 1 :=
  ⟨fun h U hAU ↦ le_antisymm (hφ U) (h ▸ Finset.inf'_le φ (mem_supersetFinset_iff.mpr hAU)),
    fun h ↦ le_antisymm ((Finset.inf'_le φ (self_mem_supersetFinset A)).trans (hφ A))
      ((Finset.le_inf'_iff _ φ).mpr fun U hU ↦ le_of_eq (h U (mem_supersetFinset_iff.mp hU)).symm)⟩

/-- Existential-superset formula for `closedTestingBound`. -/
theorem closedTestingBound_eq_sup_exists_superset (φ : Finset ι → ℕ) (S : Finset ι) :
    closedTestingBound φ S =
      (S.powerset.filter fun A ↦ ∃ U : Finset ι, A ⊆ U ∧ φ U = 0).sup Finset.card := by
  rw [closedTestingBound]; congr 1; ext A; simp [inf'_supersetFinset_eq_zero_iff]

/-- Any subset `A ⊆ S` contained in a non-rejected hypothesis `U` (`φ U = 0`) lower-bounds
`closedTestingBound φ S` by `#A`. -/
theorem card_le_closedTestingBound_of_subset {φ : Finset ι → ℕ} {S A U : Finset ι}
    (hAS : A ⊆ S) (hAU : A ⊆ U) (hφU : φ U = 0) : #A ≤ closedTestingBound φ S := by
  rw [closedTestingBound]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset, inf'_supersetFinset_eq_zero_iff]
  exact ⟨hAS, U, hAU, hφU⟩

theorem closedTestingBound_le_iff {φ : Finset ι → ℕ} {S : Finset ι} {n : ℕ} :
    closedTestingBound φ S ≤ n ↔
      ∀ A ⊆ S, (∃ U : Finset ι, A ⊆ U ∧ φ U = 0) → #A ≤ n := by
  simp [closedTestingBound, Finset.sup_le_iff, inf'_supersetFinset_eq_zero_iff]

@[simp]
theorem closedTestingBound_empty (φ : Finset ι → ℕ) : closedTestingBound φ ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [closedTestingBound_le_iff]
  intro A hA _; rw [Finset.subset_empty.mp hA]; simp

/-- The closed testing envelope is bounded above by subset cardinality. -/
theorem closedTestingBound_le_card (φ : Finset ι → ℕ) (S : Finset ι) :
    closedTestingBound φ S ≤ #S :=
  closedTestingBound_le_iff.mpr fun _ hAS _ ↦ Finset.card_le_card hAS

/-- The closed testing envelope `closedTestingBound φ` is monotone in `S`. -/
theorem closedTestingBound_mono (φ : Finset ι → ℕ) : Monotone (closedTestingBound φ) :=
  fun _ _ hsub ↦ closedTestingBound_le_iff.mpr fun _ hA ⟨_, hAU, hφU⟩ ↦
    card_le_closedTestingBound_of_subset (hA.trans hsub) hAU hφU

/-- The closed testing envelope `closedTestingBound φ` is subadditive on unions. -/
theorem closedTestingBound_union_le (φ : Finset ι → ℕ) (S₁ S₂ : Finset ι) :
    closedTestingBound φ (S₁ ∪ S₂) ≤ closedTestingBound φ S₁ + closedTestingBound φ S₂ := by
  rw [closedTestingBound_le_iff]
  rintro A hA ⟨U, hAU, hφU⟩
  have hcov : A ⊆ (A ∩ S₁) ∪ (A ∩ S₂) := fun x hx ↦
    (Finset.mem_union.mp (hA hx)).elim
      (fun hx1 ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩))
      (fun hx2 ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩))
  have h1 := card_le_closedTestingBound_of_subset Finset.inter_subset_right
    (Finset.inter_subset_left.trans hAU) hφU (S := S₁)
  have h2 := card_le_closedTestingBound_of_subset Finset.inter_subset_right
    (Finset.inter_subset_left.trans hAU) hφU (S := S₂)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (add_le_add h1 h2))

/-- Every closed testing envelope `closedTestingBound φ` is coherent. -/
theorem isCoherentEnvelope_closedTestingBound (φ : Finset ι → ℕ) :
    IsCoherentEnvelope (closedTestingBound φ) :=
  (isCoherentEnvelope_iff_monotone_and_subadditive (closedTestingBound_empty φ)).mpr
    ⟨closedTestingBound_mono φ, closedTestingBound_union_le φ⟩

/-- Whenever at least one local test does not reject (`∃ U, φ U = 0`), the maximum defining
`closedTestingBound φ S` is attained by an explicit subset `A ⊆ S`. -/
theorem exists_subset_eq_closedTestingBound_of_exists_eq_zero {φ : Finset ι → ℕ}
    (h0 : ∃ U : Finset ι, φ U = 0) (S : Finset ι) :
    ∃ A ⊆ S, (∃ U : Finset ι, A ⊆ U ∧ φ U = 0) ∧ #A = closedTestingBound φ S := by
  let F : Finset (Finset ι) :=
    S.powerset.filter fun A ↦ (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 0
  have hFne : F.Nonempty := by
    obtain ⟨U, hφU⟩ := h0
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset, inf'_supersetFinset_eq_zero_iff]
    exact ⟨Finset.empty_subset S, U, Finset.empty_subset U, hφU⟩
  obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset, inf'_supersetFinset_eq_zero_iff] at hAF
  exact ⟨A, hAF.1, hAF.2, hAeq.symm⟩

/-- A set function `V : Finset ι → ℕ` is a closed testing envelope if it arises as
`closedTestingBound φ` for some binary local test family `φ`. -/
@[expose]
def IsClosedTestingEnvelope (V : Finset ι → ℕ) : Prop :=
  ∃ φ : Finset ι → ℕ, IsLocalTestFamily φ ∧ V = closedTestingBound φ

theorem isClosedTestingEnvelope_def (V : Finset ι → ℕ) :
    IsClosedTestingEnvelope V ↔
      ∃ φ : Finset ι → ℕ, IsLocalTestFamily φ ∧ V = closedTestingBound φ :=
  Iff.rfl

theorem isClosedTestingEnvelope_iff (V : Finset ι → ℕ) :
    IsClosedTestingEnvelope V ↔
      ∃ φ : Finset ι → ℕ, IsLocalTestFamily φ ∧ V = closedTestingBound φ :=
  Iff.rfl

/-- Restricting local test families to `{0, 1}`-valued functions does not change the class of
closed testing envelopes. -/
theorem isClosedTestingEnvelope_iff_exists (V : Finset ι → ℕ) :
    IsClosedTestingEnvelope V ↔ ∃ φ : Finset ι → ℕ, V = closedTestingBound φ := by
  refine ⟨fun h ↦ ⟨h.choose, h.choose_spec.2⟩, ?_⟩
  rintro ⟨φ, rfl⟩
  let ψ : Finset ι → ℕ := fun U ↦ if φ U = 0 then 0 else 1
  refine ⟨ψ, fun U ↦ by simp only [ψ]; split_ifs <;> omega, funext fun S ↦ ?_⟩
  apply le_antisymm <;> rw [closedTestingBound_le_iff] <;> rintro A hAS ⟨U, hAU, hU⟩
  · exact card_le_closedTestingBound_of_subset hAS hAU (by simp [ψ, hU])
  · exact card_le_closedTestingBound_of_subset hAS hAU
      (by by_contra hne; simp [ψ, hne] at hU)

/-- Every closed testing envelope admits a binary local test representation normalized by
`φ ∅ = 0`. -/
theorem isClosedTestingEnvelope_iff_exists_normalized (V : Finset ι → ℕ) :
    IsClosedTestingEnvelope V ↔
      ∃ φ : Finset ι → ℕ, IsLocalTestFamily φ ∧ φ ∅ = 0 ∧ V = closedTestingBound φ := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    let ψ : Finset ι → ℕ := fun U ↦ if U = ∅ then 0 else φ U
    have hψ : IsLocalTestFamily ψ := fun U ↦ by
      simp only [ψ]; split_ifs
      · exact Nat.zero_le 1
      · exact hφ U
    refine ⟨ψ, hψ, by simp [ψ], ?_⟩
    ext S
    apply le_antisymm <;> rw [closedTestingBound_le_iff] <;> rintro A hAS ⟨U, hAU, hU⟩
    · refine card_le_closedTestingBound_of_subset hAS hAU ?_
      simp only [ψ]; split_ifs
      · rfl
      · exact hU
    · by_cases hU0 : U = ∅
      · subst hU0; rw [Finset.subset_empty.mp hAU]; simp
      · exact card_le_closedTestingBound_of_subset hAS hAU (by simpa [ψ, hU0] using hU)
  · rintro ⟨φ, hφ, -, hV⟩; exact ⟨φ, hφ, hV⟩

/-- Every closed testing envelope is coherent. -/
theorem IsClosedTestingEnvelope.isCoherentEnvelope {V : Finset ι → ℕ}
    (hV : IsClosedTestingEnvelope V) : IsCoherentEnvelope V := by
  rcases hV with ⟨φ, -, rfl⟩; exact isCoherentEnvelope_closedTestingBound φ

/-- Every closed testing envelope is bounded above by cardinality. -/
theorem IsClosedTestingEnvelope.le_card {V : Finset ι → ℕ}
    (hV : IsClosedTestingEnvelope V) (S : Finset ι) : V S ≤ #S := by
  rcases hV with ⟨φ, -, rfl⟩; exact closedTestingBound_le_card φ S

/-- Every closed testing envelope vanishes at `∅`. -/
theorem IsClosedTestingEnvelope.apply_empty {V : Finset ι → ℕ}
    (hV : IsClosedTestingEnvelope V) : V ∅ = 0 := by
  rcases hV with ⟨φ, -, rfl⟩; exact closedTestingBound_empty φ

/-- Every closed testing envelope is monotone. -/
theorem IsClosedTestingEnvelope.monotone {V : Finset ι → ℕ}
    (hV : IsClosedTestingEnvelope V) : Monotone V := by
  rcases hV with ⟨φ, -, rfl⟩; exact closedTestingBound_mono φ

/-- Every closed testing envelope is subadditive on unions. -/
theorem IsClosedTestingEnvelope.union_le {V : Finset ι → ℕ}
    (hV : IsClosedTestingEnvelope V) (S₁ S₂ : Finset ι) : V (S₁ ∪ S₂) ≤ V S₁ + V S₂ := by
  rcases hV with ⟨φ, -, rfl⟩; exact closedTestingBound_union_le φ S₁ S₂

/-- Deterministic closed testing guarantee: whenever the local test at the true null set `H₀`
does not reject (`φ H₀ = 0`), `closedTestingBound φ S` upper-bounds `#(S ∩ H₀)` simultaneously
for all subsets `S : Finset ι`. -/
theorem card_inter_le_closedTestingBound_of_apply_eq_zero {φ : Finset ι → ℕ} {H₀ : Finset ι}
    (hφ : φ H₀ = 0) (S : Finset ι) : #(S ∩ H₀) ≤ closedTestingBound φ S :=
  card_le_closedTestingBound_of_subset Finset.inter_subset_left Finset.inter_subset_right hφ

/-- Marcus–Peritz–Gabriel / Goeman–Solari simultaneous coverage theorem: if the local test at
the true null set `H₀` has Type I error probability at most `α`, then `closedTestingBound (φ x)`
simultaneously upper-bounds `#(S ∩ H₀)` over all `S : Finset ι` with probability at least
`1 - α`. -/
theorem closedTestingBound_coverage {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : MeasureTheory.Measure 𝒳) [MeasureTheory.IsProbabilityMeasure μ]
    (H₀ : Finset ι) (α : ℝ) (φ : 𝒳 → Finset ι → ℕ)
    (hα : μ.real {x | φ x H₀ ≠ 0} ≤ α) :
    1 - α ≤ μ.real {x | ∀ S : Finset ι, #(S ∩ H₀) ≤ closedTestingBound (φ x) S} := by
  let E : Set 𝒳 := {x | ∀ S : Finset ι, #(S ∩ H₀) ≤ closedTestingBound (φ x) S}
  have hsub : Eᶜ ⊆ {x | φ x H₀ ≠ 0} := fun _ hx h0 ↦
    hx (card_inter_le_closedTestingBound_of_apply_eq_zero h0)
  have hcompl : μ.real Eᶜ ≤ α := (MeasureTheory.measureReal_mono hsub).trans hα
  have huniv : (1 : ℝ) ≤ μ.real E + μ.real Eᶜ := by
    have h1 : μ.real (Set.univ : Set 𝒳) = 1 := by simp [MeasureTheory.measureReal_def]
    rw [← h1, ← Set.union_compl_self E]
    exact MeasureTheory.measureReal_union_le E Eᶜ
  linarith

/-- Model-level simultaneous `1 - α` validity of closed testing: if for every `μ ∈ ℱ` the local
test at the true null set `trueNulls H μ` rejects with `μ`-probability at most `α` and the
closed-testing coverage events are measurable, then `fun x ↦ closedTestingBound (φ x)` is a
simultaneous `1 - α` false-discovery confidence envelope. -/
theorem isConfidenceEnvelope_closedTestingBound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {H : ι → Set (MeasureTheory.Measure 𝒳)} {ℱ : Set (MeasureTheory.Measure 𝒳)}
    (hprob : ∀ μ ∈ ℱ, MeasureTheory.IsProbabilityMeasure μ)
    {α : ℝ} (φ : 𝒳 → Finset ι → ℕ)
    (hα : ∀ μ ∈ ℱ, μ.real {x | φ x (trueNulls H μ) ≠ 0} ≤ α)
    (hm : ∀ μ ∈ ℱ, MeasurableSet
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ closedTestingBound (φ x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ closedTestingBound (φ x)) := fun μ hμ ↦ by
  have : MeasureTheory.IsProbabilityMeasure μ := hprob μ hμ
  exact ⟨hm μ hμ, by
    simpa [falseDiscoveries_def] using
      closedTestingBound_coverage μ (trueNulls H μ) α φ (hα μ hμ)⟩

end ClosedTesting

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identically zero set function is a closed testing envelope (induced by rejecting every
intersection hypothesis). -/
theorem isClosedTestingEnvelope_zero : IsClosedTestingEnvelope (0 : Finset ι → ℕ) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, funext fun S ↦ symm (Nat.eq_zero_of_le_zero ?_)⟩
  rw [closedTestingBound_le_iff]; rintro _ _ ⟨_, -, hU⟩; exact absurd hU Nat.one_ne_zero

/-- The cardinality function `S ↦ #S` is a closed testing envelope (induced by never rejecting
any intersection hypothesis). -/
theorem isClosedTestingEnvelope_card : IsClosedTestingEnvelope (fun S : Finset ι ↦ #S) :=
  ⟨0, isLocalTestFamily_zero, funext fun S ↦ le_antisymm
    (card_le_closedTestingBound_of_subset Finset.Subset.rfl Finset.Subset.rfl rfl)
    (closedTestingBound_le_card 0 S)⟩

/-- Negative witness for `IsLocalTestFamily` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isLocalTestFamily :
    ∃ φ : Finset (Fin 2) → ℕ, ¬ IsLocalTestFamily φ :=
  ⟨fun _ ↦ 2, fun h ↦ by have h0 := h ∅; simp at h0⟩

/-- Non-trivial intermediate closed testing envelope on `Fin 2`, distinct from both `0` and
cardinality. -/
theorem exists_nontrivial_isClosedTestingEnvelope :
    ∃ V : Finset (Fin 2) → ℕ,
      IsClosedTestingEnvelope V ∧ V ≠ 0 ∧ V ≠ fun S : Finset (Fin 2) ↦ #S := by
  let φ : Finset (Fin 2) → ℕ := fun U ↦ if (0 : Fin 2) ∈ U then 1 else 0
  refine ⟨closedTestingBound φ, ⟨φ, fun U ↦ by simp only [φ]; split_ifs <;> omega, rfl⟩,
    fun h0 ↦ ?_, fun hcard ↦ ?_⟩
  · have hge : 1 ≤ closedTestingBound φ {1} := by
      simpa using card_le_closedTestingBound_of_subset (φ := φ) (S := ({1} : Finset (Fin 2)))
        (A := {1}) (U := {1}) Finset.Subset.rfl Finset.Subset.rfl (by simp [φ])
    have heq : closedTestingBound φ {1} = 0 := by simpa using congrFun h0 {1}
    omega
  · have hle : closedTestingBound φ {0} ≤ 0 :=
      closedTestingBound_le_iff.mpr fun A hA ⟨U, hAU, hU⟩ ↦ by
        have h0not : (0 : Fin 2) ∉ U := fun hmem ↦ by simp [φ, hmem] at hU
        have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hxA ↦
          h0not (Finset.mem_singleton.mp (hA hxA) ▸ hAU hxA)
        simp [hA0]
    have heq := congrFun hcard {0}; simp at heq; omega

/-- Coherent cardinality-bounded envelopes need not be closed testing envelopes: on the minimal
carrier `Fin 3`, the envelope taking value `0` on `∅`, `1` on subsets of size `1` or `2`, and
`2` on `Finset.univ` is coherent and cardinality-bounded yet admits no closed testing
representation. -/
theorem exists_isCoherentEnvelope_le_card_not_isClosedTestingEnvelope :
    ∃ V : Finset (Fin 3) → ℕ,
      IsCoherentEnvelope V ∧ (∀ S : Finset (Fin 3), V S ≤ #S) ∧ ¬ IsClosedTestingEnvelope V := by
  let V : Finset (Fin 3) → ℕ := fun S ↦
    if #S ≤ 1 then #S else if S = Finset.univ then 2 else 1
  have hV0 : V ∅ = 0 := by simp [V]
  have hVle2 : ∀ S : Finset (Fin 3), V S ≤ 2 := fun S ↦ by simp only [V]; split_ifs <;> omega
  have hVpos : ∀ S : Finset (Fin 3), S ≠ ∅ → 1 ≤ V S := fun S hS ↦ by
    have hcard : 1 ≤ #S := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS)
    simp only [V]; split_ifs <;> omega
  have hmono : Monotone V := fun S₁ S₂ hsub ↦ by
    by_cases h1 : S₁ = ∅
    · subst h1; simp [V]
    · have h2 : S₂ ≠ ∅ := fun h2 ↦ h1 (Finset.subset_empty.mp (h2 ▸ hsub))
      by_cases hu : S₁ = Finset.univ
      · subst hu; rw [Finset.Subset.antisymm (Finset.subset_univ S₂) hsub]
      · exact (show V S₁ ≤ 1 by simp only [V, hu, ↓reduceIte]; split_ifs <;> omega).trans
          (hVpos S₂ h2)
  have hsubadd : ∀ S₁ S₂ : Finset (Fin 3), V (S₁ ∪ S₂) ≤ V S₁ + V S₂ := fun S₁ S₂ ↦ by
    by_cases h1 : S₁ = ∅
    · subst h1; simp [hV0]
    · by_cases h2 : S₂ = ∅
      · subst h2; simp [hV0]
      · have := hVpos S₁ h1; have := hVpos S₂ h2; have := hVle2 (S₁ ∪ S₂); omega
  refine ⟨V, (isCoherentEnvelope_iff_monotone_and_subadditive hV0).mpr ⟨hmono, hsubadd⟩,
    fun S ↦ by simp only [V]; split_ifs <;> omega, fun hCT ↦ ?_⟩
  rcases (isClosedTestingEnvelope_iff_exists V).mp hCT with ⟨φ, hVeq⟩
  have huniv : closedTestingBound φ Finset.univ = 2 := hVeq ▸ (by simp [V] : V Finset.univ = 2)
  have hex : ∃ A : Finset (Fin 3), 2 ≤ #A ∧ ∃ U : Finset (Fin 3), A ⊆ U ∧ φ U = 0 := by
    by_contra hno; push Not at hno
    have hle1 : closedTestingBound φ Finset.univ ≤ 1 := closedTestingBound_le_iff.mpr
      fun A _ ⟨U, hAU, hφU⟩ ↦ by by_contra hgt; exact hno A (by omega) U hAU hφU
    omega
  rcases hex with ⟨A, hAcard, U, hAU, hφU⟩
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hAcard
  have hBne : B ≠ Finset.univ := fun hBuniv ↦ by subst hBuniv; simp at hBcard
  have hge2 : 2 ≤ closedTestingBound φ B :=
    hBcard ▸ card_le_closedTestingBound_of_subset Finset.Subset.rfl (hBA.trans hAU) hφU
  have hB : closedTestingBound φ B = 1 := hVeq ▸ (by simp [V, hBcard, hBne] : V B = 1)
  omega

/-- Non-vacuous witness for `closedTestingBound_coverage` on `Fin 2` under a Dirac probability
measure. -/
theorem exists_closedTestingBound_coverage_witness :
    ∃ (μ : MeasureTheory.Measure (Fin 2))
      (H₀ : Finset (Fin 2)) (α : ℝ) (φ : Fin 2 → Finset (Fin 2) → ℕ),
      MeasureTheory.IsProbabilityMeasure μ ∧ 0 < α ∧ α < 1 ∧
      μ.real {x | φ x H₀ ≠ 0} ≤ α ∧
      1 - α ≤ μ.real {x | ∀ S : Finset (Fin 2), #(S ∩ H₀) ≤ closedTestingBound (φ x) S} := by
  let μ : MeasureTheory.Measure (Fin 2) := MeasureTheory.Measure.dirac 0
  let φ : Fin 2 → Finset (Fin 2) → ℕ := fun x U ↦ if x = 0 then 0 else if U = {0} then 1 else 0
  have hα : μ.real {x | φ x {0} ≠ 0} ≤ (1 / 2 : ℝ) := by
    have h0 : μ.real {x | φ x {0} ≠ 0} = 0 := by simp [μ, φ, MeasureTheory.measureReal_def]
    linarith
  exact ⟨μ, {0}, (1 / 2 : ℝ), φ, inferInstance, by norm_num, by norm_num, hα,
    closedTestingBound_coverage μ {0} (1 / 2 : ℝ) φ hα⟩

end Witnesses

end Statistics

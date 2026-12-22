module

public import TauCeti.RingTheory.CompositionSeries.Additivity

import Mathlib.RingTheory.SimpleModule.Rank

/-!
# $\Omega$-Composition Lengths of Finite-Length Modules

Let `R` be an associative unital ring, `M` a left `R`-module, and `W : ι → Type*` a family of
left `R`-modules (representing a collection `\Omega` of simple `R`-modules without assuming
`Finite ι` or `Fintype ι`). For a composition series `s : CompositionSeries (Submodule R M)`,
`PaperLib.Submodule.omegaCompositionLength s W` counts the indices `j : Fin s.length` whose
composition factor is isomorphic to at least one `W i` — preventing double counting when `W`
repeats isomorphism classes. When `M` has finite length (`[IsNoetherian R M] [IsArtinian R M]`),
Jordan--Hölder invariance yields the module invariant `PaperLib.Module.omegaLength R M W`,
formalized unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.Submodule.omegaCompositionLength`,
  `PaperLib.Submodule.omegaCompositionLength_def`,
  `PaperLib.Submodule.omegaCompositionLength_eq_of_head_eq_of_last_eq`: series-level `\Omega`-length
  and its Jordan--Hölder invariance.
- `PaperLib.Module.omegaLength`, `PaperLib.Module.omegaLength_def`,
  `PaperLib.Submodule.omegaCompositionLength_eq_omegaLength`: `\Omega`-composition length
  `\rho_\Omega(M)` for finite-length modules.
- `PaperLib.Module.omegaLength_eq_length_of_forall_isSimpleModule`,
  `PaperLib.Module.omegaLength_eq_finrank`: coincidence with `Module.length` when `W` covers all
  simple `R`-modules, and with `Module.finrank` over a division ring.
- `PaperLib.Module.omegaLength_eq_submodule_add_quotient`,
  `PaperLib.Module.omegaLength_eq_add_of_exact`,
  `PaperLib.Module.omegaLength_eq_add_quotient_of_le`: additivity in short exact sequences and
  intervals.
- `PaperLib.Module.omegaLength_mono_submodule`, `PaperLib.Module.omegaLength_step_up`,
  `PaperLib.Module.omegaLength_step_down_between`, `PaperLib.Module.omegaLength_step_down`,
  `PaperLib.Module.omegaLength_sup_add_inf`: submodule monotonicity, upward and downward one-step
  refinement, and Grassmann modularity.
- `PaperLib.Module.omegaLength_prod`, `PaperLib.Module.omegaLength_pi`,
  `PaperLib.Module.omegaLength_pi_const`, `PaperLib.Module.omegaLength_pi_finset_compl_bot`,
  `PaperLib.Module.omegaLength_pi_univ_const`: finite product, coordinate-support, and
  uniform-power formulas.

## References

* Yang Xu, Haibin Kan, Guangyue Han, *A Galois Connection Approach to Wei-Type Duality
  Theorems*, arXiv:2011.13599 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v v' w w' w''

namespace PaperLib

namespace Submodule

section Series

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The number of indices `j : Fin s.length` of a composition series `s` whose composition factor
is linearly equivalent to at least one member `W i` of the family `W`. Using `Nat.card` over the
subtype of matching indices avoids both decidability assumptions and double counting when `W`
repeats isomorphism classes. -/
noncomputable def omegaCompositionLength (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] : ℕ :=
  Nat.card {j : Fin s.length // ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i)}

/-- Unfolding lemma for `Submodule.omegaCompositionLength`. -/
theorem omegaCompositionLength_def (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W =
      Nat.card {j : Fin s.length // ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i)} := by
  rfl

/-- Indicator-sum formula for `Submodule.omegaCompositionLength`. -/
theorem omegaCompositionLength_eq_sum_ite (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    [DecidablePred fun j : Fin s.length ↦ ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i)] :
    omegaCompositionLength s W =
      ∑ j : Fin s.length, if ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i) then 1 else 0 := by
  rw [omegaCompositionLength_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]

/-- `Submodule.omegaCompositionLength` never exceeds the total length of the series. -/
theorem omegaCompositionLength_le_length (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W ≤ s.length := by
  rw [omegaCompositionLength_def]
  exact (Finite.card_subtype_le _).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))

/-- `omegaCompositionLength s W` is positive iff some step factor matches some `W i`. -/
theorem omegaCompositionLength_pos_iff (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    0 < omegaCompositionLength s W ↔
      ∃ (j : Fin s.length) (i : ι), TauCeti.IsCompositionFactorAt s j (W i) := by
  rw [Nat.pos_iff_ne_zero, omegaCompositionLength_def, Nat.card_ne_zero]
  exact ⟨fun h ↦ h.1.elim fun j ↦ ⟨j.val, j.property⟩, fun ⟨j, i, hij⟩ ↦ ⟨⟨⟨j, i, hij⟩⟩,
    inferInstance⟩⟩

/-- `omegaCompositionLength s W = 0` iff no step factor matches any `W i`. -/
theorem omegaCompositionLength_eq_zero_iff (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W = 0 ↔
      ∀ (j : Fin s.length) (i : ι), ¬ TauCeti.IsCompositionFactorAt s j (W i) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, omegaCompositionLength_pos_iff]
  push Not
  rfl

/-- An empty family `W` gives zero `\Omega`-composition length. -/
@[simp]
theorem omegaCompositionLength_eq_zero_of_isEmpty (s : CompositionSeries (Submodule R M))
    {ι : Type w} [IsEmpty ι] (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W = 0 :=
  (omegaCompositionLength_eq_zero_iff s W).mpr fun _ i ↦ IsEmpty.elim ‹_› i

/-- If no `W i` is simple, then `omegaCompositionLength s W = 0`. -/
theorem omegaCompositionLength_eq_zero_of_forall_not_isSimpleModule
    (s : CompositionSeries (Submodule R M)) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (hW : ∀ i, ¬ IsSimpleModule R (W i)) :
    omegaCompositionLength s W = 0 :=
  (omegaCompositionLength_eq_zero_iff s W).mpr fun _ i h ↦ hW i h.isSimpleModule

/-- A length-zero series has zero `\Omega`-composition length. -/
theorem omegaCompositionLength_eq_zero_of_length_eq_zero (s : CompositionSeries (Submodule R M))
    (hs : s.length = 0) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W = 0 :=
  Nat.le_zero.mp ((omegaCompositionLength_le_length s W).trans_eq hs)

/-- If every factor of `s` matches some `W i`, then `omegaCompositionLength s W = s.length`. -/
theorem omegaCompositionLength_eq_length_of_forall (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hs : ∀ j : Fin s.length, ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i)) :
    omegaCompositionLength s W = s.length := by
  rw [omegaCompositionLength_def, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Monotonicity of `omegaCompositionLength` with respect to enlarging the family up to
isomorphism. -/
theorem omegaCompositionLength_mono_family (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ι' : Type*} (W' : ι' → Type*) [∀ i', AddCommGroup (W' i')] [∀ i', Module R (W' i')]
    (h : ∀ i : ι, ∃ i' : ι', Nonempty (W i ≃ₗ[R] W' i')) :
    omegaCompositionLength s W ≤ omegaCompositionLength s W' := by
  classical
  rw [omegaCompositionLength_eq_sum_ite, omegaCompositionLength_eq_sum_ite]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨i', ⟨e⟩⟩ := h i
    exact False.elim (h₂ ⟨i', hi.congr e⟩)
  · exact Nat.zero_le _
  · exact le_rfl

/-- `omegaCompositionLength` depends on the family `W` only through the set of isomorphism
classes of its members. -/
theorem omegaCompositionLength_congr_family (s : CompositionSeries (Submodule R M))
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ι' : Type*} (W' : ι' → Type*) [∀ i', AddCommGroup (W' i')] [∀ i', Module R (W' i')]
    (h₁ : ∀ i : ι, ∃ i' : ι', Nonempty (W i ≃ₗ[R] W' i'))
    (h₂ : ∀ i' : ι', ∃ i : ι, Nonempty (W' i' ≃ₗ[R] W i)) :
    omegaCompositionLength s W = omegaCompositionLength s W' :=
  le_antisymm (omegaCompositionLength_mono_family s W W' h₁)
    (omegaCompositionLength_mono_family s W' W h₂)

/-- Equivalent composition series have equal `\Omega`-composition length. -/
theorem omegaCompositionLength_eq_of_equivalent {s₁ s₂ : CompositionSeries (Submodule R M)}
    (h : s₁.Equivalent s₂) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s₁ W = omegaCompositionLength s₂ W := by
  obtain ⟨f, hf⟩ := h
  rw [omegaCompositionLength_def, omegaCompositionLength_def]
  refine Nat.card_congr (Equiv.subtypeEquiv f fun j ↦ ?_)
  have e := (hf j).linearEquiv
  exact exists_congr fun i ↦ by
    rw [TauCeti.isCompositionFactorAt_iff, TauCeti.isCompositionFactorAt_iff]
    exact ⟨fun ⟨g⟩ ↦ ⟨e.symm.trans g⟩, fun ⟨g⟩ ↦ ⟨e.trans g⟩⟩

/-- **Jordan--Hölder invariance**: two composition series with the same endpoints have the same
`\Omega`-composition length. -/
theorem omegaCompositionLength_eq_of_head_eq_of_last_eq
    {s₁ s₂ : CompositionSeries (Submodule R M)} (hhead : s₁.head = s₂.head)
    (hlast : s₁.last = s₂.last) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s₁ W = omegaCompositionLength s₂ W :=
  omegaCompositionLength_eq_of_equivalent (CompositionSeries.jordan_holder s₁ s₂ hhead hlast) W

/-- An injective linear map preserves `omegaCompositionLength`. -/
@[simp]
theorem omegaCompositionLength_mapCompositionSeriesOfInjective
    {N : Type v'} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength (TauCeti.mapCompositionSeriesOfInjective f hf s) W =
      omegaCompositionLength s W := by
  rw [omegaCompositionLength_def, omegaCompositionLength_def]
  refine Nat.card_congr (Equiv.subtypeEquiv
    (finCongr (TauCeti.mapCompositionSeriesOfInjective_length f hf s)) fun j ↦ ?_)
  exact exists_congr fun i ↦
    TauCeti.isCompositionFactorAt_mapCompositionSeriesOfInjective_iff f hf s j (W i)

/-- A surjective linear map preserves `omegaCompositionLength`. -/
@[simp]
theorem omegaCompositionLength_comapCompositionSeriesOfSurjective
    {N : Type v'} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (s : CompositionSeries (Submodule R N)) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength (TauCeti.comapCompositionSeriesOfSurjective f hf s) W =
      omegaCompositionLength s W := by
  rw [omegaCompositionLength_def, omegaCompositionLength_def]
  refine Nat.card_congr (Equiv.subtypeEquiv
    (finCongr (TauCeti.comapCompositionSeriesOfSurjective_length f hf s)) fun j ↦ ?_)
  exact exists_congr fun i ↦
    TauCeti.isCompositionFactorAt_comapCompositionSeriesOfSurjective_iff f hf s j (W i)

/-- Gluing two composition series end-to-end adds their `\Omega`-composition lengths. -/
@[simp]
theorem omegaCompositionLength_smash (p q : CompositionSeries (Submodule R M))
    (h : p.last = q.head) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength (p.smash q h) W =
      omegaCompositionLength p W + omegaCompositionLength q W := by
  classical
  rw [omegaCompositionLength_eq_sum_ite, omegaCompositionLength_eq_sum_ite,
    omegaCompositionLength_eq_sum_ite]
  refine (Fin.sum_univ_add _).trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [TauCeti.isCompositionFactorAt_smash_castAdd_iff]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [TauCeti.isCompositionFactorAt_smash_natAdd_iff]

/-- Along any prefix `s.take k` of a composition series `s`, the `\Omega`-composition length equals
the count of indices `j < k` matching some `W i`. -/
theorem omegaCompositionLength_take_eq_sum_ite (s : CompositionSeries (Submodule R M))
    (k : Fin (s.length + 1)) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    [DecidablePred fun j : Fin s.length ↦ ∃ i : ι, TauCeti.IsCompositionFactorAt s j (W i)] :
    omegaCompositionLength (s.take k) W =
      ∑ j : Fin (s.take k).length,
        if ∃ i : ι, TauCeti.IsCompositionFactorAt s ⟨j.val,
          lt_of_lt_of_le j.isLt (Fin.is_le k)⟩ (W i)
        then 1 else 0 := by
  classical
  rw [omegaCompositionLength_eq_sum_ite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac :
      (∃ i : ι, TauCeti.IsCompositionFactorAt (s.take k) j (W i)) ↔
        ∃ i : ι, TauCeti.IsCompositionFactorAt s ⟨j.val,
          lt_of_lt_of_le j.isLt (Fin.is_le k)⟩ (W i) :=
    exists_congr fun i ↦ TauCeti.isCompositionFactorAt_congr_of_eq rfl rfl
  simp [hfac]

/-- A composition series of a subsingleton module has zero `\Omega`-composition length. -/
theorem omegaCompositionLength_eq_zero_of_subsingleton [Subsingleton M]
    (s : CompositionSeries (Submodule R M)) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W = 0 :=
  omegaCompositionLength_eq_zero_of_length_eq_zero s
    (TauCeti.compositionSeries_length_eq_zero_of_subsingleton s) W

end Series

end Submodule

namespace Module

section Basic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- **The `\Omega`-composition length `\rho_\Omega(M)`** of a finite-length left `R`-module `M`
relative to a family `W : ι → Type*` of left `R`-modules: the number of composition factors of `M`
(counted with multiplicity, without double counting isomorphic entries of `W`) that are linearly
equivalent to some `W i`. -/
noncomputable def omegaLength {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    [IsNoetherian R M] [IsArtinian R M] : ℕ :=
  Submodule.omegaCompositionLength
    (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose W

variable {R M}

/-- Unfolding lemma for `Module.omegaLength`. -/
theorem omegaLength_def {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] [IsNoetherian R M] [IsArtinian R M] :
    omegaLength R M W = Submodule.omegaCompositionLength
      (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose W := by
  rfl

end Basic

end Module

namespace Submodule

/-- Every composition series of `M` from `⊥` to `⊤` computes `Module.omegaLength R M W`. -/
theorem omegaCompositionLength_eq_omegaLength {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    (s : CompositionSeries (Submodule R M)) (hbot : s.head = ⊥) (htop : s.last = ⊤)
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength s W = Module.omegaLength R M W := by
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [Module.omegaLength_def]
  exact omegaCompositionLength_eq_of_head_eq_of_last_eq
    (hbot.trans h.1.symm) (htop.trans h.2.symm) W

end Submodule

namespace Module

section Basic

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A subsingleton module has `\Omega`-composition length `0`. -/
@[simp, nontriviality]
theorem omegaLength_eq_zero_of_subsingleton [Subsingleton M] [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R M W = 0 := by
  rw [omegaLength_def]
  exact Submodule.omegaCompositionLength_eq_zero_of_subsingleton _ W

/-- The zero submodule `(⊥ : Submodule R M)` has `\Omega`-composition length `0`. -/
theorem omegaLength_bot [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R (⊥ : Submodule R M) W = 0 :=
  omegaLength_eq_zero_of_subsingleton W

/-- An empty family `W` yields `\Omega`-composition length `0`. -/
@[simp]
theorem omegaLength_eq_zero_of_isEmpty [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} [IsEmpty ι] (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R M W = 0 := by
  rw [omegaLength_def]
  exact Submodule.omegaCompositionLength_eq_zero_of_isEmpty _ W

/-- If no member of `W` is simple, then `Module.omegaLength R M W = 0`. -/
theorem omegaLength_eq_zero_of_forall_not_isSimpleModule [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ i, ¬ IsSimpleModule R (W i)) :
    omegaLength R M W = 0 := by
  rw [omegaLength_def]
  exact Submodule.omegaCompositionLength_eq_zero_of_forall_not_isSimpleModule _ W hW

/-- `Module.omegaLength R M W` is bounded above by the total composition length `Module.length`. -/
theorem omegaLength_le_length [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    (omegaLength R M W : ℕ∞) ≤ Module.length R M := by
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [omegaLength_def, ← Module.length_compositionSeries _ h.1 h.2, Nat.cast_le]
  exact Submodule.omegaCompositionLength_le_length _ W

/-- Linearly equivalent modules have equal `\Omega`-composition length. -/
theorem omegaLength_eq_of_linearEquiv [IsNoetherian R M] [IsArtinian R M]
    {N : Type v'} [AddCommGroup N] [Module R N] [IsNoetherian R N] [IsArtinian R N]
    (e : M ≃ₗ[R] N) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R M W = omegaLength R N W := by
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  rw [← Submodule.omegaCompositionLength_eq_omegaLength s hbot htop W,
    ← Submodule.omegaCompositionLength_eq_omegaLength
      (TauCeti.mapCompositionSeriesOfInjective (e : M →ₗ[R] N) e.injective s)
      (by simp [hbot]) (by simp [htop, e.range]) W,
    Submodule.omegaCompositionLength_mapCompositionSeriesOfInjective]

end Basic

end Module

namespace LinearEquiv

/-- Dot-notation alias for `Module.omegaLength_eq_of_linearEquiv`. -/
theorem omegaLength_eq {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] {N : Type v'} [AddCommGroup N] [Module R N]
    [IsNoetherian R N] [IsArtinian R N] (e : M ≃ₗ[R] N) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    Module.omegaLength R M W = Module.omegaLength R N W :=
  Module.omegaLength_eq_of_linearEquiv e W

end LinearEquiv

namespace Module

section Basic

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Monotonicity of `Module.omegaLength` under enlarging the family `W` up to isomorphism. -/
theorem omegaLength_mono_family [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ι' : Type*} (W' : ι' → Type*) [∀ i', AddCommGroup (W' i')] [∀ i', Module R (W' i')]
    (h : ∀ i : ι, ∃ i' : ι', Nonempty (W i ≃ₗ[R] W' i')) :
    omegaLength R M W ≤ omegaLength R M W' := by
  rw [omegaLength_def, omegaLength_def]
  exact Submodule.omegaCompositionLength_mono_family _ W W' h

/-- `Module.omegaLength` depends on `W` only up to isomorphism classes of its members. -/
theorem omegaLength_congr_family [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ι' : Type*} (W' : ι' → Type*) [∀ i', AddCommGroup (W' i')] [∀ i', Module R (W' i')]
    (h₁ : ∀ i : ι, ∃ i' : ι', Nonempty (W i ≃ₗ[R] W' i'))
    (h₂ : ∀ i' : ι', ∃ i : ι, Nonempty (W' i' ≃ₗ[R] W i)) :
    omegaLength R M W = omegaLength R M W' := by
  rw [omegaLength_def, omegaLength_def]
  exact Submodule.omegaCompositionLength_congr_family _ W W' h₁ h₂

/-- A simple module matching some `W i` has `\Omega`-composition length `1`. -/
theorem omegaLength_eq_one_of_isSimpleModule [IsSimpleModule R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∃ i : ι, Nonempty (M ≃ₗ[R] W i)) :
    omegaLength R M W = 1 := by
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [omegaLength_def, Submodule.omegaCompositionLength_eq_length_of_forall]
  · exact TauCeti.compositionSeries_length_eq_one_of_isSimpleModule h.1 h.2
  · intro j
    obtain ⟨i, hi⟩ := hW
    exact ⟨i, (TauCeti.isCompositionFactorAt_iff_of_isSimpleModule h.1 h.2 j (W i)).mpr hi⟩

/-- A simple module matching no `W i` has `\Omega`-composition length `0`. -/
theorem omegaLength_eq_zero_of_isSimpleModule_of_forall_isEmpty [IsSimpleModule R M]
    [IsArtinian R M] {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ i : ι, IsEmpty (M ≃ₗ[R] W i)) :
    omegaLength R M W = 0 := by
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [omegaLength_def]
  refine (Submodule.omegaCompositionLength_eq_zero_iff _ W).mpr fun j i hfac ↦ ?_
  have he : Nonempty (M ≃ₗ[R] W i) :=
    (TauCeti.isCompositionFactorAt_iff_of_isSimpleModule h.1 h.2 j (W i)).mp hfac
  exact (hW i).false he.some

/-- When `W` hits every isomorphism class of simple `R`-modules (equivalently every `R ⧸ 𝔪` in
`Type u`), `Module.omegaLength R M W` equals the full composition length `Module.length R M`. -/
theorem omegaLength_eq_length_of_forall_isSimpleModule [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ (X : Type u) [AddCommGroup X] [Module R X], IsSimpleModule R X →
      ∃ i : ι, Nonempty (X ≃ₗ[R] W i)) :
    (omegaLength R M W : ℕ∞) = Module.length R M := by
  let s := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [omegaLength_def, ← Module.length_compositionSeries s h.1 h.2, Nat.cast_inj]
  refine Submodule.omegaCompositionLength_eq_length_of_forall s W fun j ↦ ?_
  have hsimp := TauCeti.isSimpleModule_subquotient s j
  obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
  have hquot : IsSimpleModule R (R ⧸ I) := IsSimpleModule.congr e.symm
  obtain ⟨i, ⟨g⟩⟩ := hW (R ⧸ I) hquot
  exact ⟨i, (TauCeti.isCompositionFactorAt_iff).mpr ⟨e.trans g⟩⟩

/-- Variant of `Module.omegaLength_eq_length_of_forall_isSimpleModule` where `W` is assumed to hit
every simple `R`-module in the universe of `M`. -/
theorem omegaLength_eq_length_of_forall_isSimpleModule_ambient [IsNoetherian R M] [IsArtinian R M]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ (X : Type v) [AddCommGroup X] [Module R X], IsSimpleModule R X →
      ∃ i : ι, Nonempty (X ≃ₗ[R] W i)) :
    (omegaLength R M W : ℕ∞) = Module.length R M := by
  let s := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose
  have h := (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec
  rw [omegaLength_def, ← Module.length_compositionSeries s h.1 h.2, Nat.cast_inj]
  refine Submodule.omegaCompositionLength_eq_length_of_forall s W fun j ↦ ?_
  obtain ⟨i, hi⟩ := hW _ (TauCeti.isSimpleModule_subquotient s j)
  exact ⟨i, (TauCeti.isCompositionFactorAt_iff).mpr hi⟩

end Basic

section DivisionRing

/-- Over a division ring `R`, every simple `R`-module is isomorphic to `R`, so for any nonempty
family `W` of simple `R`-modules, `Module.omegaLength R M W = Module.finrank R M`. -/
theorem omegaLength_eq_finrank {R : Type u} [DivisionRing R] {M : Type v} [AddCommGroup M]
    [Module R M] [IsNoetherian R M] [IsArtinian R M] {ι : Type w} [Nonempty ι] (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (hW : ∀ i, IsSimpleModule R (W i)) :
    omegaLength R M W = Module.finrank R M := by
  have hsimps : ∀ (X : Type u) [AddCommGroup X] [Module R X], IsSimpleModule R X →
      ∃ i : ι, Nonempty (X ≃ₗ[R] W i) := by
    intro X _ _ hX
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have : IsSimpleModule R (W i₀) := hW i₀
    obtain ⟨I, hI, ⟨eX⟩⟩ := isSimpleModule_iff_quot_maximal.mp hX
    obtain ⟨J, hJ, ⟨eW⟩⟩ := isSimpleModule_iff_quot_maximal.mp (hW i₀)
    have hbotI : I = ⊥ :=
      (eq_bot_or_eq_top I).resolve_right (Ideal.IsMaximal.ne_top hI)
    have hbotJ : J = ⊥ :=
      (eq_bot_or_eq_top J).resolve_right (Ideal.IsMaximal.ne_top hJ)
    have eXR : X ≃ₗ[R] R := eX.trans (Submodule.quotEquivOfEqBot I hbotI)
    have eWR : W i₀ ≃ₗ[R] R := eW.trans (Submodule.quotEquivOfEqBot J hbotJ)
    exact ⟨i₀, ⟨eXR.trans eWR.symm⟩⟩
  have hlen := omegaLength_eq_length_of_forall_isSimpleModule (M := M) W hsimps
  have : Module.Finite R M := _root_.Module.IsNoetherian.finite R M
  rw [Module.length_eq_finrank] at hlen
  exact Nat.cast_injective hlen

end DivisionRing

section ExactnessAndModularity

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **Additivity on submodules and quotients**:
`omegaLength R M W = omegaLength R p W + omegaLength R (M ⧸ p) W`. -/
theorem omegaLength_eq_submodule_add_quotient [IsNoetherian R M] [IsArtinian R M]
    (p : Submodule R M) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R M W = omegaLength R p W + omegaLength R (M ⧸ p) W := by
  obtain ⟨t, htbot, httop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R p
  obtain ⟨u, hubot, hutop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (M ⧸ p)
  have hconnect :
      (TauCeti.mapCompositionSeriesOfInjective p.subtype p.injective_subtype t).last =
        (TauCeti.comapCompositionSeriesOfSurjective p.mkQ p.mkQ_surjective u).head := by
    simp [httop, hubot]
  have hsmash := Submodule.omegaCompositionLength_eq_omegaLength
    ((TauCeti.mapCompositionSeriesOfInjective p.subtype p.injective_subtype t).smash
      (TauCeti.comapCompositionSeriesOfSurjective p.mkQ p.mkQ_surjective u) hconnect)
    (by simp [RelSeries.head_smash, htbot]) (by simp [RelSeries.last_smash, hutop]) W
  rw [← hsmash, Submodule.omegaCompositionLength_smash,
    Submodule.omegaCompositionLength_mapCompositionSeriesOfInjective,
    Submodule.omegaCompositionLength_comapCompositionSeriesOfSurjective,
    Submodule.omegaCompositionLength_eq_omegaLength t htbot httop W,
    Submodule.omegaCompositionLength_eq_omegaLength u hubot hutop W]

/-- **Additivity in a short exact sequence** `0 → A → M → B → 0`. -/
theorem omegaLength_eq_add_of_exact [IsNoetherian R M] [IsArtinian R M]
    {A : Type v'} [AddCommGroup A] [Module R A] [IsNoetherian R A] [IsArtinian R A]
    {B : Type w''} [AddCommGroup B] [Module R B] [IsNoetherian R B] [IsArtinian R B]
    (f : A →ₗ[R] M) (g : M →ₗ[R] B) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R M W = omegaLength R A W + omegaLength R B W := by
  rw [omegaLength_eq_submodule_add_quotient (LinearMap.range f) W,
    omegaLength_eq_of_linearEquiv (LinearEquiv.ofInjective f hf) W,
    ← omegaLength_eq_of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp hfg).symm).trans
        (g.quotKerEquivOfSurjective hg)) W]

/-- Monotonicity under an injective linear map. -/
theorem omegaLength_le_of_injective [IsNoetherian R M] [IsArtinian R M]
    {A : Type v'} [AddCommGroup A] [Module R A] [IsNoetherian R A] [IsArtinian R A]
    (f : A →ₗ[R] M) (hf : Function.Injective f) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R A W ≤ omegaLength R M W := by
  rw [omegaLength_eq_add_of_exact f (LinearMap.range f).mkQ hf
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f) W]
  exact Nat.le_add_right _ _

/-- Monotonicity under a surjective linear map. -/
theorem omegaLength_le_of_surjective [IsNoetherian R M] [IsArtinian R M]
    {B : Type w''} [AddCommGroup B] [Module R B] [IsNoetherian R B] [IsArtinian R B]
    (g : M →ₗ[R] B) (hg : Function.Surjective g) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R B W ≤ omegaLength R M W := by
  rw [omegaLength_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.injective_subtype _) hg (LinearMap.exact_subtype_ker_map g) W]
  exact Nat.le_add_left _ _

/-- **Interval additivity**: for submodules `p ≤ q` of `M`,
`omegaLength R q W = omegaLength R p W + omegaLength R (↥q ⧸ Submodule.comap q.subtype p) W`. -/
theorem omegaLength_eq_add_quotient_of_le [IsNoetherian R M] [IsArtinian R M]
    {p q : Submodule R M} (hpq : p ≤ q) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R q W =
      omegaLength R p W + omegaLength R (↥q ⧸ Submodule.comap q.subtype p) W := by
  rw [omegaLength_eq_submodule_add_quotient (Submodule.comap q.subtype p) W,
    omegaLength_eq_of_linearEquiv (Submodule.comapSubtypeEquivOfLe hpq) W]

/-- Submodule monotonicity of `Module.omegaLength`: if `p ≤ q`, then
`omegaLength R p W ≤ omegaLength R q W`. -/
theorem omegaLength_mono_submodule [IsNoetherian R M] [IsArtinian R M]
    {p q : Submodule R M} (hpq : p ≤ q) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R p W ≤ omegaLength R q W := by
  rw [omegaLength_eq_add_quotient_of_le hpq W]
  exact Nat.le_add_right _ _

end ExactnessAndModularity

end Module

namespace Submodule

/-- A composition series `v` in `Submodule R N` with `v.head = ⊥` computes
`Module.omegaLength R ↥v.last W`. -/
theorem omegaCompositionLength_eq_omegaLength_of_head_eq_bot {R : Type u} [Ring R]
    {N : Type v'} [AddCommGroup N] [Module R N] [IsNoetherian R N] [IsArtinian R N]
    (v : CompositionSeries (Submodule R N)) (hbot : v.head = ⊥) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaCompositionLength v W = Module.omegaLength R ↥v.last W := by
  obtain ⟨t, htbot, httop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R ↥v.last
  let t' := TauCeti.mapCompositionSeriesOfInjective v.last.subtype v.last.injective_subtype t
  have hhead : t'.head = v.head := by simp [t', htbot, hbot]
  have hlast : t'.last = v.last := by simp [t', httop]
  rw [← omegaCompositionLength_eq_of_head_eq_of_last_eq hhead hlast W,
    omegaCompositionLength_mapCompositionSeriesOfInjective,
    omegaCompositionLength_eq_omegaLength t htbot httop W]

end Submodule

namespace Module

section ExactnessAndModularity

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Helper equivalence identifying `(r ⧸ comap r.subtype p)` with `r'` when
`r = (r'.comap p'.mkQ).map q.subtype`. -/
private noncomputable def subquotientEquivImageComapMkQ
    (p q : Submodule R M)
    (r' : Submodule R (↥q ⧸ Submodule.comap q.subtype p)) :
    (↥((r'.comap (Submodule.comap q.subtype p).mkQ).map q.subtype) ⧸
      Submodule.comap
        ((r'.comap (Submodule.comap q.subtype p).mkQ).map q.subtype).subtype p) ≃ₗ[R]
      ↥r' := by
  let p' : Submodule R q := Submodule.comap q.subtype p
  let rQ : Submodule R q := r'.comap p'.mkQ
  let r : Submodule R M := rQ.map q.subtype
  let e1 : ↥r ≃ₗ[R] ↥rQ :=
    { toFun := fun x ↦ ⟨⟨x.val, by rcases x.property with ⟨y, _, hyx⟩; exact hyx ▸ y.property⟩,
        by rcases x.property with ⟨y, hy, hyx⟩; exact (Subtype.ext hyx : y = ⟨x.val, _⟩) ▸ hy⟩
      invFun := fun y ↦ ⟨y.val.val, y.val, y.property, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he1_val : ∀ x : ↥r, ((e1 x : ↥q) : M) = x.val := fun _ ↦ rfl
  have hcomap : (Submodule.comap r.subtype p).map e1.toLinearMap =
      Submodule.comap rQ.subtype p' := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply, p']
    constructor
    · rintro ⟨⟨z, hz⟩, hzp, hze⟩
      have hval : (z : M) = y.val := by
        have h1 : ((e1 ⟨z, hz⟩ : ↥q) : M) = (y : M) :=
          congrArg Subtype.val (congrArg Subtype.val hze)
        rwa [he1_val ⟨z, hz⟩] at h1
      rwa [← hval]
    · intro hyp
      have hyr : (y : M) ∈ r := ⟨y, hy, rfl⟩
      refine ⟨⟨y.val, hyr⟩, hyp, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact he1_val ⟨y.val, hyr⟩
  let e2 := Submodule.Quotient.equiv _ _ e1 hcomap
  have hrQ_surj : Function.Surjective ((p'.mkQ.comp rQ.subtype).codRestrict r' fun y ↦ y.property)
    := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := p'.mkQ_surjective z
    exact ⟨⟨y, hz⟩, rfl⟩
  have hker : LinearMap.ker ((p'.mkQ.comp rQ.subtype).codRestrict r' fun y ↦ y.property) =
      Submodule.comap rQ.subtype p' := by
    ext ⟨y, hy⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
    change (p'.mkQ y = 0) ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  let e3 := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hrQ_surj)
  exact e2.trans e3

/-- **Upward one-step refinement**: if `p ≤ q` and `omegaLength R p W < omegaLength R q W`, there
exists an intermediate submodule `r` with `p ≤ r ≤ q` and
`omegaLength R r W = omegaLength R p W + 1`. -/
theorem omegaLength_step_up [IsNoetherian R M] [IsArtinian R M]
    {p q : Submodule R M} (hpq : p ≤ q) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hlt : omegaLength R p W < omegaLength R q W) :
    ∃ r : Submodule R M, p ≤ r ∧ r ≤ q ∧ omegaLength R r W = omegaLength R p W + 1 := by
  classical
  let p' : Submodule R q := Submodule.comap q.subtype p
  have hadd : omegaLength R ↥q W = omegaLength R ↥p W + omegaLength R (↥q ⧸ p') W :=
    omegaLength_eq_add_quotient_of_le hpq W
  have hpos : 0 < omegaLength R (↥q ⧸ p') W := by omega
  obtain ⟨u, hubot, hutop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (↥q ⧸ p')
  rw [← Submodule.omegaCompositionLength_eq_omegaLength u hubot hutop W,
    Submodule.omegaCompositionLength_pos_iff] at hpos
  let P : ℕ → Prop := fun k ↦
    ∃ hk : k < u.length, ∃ i : ι, TauCeti.IsCompositionFactorAt u ⟨k, hk⟩ (W i)
  have hex : ∃ k, P k := by
    obtain ⟨j, i, hij⟩ := hpos
    exact ⟨j.val, j.isLt, i, hij⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_spec : P j₀ := Nat.find_spec hex
  have hj₀_lt : j₀ < u.length := hj₀_spec.1
  have hmin : ∀ k < j₀, ¬ P k := fun k hk ↦ Nat.find_min hex hk
  let k₀ : Fin (u.length + 1) := ⟨j₀ + 1, Nat.succ_lt_succ hj₀_lt⟩
  let r' : Submodule R (↥q ⧸ p') := u k₀
  let rQ : Submodule R q := r'.comap p'.mkQ
  let r : Submodule R M := rQ.map q.subtype
  have hprQ : p' ≤ rQ := by
    intro x hx
    simp only [rQ, Submodule.mem_comap, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero p').mpr hx, Submodule.zero_mem]
  have hpr : p ≤ r := by
    intro x hx
    refine ⟨⟨x, hpq hx⟩, hprQ ?_, rfl⟩
    simpa [p', Submodule.mem_comap] using hx
  have hrq : r ≤ q := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have htake : Submodule.omegaCompositionLength (u.take k₀) W = 1 := by
    rw [Submodule.omegaCompositionLength_take_eq_sum_ite]
    have hsplit : ∀ j : Fin (u.take k₀).length,
        (if ∃ i : ι, TauCeti.IsCompositionFactorAt u
            ⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le k₀)⟩ (W i) then 1 else 0) =
          if j.val = j₀ then 1 else 0 := by
      intro j
      by_cases hj : j.val = j₀
      · have hposj : ∃ i : ι, TauCeti.IsCompositionFactorAt u
            ⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le k₀)⟩ (W i) := by
          obtain ⟨_, i, hi⟩ := hj₀_spec
          have heq : (⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le k₀)⟩ : Fin u.length) =
              ⟨j₀, hj₀_lt⟩ := Fin.ext hj
          rw [heq]
          exact ⟨i, hi⟩
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hposj h).trans
          (ite_eq_left_iff.mpr fun h ↦ absurd hj h).symm
      · have hjlt : j.val < j₀ := by
          have hj_lt : j.val < j₀ + 1 := j.isLt
          omega
        have hneg : ¬ ∃ i : ι, TauCeti.IsCompositionFactorAt u
            ⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le k₀)⟩ (W i) := by
          rintro ⟨i, hi⟩
          exact hmin j.val hjlt ⟨lt_of_lt_of_le j.isLt (Fin.is_le k₀), i, hi⟩
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hneg).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hj).symm
    simp_rw [hsplit]
    have hcard :
        Finset.card (Finset.univ.filter fun j : Fin (u.take k₀).length ↦ j.val = j₀) = 1 := by
      have hj0mem : j₀ < (u.take k₀).length := Nat.lt_succ_self j₀
      rw [Finset.card_eq_one]
      refine ⟨⟨j₀, hj0mem⟩, Finset.ext fun j ↦ ?_⟩
      simp [Fin.ext_iff]
    rw [← Finset.card_filter, hcard]
  have hr'_len : omegaLength R ↥r' W = 1 := by
    have h := Submodule.omegaCompositionLength_eq_omegaLength_of_head_eq_bot (u.take k₀)
      (by simp [hubot]) W
    have hlast : (u.take k₀).last = r' := RelSeries.last_take u k₀
    have heq := omegaLength_eq_of_linearEquiv (LinearEquiv.ofEq _ _ hlast) W
    exact heq.symm.trans (h.symm.trans htake)
  refine ⟨r, hpr, hrq, ?_⟩
  rw [omegaLength_eq_add_quotient_of_le hpr W,
    omegaLength_eq_of_linearEquiv (subquotientEquivImageComapMkQ p q r') W, hr'_len]

/-- **Relative downward one-step refinement**: if `p ≤ q` and
`omegaLength R p W < omegaLength R q W`, there exists an intermediate submodule `r` with
`p ≤ r ≤ q` and `omegaLength R r W + 1 = omegaLength R q W`. -/
theorem omegaLength_step_down_between [IsNoetherian R M] [IsArtinian R M]
    {p q : Submodule R M} (hpq : p ≤ q) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hlt : omegaLength R p W < omegaLength R q W) :
    ∃ r : Submodule R M, p ≤ r ∧ r ≤ q ∧ omegaLength R r W + 1 = omegaLength R q W := by
  classical
  let p' : Submodule R q := Submodule.comap q.subtype p
  have hadd : omegaLength R ↥q W = omegaLength R ↥p W + omegaLength R (↥q ⧸ p') W :=
    omegaLength_eq_add_quotient_of_le hpq W
  have hpos : 0 < omegaLength R (↥q ⧸ p') W := by omega
  obtain ⟨u, hubot, hutop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (↥q ⧸ p')
  rw [← Submodule.omegaCompositionLength_eq_omegaLength u hubot hutop W,
    Submodule.omegaCompositionLength_pos_iff] at hpos
  let S : Finset (Fin u.length) :=
    Finset.univ.filter fun j : Fin u.length ↦ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i)
  have hSne : S.Nonempty := by
    obtain ⟨j, i, hij⟩ := hpos
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hij⟩⟩
  let j₁ : Fin u.length := S.max' hSne
  have hj₁_mem : j₁ ∈ S := Finset.max'_mem S hSne
  have hj₁_fac : ∃ i : ι, TauCeti.IsCompositionFactorAt u j₁ (W i) :=
    (Finset.mem_filter.mp hj₁_mem).2
  have hj₁_max : ∀ j : Fin u.length, j₁ < j →
      ¬ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i) := by
    intro j hj hfac
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfac⟩
    exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hj)
  let r' : Submodule R (↥q ⧸ p') := u j₁.castSucc
  let rQ : Submodule R q := r'.comap p'.mkQ
  let r : Submodule R M := rQ.map q.subtype
  have hprQ : p' ≤ rQ := by
    intro x hx
    simp only [rQ, Submodule.mem_comap, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero p').mpr hx, Submodule.zero_mem]
  have hpr : p ≤ r := by
    intro x hx
    refine ⟨⟨x, hpq hx⟩, hprQ ?_, rfl⟩
    simpa [p', Submodule.mem_comap] using hx
  have hrq : r ≤ q := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have htake : Submodule.omegaCompositionLength (u.take j₁.castSucc) W + 1 =
      Submodule.omegaCompositionLength u W := by
    rw [Submodule.omegaCompositionLength_take_eq_sum_ite,
      Submodule.omegaCompositionLength_eq_sum_ite]
    have htake_sum :
        (∑ j : Fin (u.take j₁.castSucc).length,
          if ∃ i : ι, TauCeti.IsCompositionFactorAt u
              ⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le j₁.castSucc)⟩ (W i) then 1 else 0) =
        ∑ j : Fin u.length,
          if j < j₁ ∧ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i) then 1 else 0 := by
      rw [← Finset.card_filter, ← Finset.card_filter]
      refine Finset.card_bij
        (fun j _ ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Fin.is_le j₁.castSucc)⟩) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_, hj.2⟩
        exact j.isLt
      · intro a _ b _ hab
        ext
        exact congrArg (Fin.val : Fin u.length → ℕ) hab
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hjlt : j.val < (u.take j₁.castSucc).length := hj.2.1
        refine ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩, ?_⟩
        ext; rfl
    rw [htake_sum]
    have hsplit :
        (∑ j : Fin u.length,
          if ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i) then 1 else 0) =
        (∑ j : Fin u.length,
          if j < j₁ ∧ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i) then 1 else 0) + 1 := by
      rw [← Finset.card_filter, ← Finset.card_filter]
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin u.length ↦
            j < j₁ ∧ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i))
          {j₁} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        exact fun h ↦ lt_irrefl j₁ h.2.1
      have hunion :
          (Finset.univ.filter fun j : Fin u.length ↦
            ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i)) =
          insert j₁ (Finset.univ.filter fun j : Fin u.length ↦
            j < j₁ ∧ ∃ i : ι, TauCeti.IsCompositionFactorAt u j (W i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hfac
          rcases lt_trichotomy j j₁ with hlt' | rfl | hgt'
          · exact Or.inr ⟨hlt', hfac⟩
          · exact Or.inl rfl
          · exact absurd hfac (hj₁_max j hgt')
        · rintro (rfl | ⟨_, hfac⟩)
          · exact hj₁_fac
          · exact hfac
      rw [hunion, Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj)]
    exact hsplit.symm
  have hr'_len : omegaLength R ↥r' W + 1 = omegaLength R (↥q ⧸ p') W := by
    have h := Submodule.omegaCompositionLength_eq_omegaLength_of_head_eq_bot (u.take j₁.castSucc)
      (by simp [hubot]) W
    have hlast : (u.take j₁.castSucc).last = r' := RelSeries.last_take u j₁.castSucc
    have heq := omegaLength_eq_of_linearEquiv (LinearEquiv.ofEq _ _ hlast) W
    rw [← Submodule.omegaCompositionLength_eq_omegaLength u hubot hutop W, ← htake, h, heq]
  refine ⟨r, hpr, hrq, ?_⟩
  calc
    omegaLength R ↥r W + 1
      = (omegaLength R ↥p W + omegaLength R (↥r ⧸ Submodule.comap r.subtype p) W) + 1 := by
          rw [omegaLength_eq_add_quotient_of_le hpr W]
    _ = omegaLength R ↥p W + (omegaLength R ↥r' W + 1) := by
          rw [omegaLength_eq_of_linearEquiv (subquotientEquivImageComapMkQ p q r') W, add_assoc]
    _ = omegaLength R ↥p W + omegaLength R (↥q ⧸ p') W := by
          rw [hr'_len]
    _ = omegaLength R ↥q W := (omegaLength_eq_add_quotient_of_le hpq W).symm

/-- **Downward one-step refinement**: if `0 < omegaLength R q W`, there exists a submodule `r ≤ q`
with `omegaLength R r W + 1 = omegaLength R q W`. -/
theorem omegaLength_step_down [IsNoetherian R M] [IsArtinian R M]
    {q : Submodule R M} {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (hpos : 0 < omegaLength R q W) :
    ∃ r : Submodule R M, r ≤ q ∧ omegaLength R r W + 1 = omegaLength R q W := by
  have hlt : omegaLength R (⊥ : Submodule R M) W < omegaLength R q W := by
    simpa [omegaLength_bot] using hpos
  obtain ⟨r, _, hrq, hlen⟩ := omegaLength_step_down_between (bot_le : (⊥ : Submodule R M) ≤ q) W hlt
  exact ⟨r, hrq, hlen⟩

/-- **Grassmann modularity for $\Omega$-composition length**:
`omegaLength R ↥(p ⊔ q) W + omegaLength R ↥(p ⊓ q) W = omegaLength R p W + omegaLength R q W`. -/
theorem omegaLength_sup_add_inf [IsNoetherian R M] [IsArtinian R M]
    (p q : Submodule R M) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R ↥(p ⊔ q) W + omegaLength R ↥(p ⊓ q) W =
      omegaLength R p W + omegaLength R q W := by
  have hsup := omegaLength_eq_add_quotient_of_le (le_sup_left : p ≤ p ⊔ q) W
  have hinf := omegaLength_eq_add_quotient_of_le (inf_le_right : p ⊓ q ≤ q) W
  have hquot :
      omegaLength R (↥(p ⊔ q) ⧸ Submodule.comap (p ⊔ q).subtype p) W =
        omegaLength R (↥q ⧸ Submodule.comap q.subtype (p ⊓ q)) W := by
    have e1 := Submodule.quotEquivOfEq (Submodule.comap q.subtype (p ⊓ q))
      (Submodule.comap q.subtype q ⊓ Submodule.comap q.subtype p) (by ext x; simp)
    have e2 := LinearMap.quotientInfEquivSupQuotient q p
    have heq : q ⊔ p = p ⊔ q := sup_comm q p
    let e3 : (↥(q ⊔ p) ⧸ Submodule.comap (q ⊔ p).subtype p) ≃ₗ[R]
        (↥(p ⊔ q) ⧸ Submodule.comap (p ⊔ q).subtype p) :=
      Submodule.subquotientEquivOfEq p (q ⊔ p) p (p ⊔ q) rfl heq
    exact omegaLength_eq_of_linearEquiv ((e1.trans e2).trans e3).symm W
  omega

end ExactnessAndModularity

section Products

variable {R : Type u} [Ring R]

/-- **Additivity on a binary product**: `ρ_Ω(M × N) = ρ_Ω(M) + ρ_Ω(N)`. -/
@[simp]
theorem omegaLength_prod {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M]
    {N : Type v'} [AddCommGroup N] [Module R N] [IsNoetherian R N] [IsArtinian R N]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R (M × N) W = omegaLength R M W + omegaLength R N W :=
  omegaLength_eq_add_of_exact (LinearMap.inl R M N) (LinearMap.snd R M N)
    LinearMap.inl_injective LinearMap.snd_surjective Function.Exact.inl_snd W

/-- **Additivity on a finite product**: `ρ_Ω(∀ e, N e) = ∑ e, ρ_Ω(N e)`. -/
@[simp]
theorem omegaLength_pi : ∀ {E : Type*} [Fintype E]
    (N : E → Type*) [∀ e, AddCommGroup (N e)] [∀ e, Module R (N e)]
    [∀ e, IsNoetherian R (N e)] [∀ e, IsArtinian R (N e)]
    {ι : Type w} (W : ι → Type w') [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)],
    omegaLength R (∀ e, N e) W = ∑ e, omegaLength R (N e) W := by
  apply Fintype.induction_empty_option
  · intro α β _ e IH N _ _ _ _ ι W _ _
    let _ : Fintype α := .ofEquiv β e.symm
    rw [← omegaLength_eq_of_linearEquiv (LinearEquiv.piCongrLeft R N e) W, IH,
      e.sum_comp (fun a ↦ omegaLength R (N a) W)]
  · intro N _ _ _ _ ι W _ _
    simp [omegaLength_eq_zero_of_subsingleton]
  · intro E _ IH N _ _ _ _ ι W _ _
    rw [omegaLength_eq_of_linearEquiv (LinearEquiv.piOptionEquivProd R) W,
      omegaLength_prod, IH, Fintype.sum_option]

/-- `\Omega`-composition length of a finite constant function space `E → M`. -/
theorem omegaLength_pi_const {E : Type*} [Fintype E] {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R (E → M) W = Fintype.card E * omegaLength R M W := by
  rw [omegaLength_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Linear equivalence identifying `Submodule.pi I (fun _ ↦ ⊥)` with functions supported outside
`I`. -/
private noncomputable def piComplBotLinearEquiv (E : Type*) {M : Type v}
    [AddCommGroup M] [Module R M] (I : Set E) :
    ↥(Submodule.pi I (fun _ ↦ (⊥ : Submodule R M))) ≃ₗ[R] ({e : E // e ∉ I} → M) := by
  classical
  refine
    { toFun := fun α e ↦ α.val e.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun β ↦
        ⟨fun e ↦ if he : e ∈ I then 0 else β ⟨e, he⟩,
          fun e he ↦ by simp [he]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro ⟨α, hα⟩
    ext e
    by_cases he : e ∈ I
    · simp [he, (Submodule.mem_bot R).mp (hα e he)]
    · simp [he]
  · intro β
    ext ⟨e, he⟩
    simp [he]

/-- Linear equivalence identifying `Submodule.pi Set.univ p` with `∀ e, p e`. -/
private def piUnivLinearEquiv (E : Type*) {M : Type v} [AddCommGroup M] [Module R M]
    (p : E → Submodule R M) :
    ↥(Submodule.pi Set.univ p) ≃ₗ[R] (∀ e : E, ↥(p e)) where
  toFun α e := ⟨α.val e, α.property e (Set.mem_univ e)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun β := ⟨fun e ↦ (β e).val, fun e _ ↦ (β e).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `\Omega`-composition length of `Submodule.pi (J : Set E)ᶜ (fun _ ↦ ⊥)` for `J : Finset E`:
`ρ_Ω(δ(J)) = J.card * ρ_Ω(M)`. -/
theorem omegaLength_pi_finset_compl_bot {E : Type*} [Finite E]
    {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    (J : Finset E) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R ↥(Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule R M))) W =
      J.card * omegaLength R M W := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let eIdx : {e : E // e ∉ (J : Set E)ᶜ} ≃ J :=
    ⟨fun ⟨e, he⟩ ↦ ⟨e, by simpa using he⟩,
     fun ⟨e, he⟩ ↦ ⟨e, by simpa using he⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eLin := (piComplBotLinearEquiv (R := R) E (J : Set E)ᶜ).trans
    (LinearEquiv.piCongrLeft R (fun _ : J ↦ M) eIdx)
  rw [omegaLength_eq_of_linearEquiv eLin W, omegaLength_pi_const, Fintype.card_coe]

/-- `\Omega`-composition length of `Submodule.pi I (fun _ ↦ ⊥)` for `I : Set E`. -/
theorem omegaLength_pi_bot {E : Type*} [Finite E]
    {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    (I : Set E) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R ↥(Submodule.pi I (fun _ ↦ (⊥ : Submodule R M))) W =
      Nat.card {e : E // e ∉ I} * omegaLength R M W := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [omegaLength_eq_of_linearEquiv (piComplBotLinearEquiv (R := R) E I) W,
    omegaLength_pi_const, Nat.card_eq_fintype_card]

/-- `\Omega`-composition length of a full product submodule `Submodule.pi Set.univ p`. -/
theorem omegaLength_pi_univ {E : Type*} [Fintype E]
    {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    (p : E → Submodule R M) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R ↥(Submodule.pi Set.univ p) W = ∑ e : E, omegaLength R ↥(p e) W := by
  rw [omegaLength_eq_of_linearEquiv (piUnivLinearEquiv (R := R) E p) W, omegaLength_pi]

/-- `\Omega`-composition length of the uniform power `Submodule.pi Set.univ (fun _ ↦ V)`:
`ρ_Ω(V^E) = Fintype.card E * ρ_Ω(V)`. -/
theorem omegaLength_pi_univ_const {E : Type*} [Fintype E]
    {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    (V : Submodule R M) {ι : Type w} (W : ι → Type w')
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    omegaLength R ↥(Submodule.pi Set.univ (fun _ : E ↦ V)) W =
      Fintype.card E * omegaLength R V W := by
  exact (omegaLength_pi_univ (M := M) (fun _ : E ↦ V) W).trans (by simp)

end Products

end Module

end PaperLib


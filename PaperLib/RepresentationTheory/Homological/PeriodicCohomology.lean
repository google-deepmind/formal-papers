/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Rep.Trivial

import Mathlib.GroupTheory.Commutator.Finite
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees

/-!
# Periodic Cohomology of Finite Groups and Period-Two Cyclicity

This module formalizes cohomological periodicity for finite groups
(`Rep.HasPeriodicTrivialTateCohomology`, `Rep.HasPeriodicProjectiveResolution`, and
`Rep.HasCyclicTateCohomologyAt`), establishes dimension shifting along finite projective chains
`0 → A → P_{n-1} → ⋯ → P_0 → B → 0` over `ℤ[G]`, proves the implication chain from a periodic
projective resolution of length `n` to `n`-periodic Tate cohomology and cyclic degree-`n` and
degree-`(-n)` cohomology `ℤ / |G|`, and proves the period-two cyclicity theorem: every finite
group of cohomological period `2` is cyclic. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `Rep.ProjectiveChain`, `Rep.ProjectiveChain.ofTwoShortExact`,
  `Rep.ProjectiveChain.ofFourTermExact`, `Rep.PeriodicProjectiveSequence`:
  finite exact chains `0 → A → P_{n-1} → ⋯ → P_0 → B → 0` with `ℤ[G]`-projective middle terms
  and periodic projective sequences for a representation `A`.
* `Rep.ProjectiveChain.tateCohomologyIso`:
  iterated Tate connecting isomorphism `tateCohomology B k ≅ tateCohomology A (k + n)`.
* `Rep.HasPeriodicProjectiveResolution`, `Rep.HasPeriodicTrivialTateCohomology`,
  `Rep.HasCyclicTateCohomologyAt`:
  three characterizations `C₂(n)`, `C₁(n)`, and `C₃(n)` of cohomological period `n > 0`.

## Main results

* `Rep.isZero_tateCohomology_of_projective`: Tate cohomology of a `ℤ[G]`-projective
  representation vanishes in every integer degree.
* `Rep.HasPeriodicProjectiveResolution.hasPeriodicTrivialTateCohomology`,
  `Rep.HasPeriodicTrivialTateCohomology.nonempty_linearEquiv_mul_add`,
  `Rep.HasPeriodicTrivialTateCohomology.hasCyclicTateCohomologyAt`,
  `Rep.HasPeriodicTrivialTateCohomology.nonempty_tateCohomology_neg_linearEquiv_zmod_card`,
  `Rep.HasPeriodicTrivialTateCohomology.nonempty_groupHomology_pred_linearEquiv_zmod_card`:
  periodicity transfer from projective chains to all integer shifts `a * n + k`, `Ĥ^n(G; ℤ)`,
  `Ĥ^{-n}(G; ℤ)`, and `H_{n-1}(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)` for `2 ≤ n`.
* `Rep.isCyclic_of_abelianization_addEquiv_zmod_card`,
  `Rep.isCyclic_of_hasPeriodicTrivialTateCohomology_two`,
  `Rep.isCyclic_of_hasPeriodicProjectiveResolution_two`,
  `Rep.isCyclic_of_hasCyclicTateCohomologyAt_two`:
  period-two cyclicity theorems for finite groups (`IsCyclic G`).

## References

* R. G. Swan, *Periodic Resolutions for Finite Groups*, Ann. of Math. **72** (1960), 267–291,
  doi:10.2307/1970135.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, Princeton, NJ,
  1956, MR77480.
* L. Evens, *The Cohomology of Groups*, Oxford University Press, Oxford, 1991,
  ISBN 978-0-19-853580-5, doi:10.1093/oso/9780198535805.001.0001.
* A. Ádem and R. J. Milgram, *Cohomology of Finite Groups*, Springer, Berlin, 1994,
  doi:10.1007/978-3-662-06282-1.
* Wajid Mannan, *Periodic cohomology*, arXiv:2401.03355 (2024) (source licensed under CC BY 4.0).

## Tags

group cohomology, Tate cohomology, periodic cohomology, projective resolution, cyclic group
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep TauCeti.TateCohomology

namespace Rep

/-! ### Finite Projective Chains and Dimension Shifting -/

section ProjectiveChains

/-- A finite exact sequence `0 → A → P_{n-1} → ⋯ → P_0 → B → 0` of length `n ≥ 1` of integral
`G`-representations whose intermediate terms `P_i` are projective over `MonoidAlgebra ℤ G`. -/
inductive ProjectiveChain {G : Type u} [Group G] (A : Rep.{u} ℤ G) :
    Rep.{u} ℤ G → ℕ → Type (u + 1)
  | one {B : Rep.{u} ℤ G} (P : Rep.{u} ℤ G)
      [Module.Projective (MonoidAlgebra ℤ G) P.ρ.asModule]
      (S : ShortComplex (Rep.{u} ℤ G)) (hX₁ : S.X₁ = A) (hX₂ : S.X₂ = P) (hX₃ : S.X₃ = B)
      (hS : S.ShortExact) : ProjectiveChain A B 1
  | succ {B : Rep.{u} ℤ G} {n : ℕ} (P : Rep.{u} ℤ G)
      [Module.Projective (MonoidAlgebra ℤ G) P.ρ.asModule]
      (K : Rep.{u} ℤ G) (S : ShortComplex (Rep.{u} ℤ G)) (hX₁ : S.X₁ = K) (hX₂ : S.X₂ = P)
      (hX₃ : S.X₃ = B) (hS : S.ShortExact) (tail : ProjectiveChain A K n) :
      ProjectiveChain A B (n + 1)

/-- Construct a `ProjectiveChain A B 2` from two spliced short exact sequences
`0 → A → P₁ → K → 0` and `0 → K → P₀ → B → 0` with `P₁` and `P₀` projective over `ℤ[G]`. -/
@[expose] def ProjectiveChain.ofTwoShortExact {G : Type u} [Group G] {A B K P₁ P₀ : Rep.{u} ℤ G}
    [Module.Projective (MonoidAlgebra ℤ G) P₁.ρ.asModule]
    [Module.Projective (MonoidAlgebra ℤ G) P₀.ρ.asModule]
    (S₁ S₂ : ShortComplex (Rep.{u} ℤ G))
    (h₁₁ : S₁.X₁ = A) (h₁₂ : S₁.X₂ = P₁) (h₁₃ : S₁.X₃ = K) (hS₁ : S₁.ShortExact)
    (h₂₁ : S₂.X₁ = K) (h₂₂ : S₂.X₂ = P₀) (h₂₃ : S₂.X₃ = B) (hS₂ : S₂.ShortExact) :
    ProjectiveChain A B 2 :=
  ProjectiveChain.succ P₀ K S₂ h₂₁ h₂₂ h₂₃ hS₂
    (ProjectiveChain.one P₁ S₁ h₁₁ h₁₂ h₁₃ hS₁)

/-- Construct a `ProjectiveChain A B 2` from a four-term exact sequence
`0 → A → P₁ → P₀ → B → 0` with `P₁` and `P₀` projective over `ℤ[G]`. -/
@[expose] def ProjectiveChain.ofFourTermExact {G : Type u} [Group G] {A B P₁ P₀ : Rep.{u} ℤ G}
    [Module.Projective (MonoidAlgebra ℤ G) P₁.ρ.asModule]
    [Module.Projective (MonoidAlgebra ℤ G) P₀.ρ.asModule]
    (ι : A ⟶ P₁) (d : P₁ ⟶ P₀) (π : P₀ ⟶ B)
    (hιd : ι ≫ d = 0) (hdπ : d ≫ π = 0)
    (hι : Mono ι) (hd : (ShortComplex.mk ι d hιd).Exact)
    (hπ : (ShortComplex.mk d π hdπ).Exact) (hπ_epi : Epi π) :
    ProjectiveChain A B 2 := by
  let d' : P₁ ⟶ kernel π := kernel.lift π d hdπ
  have hιd' : ι ≫ d' = 0 := by
    rw [← cancel_mono (kernel.ι π), Category.assoc, kernel.lift_ι, hιd, zero_comp]
  have hd'_epi : Epi d' := (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk d π hdπ)).mp hπ
  let φ : ShortComplex.mk ι d' hιd' ⟶ ShortComplex.mk ι d hιd :=
    { τ₁ := 𝟙 A, τ₂ := 𝟙 P₁, τ₃ := kernel.ι π }
  have hS₁_exact : (ShortComplex.mk ι d' hιd').Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hd
  have hS₁ : (ShortComplex.mk ι d' hιd').ShortExact :=
    { exact := hS₁_exact, mono_f := hι, epi_g := hd'_epi }
  have : Module.Projective (MonoidAlgebra ℤ G) (ShortComplex.kernelSequence π).X₂.ρ.asModule :=
    inferInstanceAs (Module.Projective (MonoidAlgebra ℤ G) P₀.ρ.asModule)
  exact ProjectiveChain.ofTwoShortExact (ShortComplex.mk ι d' hιd') (ShortComplex.kernelSequence π)
    rfl rfl rfl hS₁ rfl rfl rfl (TauCeti.kernelSequence_shortExact π)

/-- Tate cohomology of a `ℤ[G]`-projective representation vanishes in every integer degree. -/
theorem isZero_tateCohomology_of_projective {G : Type} [Group G] [Fintype G]
    (P : Rep.{0} ℤ G) [Module.Projective (MonoidAlgebra ℤ G) P.ρ.asModule] (k : ℤ) :
    IsZero (tateCohomology P k) := by
  have : Projective P := by
    rwa [← equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective]
  have h := (Retract.mk _ _ (Projective.factorThru_comp (𝟙 P) (indBotCounit P))).map
    (tateCohomologyFunctor k)
  have h₀ : IsZero (tateCohomology (indBot ℤ G P.V) k) := isZero_indBot P.V k
  exact (IsZero.iff_id_eq_zero _).2
    (h.retract.symm.trans (by rw [h₀.eq_zero_of_tgt h.i, zero_comp]))

/-- **Iterated dimension shifting along a projective chain**: an exact sequence
`0 → A → P_{n-1} → ⋯ → P_0 → B → 0` with `ℤ[G]`-projective middle terms induces a canonical
isomorphism `Ĥ^k(G; B) ≅ Ĥ^{k+n}(G; A)` for every integer `k`. -/
@[expose] def ProjectiveChain.tateCohomologyIso {G : Type} [Group G] [Fintype G]
    {A B : Rep.{0} ℤ G} {n : ℕ} (c : ProjectiveChain A B n) (k : ℤ) :
    tateCohomology B k ≅ tateCohomology A (k + n) := by
  induction c generalizing k with
  | one P S hX₁ hX₂ hX₃ hS =>
    subst hX₁ hX₂ hX₃
    have hδ := (_root_.TateCohomology.map_tateComplexFunctor_shortExact hS).δIso k (k + 1) rfl
      (isZero_tateCohomology_of_projective S.X₂ k)
      (isZero_tateCohomology_of_projective S.X₂ (k + 1))
    exact hδ.trans (eqToIso (by push_cast; rfl))
  | succ P K S hX₁ hX₂ hX₃ hS tail ih =>
    subst hX₁ hX₂ hX₃
    have hδ := (_root_.TateCohomology.map_tateComplexFunctor_shortExact hS).δIso k (k + 1) rfl
      (isZero_tateCohomology_of_projective S.X₂ k)
      (isZero_tateCohomology_of_projective S.X₂ (k + 1))
    exact hδ.trans ((ih (k + 1)).trans (eqToIso (by push_cast; ring_nf)))

end ProjectiveChains

/-! ### Characterizations of Cohomological Periodicity -/

section Periodicity

/-- A periodic projective sequence of length `n` for `A : Rep.{u} ℤ G` is a finite exact sequence
`0 → A → P_{n-1} → ⋯ → P_0 → A → 0` with `ℤ[G]`-projective intermediate terms `P_i`. -/
abbrev PeriodicProjectiveSequence {G : Type u} [Group G] (A : Rep.{u} ℤ G) (n : ℕ) :
    Type (u + 1) :=
  ProjectiveChain A A n

variable (G : Type) [Group G]

/-- Condition `C_2(n)`: `0 < n` and there exists an exact sequence
`0 → ℤ → P_{n-1} → ⋯ → P_0 → ℤ → 0` of length `n` with `ℤ[G]`-projective terms `P_i`. -/
@[expose] def HasPeriodicProjectiveResolution (n : ℕ) : Prop :=
  0 < n ∧ Nonempty (PeriodicProjectiveSequence (Rep.trivial ℤ G ℤ) n)

/-- Definitional unfolding of `HasPeriodicProjectiveResolution`. -/
theorem hasPeriodicProjectiveResolution_def (n : ℕ) :
    HasPeriodicProjectiveResolution G n =
      (0 < n ∧ Nonempty (PeriodicProjectiveSequence (Rep.trivial ℤ G ℤ) n)) :=
  rfl

/-- Logical characterization of `HasPeriodicProjectiveResolution`. -/
theorem hasPeriodicProjectiveResolution_iff {n : ℕ} :
    HasPeriodicProjectiveResolution G n ↔
      0 < n ∧ Nonempty (PeriodicProjectiveSequence (Rep.trivial ℤ G ℤ) n) :=
  Iff.rfl

/-- Condition `C_1(n)` (integral coefficients): `0 < n` and Tate cohomology with trivial integral
coefficients satisfies `Ĥ^{k+n}(G; ℤ) ≃ₗ[ℤ] Ĥ^k(G; ℤ)` for every integer `k`. -/
@[expose] def HasPeriodicTrivialTateCohomology [Fintype G] (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℤ,
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (k + n) ≃ₗ[ℤ]
      tateCohomology (Rep.trivial ℤ G ℤ) k)

/-- Definitional unfolding of `HasPeriodicTrivialTateCohomology`. -/
theorem hasPeriodicTrivialTateCohomology_def [Fintype G] (n : ℕ) :
    HasPeriodicTrivialTateCohomology G n =
      (0 < n ∧ ∀ k : ℤ,
        Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (k + n) ≃ₗ[ℤ]
          tateCohomology (Rep.trivial ℤ G ℤ) k)) :=
  rfl

/-- Logical characterization of `HasPeriodicTrivialTateCohomology`. -/
theorem hasPeriodicTrivialTateCohomology_iff [Fintype G] {n : ℕ} :
    HasPeriodicTrivialTateCohomology G n ↔
      0 < n ∧ ∀ k : ℤ,
        Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (k + n) ≃ₗ[ℤ]
          tateCohomology (Rep.trivial ℤ G ℤ) k) :=
  Iff.rfl

/-- Condition `C_3(n)`: `0 < n` and `Ĥ^n(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
@[expose] def HasCyclicTateCohomologyAt [Fintype G] (n : ℕ) : Prop :=
  0 < n ∧ Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) n ≃ₗ[ℤ] ZMod (Nat.card G))

/-- Definitional unfolding of `HasCyclicTateCohomologyAt`. -/
theorem hasCyclicTateCohomologyAt_def [Fintype G] (n : ℕ) :
    HasCyclicTateCohomologyAt G n =
      (0 < n ∧ Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) n ≃ₗ[ℤ] ZMod (Nat.card G))) :=
  rfl

/-- Logical characterization of `HasCyclicTateCohomologyAt`. -/
theorem hasCyclicTateCohomologyAt_iff [Fintype G] {n : ℕ} :
    HasCyclicTateCohomologyAt G n ↔
      0 < n ∧ Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) n ≃ₗ[ℤ] ZMod (Nat.card G)) :=
  Iff.rfl

variable {G}

/-- `C_2(n) → C_1(n)`: a periodic projective resolution of length `n` implies `n`-periodicity of
integral Tate cohomology in all degrees. -/
theorem HasPeriodicProjectiveResolution.hasPeriodicTrivialTateCohomology [Fintype G] {n : ℕ}
    (h : HasPeriodicProjectiveResolution G n) :
    HasPeriodicTrivialTateCohomology G n := by
  obtain ⟨hn, ⟨c⟩⟩ := h
  exact ⟨hn, fun k ↦ ⟨(c.tateCohomologyIso k).symm.toLinearEquiv⟩⟩

/-- Iterated periodicity from `HasPeriodicTrivialTateCohomology`: for all `a, b, k : ℤ`,
`Ĥ^{a n + k}(G; ℤ) ≃ₗ[ℤ] Ĥ^{b n + k}(G; ℤ)`. -/
theorem HasPeriodicTrivialTateCohomology.nonempty_linearEquiv_mul_add [Fintype G] {n : ℕ}
    (h : HasPeriodicTrivialTateCohomology G n) (a b k : ℤ) :
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (a * n + k) ≃ₗ[ℤ]
      tateCohomology (Rep.trivial ℤ G ℤ) (b * n + k)) := by
  -- Step 1: Shift by nonnegative multiples `m * n` via induction on `m : ℕ`.
  have hstep : ∀ (m : ℕ) (r : ℤ),
      Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (r + m * (n : ℤ)) ≃ₗ[ℤ]
        tateCohomology (Rep.trivial ℤ G ℤ) r) := by
    intro m
    induction m with
    | zero =>
      intro r
      exact ⟨(eqToIso (by simp)).toLinearEquiv⟩
    | succ m ih =>
      intro r
      obtain ⟨e₁⟩ := h.2 (r + m * (n : ℤ))
      obtain ⟨e₂⟩ := ih r
      have heq : r + ((m + 1 : ℕ) : ℤ) * (n : ℤ) = (r + m * (n : ℤ)) + (n : ℤ) := by
        push_cast; ring
      exact ⟨(eqToIso (congrArg (tateCohomology (Rep.trivial ℤ G ℤ)) heq)).toLinearEquiv.trans
        (e₁.trans e₂)⟩
  -- Step 2: Extend to arbitrary integer shifts `d : ℤ` via `Int.natAbs_eq`.
  have hbase : ∀ (d : ℤ) (r : ℤ),
      Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (r + d * (n : ℤ)) ≃ₗ[ℤ]
        tateCohomology (Rep.trivial ℤ G ℤ) r) := by
    intro d r
    rcases Int.natAbs_eq d with hd | hd
    · rw [hd]
      exact hstep d.natAbs r
    · rw [hd]
      obtain ⟨e⟩ := hstep d.natAbs (r + -(d.natAbs : ℤ) * (n : ℤ))
      have heq : (r + -(d.natAbs : ℤ) * (n : ℤ)) + (d.natAbs : ℤ) * (n : ℤ) = r := by ring
      have hIso := (eqToIso (congrArg (tateCohomology (Rep.trivial ℤ G ℤ)) heq)).toLinearEquiv
      exact ⟨e.symm.trans hIso⟩
  -- Step 3: Compare both `a * n + k` and `b * n + k` against degree `k`.
  obtain ⟨ea⟩ := hbase a k
  obtain ⟨eb⟩ := hbase b k
  exact ⟨(eqToIso (by ring_nf)).toLinearEquiv.trans (ea.trans (eb.symm.trans
    (eqToIso (by ring_nf)).toLinearEquiv))⟩

/-- `C_1(n) → C_3(n)`: `n`-periodicity of Tate cohomology implies `Ĥ^n(G; ℤ) ≃ₗ[ℤ] ZMod |G|`. -/
theorem HasPeriodicTrivialTateCohomology.hasCyclicTateCohomologyAt [Fintype G] {n : ℕ}
    (h : HasPeriodicTrivialTateCohomology G n) :
    HasCyclicTateCohomologyAt G n := by
  obtain ⟨e₀⟩ := h.2 0
  have heq : (0 : ℤ) + (n : ℤ) = (n : ℤ) := zero_add _
  have hIso := (eqToIso (congrArg (tateCohomology (Rep.trivial ℤ G ℤ)) heq.symm)).toLinearEquiv
  exact ⟨h.1, ⟨hIso.trans (e₀.trans (H0LinearEquivTrivialIntZModCard G))⟩⟩

/-- Under `C_1(n)`, degree-`(-n)` Tate cohomology satisfies `Ĥ^{-n}(G; ℤ) ≃ₗ[ℤ] ZMod |G|`. -/
theorem HasPeriodicTrivialTateCohomology.nonempty_tateCohomology_neg_linearEquiv_zmod_card
    [Fintype G] {n : ℕ} (h : HasPeriodicTrivialTateCohomology G n) :
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (-(n : ℤ)) ≃ₗ[ℤ] ZMod (Nat.card G)) := by
  obtain ⟨e⟩ := h.2 (-(n : ℤ))
  have heq : -(n : ℤ) + (n : ℤ) = 0 := neg_add_cancel _
  have hIso := (eqToIso (congrArg (tateCohomology (Rep.trivial ℤ G ℤ)) heq)).toLinearEquiv
  exact ⟨e.symm.trans (hIso.trans (H0LinearEquivTrivialIntZModCard G))⟩

/-- Under `C_1(n)` with `2 ≤ n`, group homology in degree `n - 1` satisfies
`H_{n-1}(G; ℤ) ≃ₗ[ℤ] ZMod |G|`. -/
theorem HasPeriodicTrivialTateCohomology.nonempty_groupHomology_pred_linearEquiv_zmod_card
    [Fintype G] {n : ℕ} (h : HasPeriodicTrivialTateCohomology G n) (hn2 : 2 ≤ n) :
    Nonempty (groupHomology (Rep.trivial ℤ G ℤ) (n - 1) ≃ₗ[ℤ] ZMod (Nat.card G)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hneg : -((m + 1 : ℕ) : ℤ) = -((m : ℤ) + 1) := by push_cast; ring
  have hIso : groupHomology (Rep.trivial ℤ G ℤ) m ≅
      tateCohomology (Rep.trivial ℤ G ℤ) (-((m + 1 : ℕ) : ℤ)) :=
    ((_root_.TateCohomology.isoGroupHomology (-((m + 1 : ℕ) : ℤ)) m hneg).app
      (Rep.trivial ℤ G ℤ)).symm
  obtain ⟨eTate⟩ := h.nonempty_tateCohomology_neg_linearEquiv_zmod_card
  exact ⟨hIso.toLinearEquiv.trans eTate⟩

end Periodicity

/-! ### Period-Two Cyclicity Theorems -/

section PeriodTwoCyclic

/-- **Abelianization cardinality criterion**: if a finite group `G` satisfies
`Additive (Abelianization G) ≃+ ZMod (Nat.card G)`, then `G` is cyclic. -/
theorem isCyclic_of_abelianization_addEquiv_zmod_card {G : Type u} [Group G] [Finite G]
    (e : Additive (Group.Abelianization G) ≃+ ZMod (Nat.card G)) :
    IsCyclic G := by
  have : Fintype G := Fintype.ofFinite G
  -- Step 1: Deduce `|Abelianization G| = |G|`, forcing `commutator G = ⊥` by Lagrange's theorem.
  have hcard_ab : Nat.card (Group.Abelianization G) = Nat.card G := by
    have h1 : Nat.card (Group.Abelianization G) = Nat.card (Additive (Group.Abelianization G)) :=
      Nat.card_congr Additive.ofMul
    rw [h1, Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hlag := Subgroup.card_mul_index (commutator G)
  have hcomm_card : Nat.card (commutator G) = 1 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    change Nat.card (commutator G) * Nat.card (Group.Abelianization G) = Nat.card G at hlag
    rw [hcard_ab] at hlag
    nlinarith
  have hcomm_bot : commutator G = ⊥ := Subgroup.card_eq_one.mp hcomm_card
  -- Step 2: Identify `G ≃* Abelianization G ≃* Multiplicative (ZMod |G|)` and conclude cyclicity.
  have hsurj : Function.Surjective (Group.Abelianization.of (G := G)) :=
    QuotientGroup.mk'_surjective _
  have hinj : Function.Injective (Group.Abelianization.of (G := G)) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    exact (QuotientGroup.ker_mk' _).trans hcomm_bot
  let eAb : G ≃* Group.Abelianization G :=
    MulEquiv.ofBijective Group.Abelianization.of ⟨hinj, hsurj⟩
  let eZMod : G ≃* Multiplicative (ZMod (Nat.card G)) :=
    eAb.trans (AddEquiv.toMultiplicative e)
  exact isCyclic_of_surjective eZMod.symm.toMonoidHom eZMod.symm.surjective

/-- **Period-two cyclicity from `C_1(2)`**: if a finite group `G` satisfies
`Ĥ^{k+2}(G; ℤ) ≃ₗ[ℤ] Ĥ^k(G; ℤ)` for all `k : ℤ`, then `G` is cyclic. -/
theorem isCyclic_of_hasPeriodicTrivialTateCohomology_two {G : Type} [Group G] [Fintype G]
    (h : HasPeriodicTrivialTateCohomology G 2) :
    IsCyclic G := by
  obtain ⟨eNeg⟩ := h.nonempty_tateCohomology_neg_linearEquiv_zmod_card
  exact isCyclic_of_abelianization_addEquiv_zmod_card
    (HNegTwoAddEquivAbelianization.symm.trans eNeg.toAddEquiv)

/-- **Period-two cyclicity from `C_2(2)`**: if a finite group `G` admits an exact sequence
`0 → ℤ → P₁ → P₀ → ℤ → 0` with `P₁, P₀` projective over `ℤ[G]`, then `G` is cyclic. -/
theorem isCyclic_of_hasPeriodicProjectiveResolution_two {G : Type} [Group G] [Finite G]
    (h : HasPeriodicProjectiveResolution G 2) :
    IsCyclic G := by
  have : Fintype G := Fintype.ofFinite G
  exact isCyclic_of_hasPeriodicTrivialTateCohomology_two h.hasPeriodicTrivialTateCohomology

private def zmodBaseChar (N : ℕ) [NeZero N] : ZMod N →+ AddCircle (1 : ℚ) :=
  let base : AddCircle (1 : ℚ) := (((1 : ℚ) / (N : ℚ)) : AddCircle (1 : ℚ))
  ZMod.lift N
    ⟨{ toFun := fun n : ℤ ↦ n • base
       map_zero' := zero_zsmul base
       map_add' := fun m n ↦ add_zsmul base m n }, by
      change (N : ℤ) • (((1 : ℚ) / (N : ℚ)) : AddCircle (1 : ℚ)) = 0
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      push_cast
      rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))]
      exact (QuotientAddGroup.eq_zero_iff 1).mpr (AddSubgroup.mem_zmultiples 1)⟩

private def zmodToCharacterModule (N : ℕ) [NeZero N] :
    ZMod N →+ CharacterModule (ZMod N) where
  toFun a := a.val • zmodBaseChar N
  map_zero' := by
    change (0 : ZMod N).val • zmodBaseChar N = 0
    rw [ZMod.val_zero, zero_nsmul]
  map_add' a b := by
    have hN : N • zmodBaseChar N = 0 := by
      ext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      change (N • zmodBaseChar N) (k : ZMod N) = 0
      rw [AddMonoidHom.smul_apply, ← map_nsmul, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
        mul_comm (N : ℤ) k, zmodBaseChar, ZMod.lift_coe]
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [mul_smul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      push_cast
      rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)),
        (QuotientAddGroup.eq_zero_iff 1).mpr (AddSubgroup.mem_zmultiples 1), smul_zero]
    have hmod : (a.val + b.val) % N + N * ((a.val + b.val) / N) = a.val + b.val :=
      Nat.mod_add_div (a.val + b.val) N
    have hsmul : ((a.val + b.val) % N + N * ((a.val + b.val) / N)) • zmodBaseChar N =
        (a.val + b.val) • zmodBaseChar N := congrArg (· • zmodBaseChar N) hmod
    rw [add_nsmul, mul_nsmul, hN, smul_zero, add_zero, add_nsmul] at hsmul
    change ((a + b).val • zmodBaseChar N) = a.val • zmodBaseChar N + b.val • zmodBaseChar N
    rw [ZMod.val_add]
    exact hsmul

private def zmodAddEquivCharacterModule (N : ℕ) [NeZero N] :
    ZMod N ≃+ CharacterModule (ZMod N) := by
  refine AddEquiv.ofBijective (zmodToCharacterModule N)
    ((Nat.bijective_iff_injective_and_card (zmodToCharacterModule N)).mpr ⟨?_, ?_⟩)
  · intro a b hab
    have h1 := DFunLike.congr_fun hab ((1 : ℤ) : ZMod N)
    change (a.val • zmodBaseChar N) ((1 : ℤ) : ZMod N) =
      (b.val • zmodBaseChar N) ((1 : ℤ) : ZMod N) at h1
    simp only [AddMonoidHom.smul_apply, zmodBaseChar, ZMod.lift_coe, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, one_zsmul] at h1
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      mul_one_div, mul_one_div, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hk' : (a.val : ℚ) - (b.val : ℚ) = (k : ℚ) * (N : ℚ) := by
      rw [← sub_div, zsmul_eq_mul, mul_one, eq_div_iff hN0] at hk
      linarith
    have hkInt : (a.val : ℤ) - (b.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hk'
    have hmod : a.val % N = b.val % N := Int.ofNat_inj.mp (by
      rw [Int.natCast_emod, Int.natCast_emod]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd ⟨k, hkInt.trans (mul_comm k (N : ℤ))⟩))
    rw [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
    exact ZMod.val_injective N hmod
  · exact (TauCeti.natCard_characterModule (ZMod N)).symm

private def addEquivDoubleCharacterModule (M : Type*) [AddCommGroup M] [Finite M] :
    M ≃+ CharacterModule (CharacterModule M) := by
  have : Finite (CharacterModule M) := inferInstance
  have : Finite (CharacterModule (CharacterModule M)) := inferInstance
  let evalHom : M →+ CharacterModule (CharacterModule M) :=
    AddMonoidHom.eval (M := M) (N := AddCircle (1 : ℚ))
  refine AddEquiv.ofBijective evalHom
    ((Nat.bijective_iff_injective_and_card evalHom).mpr
      ⟨TauCeti.CharacterModule.eval_injective M, ?_⟩)
  calc Nat.card M
      = Nat.card (CharacterModule M) := (TauCeti.natCard_characterModule M).symm
    _ = Nat.card (CharacterModule (CharacterModule M)) :=
        (TauCeti.natCard_characterModule (CharacterModule M)).symm

private theorem isZero_tateCohomology_trivial_rat (G : Type) [Group G] [Fintype G] (n : ℤ) :
    IsZero (tateCohomology (Rep.trivial ℤ G ℚ) n) := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  have hx := TauCeti.TateCohomology.natCard_nsmul_eq_zero x
  have hG0 : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (@Nat.card_pos G _).ne'
  have hbij := TauCeti.TateCohomology.smul_bijective (Nat.card G : ℤ) (Rep.trivial ℤ G ℚ)
    ⟨fun (a b : ℚ) hab ↦ by
      simp only [zsmul_eq_mul, Int.cast_natCast] at hab
      exact mul_left_cancel₀ hG0 hab,
     fun (b : ℚ) ↦ ⟨b / (Nat.card G : ℚ), by
      simp only [zsmul_eq_mul, Int.cast_natCast]
      exact mul_div_cancel₀ b hG0⟩⟩ n
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  refine hbij.1 ?_
  dsimp only
  rw [smul_zero]
  exact_mod_cast hx

private def additiveAbelianizationCharacterEquiv (G : Type*) [Group G] :
    (Additive G →+ AddCircle (1 : ℚ)) ≃+ CharacterModule (Additive (Group.Abelianization G)) where
  toFun f := (Group.Abelianization.lift (AddMonoidHom.toMultiplicative f)).toAdditive
  invFun χ := (AddMonoidHom.toMultiplicative.symm χ.toMultiplicative).comp
    (AddMonoidHom.ofClass Group.Abelianization.of.toAdditive)
  left_inv f := by ext g; rfl
  right_inv χ := by
    ext x
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    rfl
  map_add' f₁ f₂ := by
    ext x
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    rfl

private def characterModuleCongr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    CharacterModule M ≃+ CharacterModule N where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun g := g.comp e.toAddMonoidHom
  left_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  right_inv g := by ext x; exact congrArg g (e.apply_symm_apply x)
  map_add' _ _ := rfl

/-- **Period-two cyclicity from `C_3(2)`**: if a finite group `G` satisfies
`Ĥ^2(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`, then `G` is cyclic. -/
theorem isCyclic_of_hasCyclicTateCohomologyAt_two {G : Type} [Group G] [Fintype G]
    (h : HasCyclicTateCohomologyAt G 2) :
    IsCyclic G := by
  obtain ⟨_, ⟨eH2⟩⟩ := h
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  -- Step 1: Identify `H^1(G; ℚ/ℤ) ≅ Ĥ^1(G; ℚ/ℤ) ≅ Ĥ^2(G; ℤ) ≃+ ZMod |G|` via `Ĥ^*(G; ℚ) = 0`.
  have hδIso : tateCohomology (Rep.trivial ℤ G (AddCircle (1 : ℚ))) 1 ≅
      tateCohomology (Rep.trivial ℤ G ℤ) 2 :=
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact
      (Rep.ratAddCircleShortComplex_shortExact G)).δIso 1 2 rfl
      (isZero_tateCohomology_trivial_rat G 1) (isZero_tateCohomology_trivial_rat G 2)
  have hH1Iso : groupCohomology (Rep.trivial ℤ G (AddCircle (1 : ℚ))) 1 ≅
      tateCohomology (Rep.trivial ℤ G (AddCircle (1 : ℚ))) 1 :=
    ((_root_.TateCohomology.isoGroupCohomology 1).app
      (Rep.trivial ℤ G (AddCircle (1 : ℚ)))).symm
  -- Step 2: Transfer `H^1(G; ℚ/ℤ)` to `CharacterModule (Additive (Abelianization G))`.
  have hH1Char : groupCohomology (Rep.trivial ℤ G (AddCircle (1 : ℚ))) 1 ≃+
      CharacterModule (Additive (Group.Abelianization G)) :=
    ((groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial ℤ G (AddCircle (1 : ℚ)))).toLinearEquiv.toAddEquiv).trans
      (additiveAbelianizationCharacterEquiv G)
  have hCharEquiv : CharacterModule (Additive (Group.Abelianization G)) ≃+ ZMod (Nat.card G) :=
    hH1Char.symm.trans ((hH1Iso ≪≫ hδIso).toLinearEquiv.toAddEquiv.trans eH2.toAddEquiv)
  -- Step 3: Take Pontryagin duals to obtain `Additive (Abelianization G) ≃+ ZMod |G|`.
  have : Finite (Group.Abelianization G) := Quotient.finite _
  have : Finite (Additive (Group.Abelianization G)) :=
    Finite.of_equiv (Group.Abelianization G) Additive.ofMul
  have hAbZMod : Additive (Group.Abelianization G) ≃+ ZMod (Nat.card G) :=
    (addEquivDoubleCharacterModule (Additive (Group.Abelianization G))).trans
      ((characterModuleCongr hCharEquiv).trans (zmodAddEquivCharacterModule (Nat.card G)).symm)
  exact isCyclic_of_abelianization_addEquiv_zmod_card hAbZMod

end PeriodTwoCyclic

end Rep

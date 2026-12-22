/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.RingTheory.Noetherian.Defs
public import PaperLib.RingTheory.Groebner.Colex

/-!
# Cohen's Theorem for $S$-Ideals in Infinite-Variable Polynomial Rings

This module formalizes D. E. Cohen's equivariant basis theorem for infinite-variable polynomial
rings `MvPolynomial ℕ R` over a Noetherian commutative ring `R`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every ideal invariant under
strictly increasing variable renamings (an *$S$-ideal*, where $S$ is the monoid of strictly
increasing maps `ℕ ↪o ℕ`) is generated as an $S$-ideal by a finite set of polynomials.

## Main definitions

* `MvPolynomial.IsSIdeal`, `MvPolynomial.sIdealClosure`: $S$-ideals in `MvPolynomial ℕ R` and
  $S$-ideal closure of a subset.
* `MvPolynomial.IsMonotoneSIdeal`, `MvPolynomial.monotoneSIdealClosure`: monotone $S$-ideals
  (closed under all monotone renamings `ℕ →o ℕ`) and monotone $S$-ideal closure.
* `MvPolynomial.sDvd`: Higman--Cohen $S$-divisibility preorder on exponent vectors `ℕ →₀ ℕ`
  (`m₁.mapDomain σ ≤ m₂` for some `σ : ℕ ↪o ℕ`).

## Main results

* `MvPolynomial.isSIdeal_bot`, `MvPolynomial.isSIdeal_top`, `MvPolynomial.IsSIdeal.inf`,
  `MvPolynomial.IsSIdeal.sup`, `MvPolynomial.IsSIdeal.iInf`, `MvPolynomial.IsSIdeal.iSup`,
  `MvPolynomial.IsSIdeal.sInf`, `MvPolynomial.IsSIdeal.sSup`,
  `MvPolynomial.isSIdeal_sIdealClosure`, `MvPolynomial.sIdealClosure_le_iff`: lattice closure and
  Galois adjunction for $S$-ideals (and their `IsMonotoneSIdeal` / `monotoneSIdealClosure`
  counterparts).
* `MvPolynomial.colex_degree_rename_orderEmbedding`,
  `MvPolynomial.colex_leadingCoeff_rename_orderEmbedding`,
  `MvPolynomial.colex_leadingTerm_rename_orderEmbedding`: compatibility of
  `PaperLib.MonomialOrder.colex` leading data with order embeddings.
* `MvPolynomial.partiallyWellOrderedOn_sDvd`, `MvPolynomial.wellQuasiOrdered_sDvd`: `sDvd` is a
  well-quasi-order on `ℕ →₀ ℕ`, proved via Higman's lemma on `(ℕ, ≤)`.
* `MvPolynomial.exists_finset_sIdealClosure_eq`, `MvPolynomial.sIdeal_noetherian`,
  `MvPolynomial.wellFoundedGT_sIdeal`, `MvPolynomial.not_exists_strictMono_sIdeal`,
  `MvPolynomial.exists_finset_monotoneSIdealClosure_eq`,
  `MvPolynomial.isMonotoneSIdeal_noetherian`: Cohen's finite $S$-basis theorem, ascending chain
  condition, and well-foundedness for $S$-ideals and monotone $S$-ideals.
* `MvPolynomial.sIdealClosure_singleton_X_zero`,
  `MvPolynomial.not_isSIdeal_span_X_zero_of_nontrivial`,
  `MvPolynomial.not_isMonotoneSIdeal_sIdealClosure_witness`: separation witnesses showing finitely
  $S$-generated ideals need not be finitely generated as ordinary ideals, ordinary principal ideals
  need not be $S$-ideals, and $S$-ideals need not be monotone $S$-ideals.

## References

* D. E. Cohen, *On the laws of a metabelian variety*, J. Algebra **5** (1967), 267--273,
  `doi:10.1016/0021-8693(67)90039-7`.
* D. E. Cohen, *Closure relations, Buchberger's algorithm, and polynomials in infinitely many
  variables*, in *Computation Theory and Logic*, Lecture Notes in Comput. Sci. **270**,
  Springer, 1987, pp. 78--87, `doi:10.1007/3-540-18170-9_156`.
* M. Aschenbrenner and C. J. Hillar, *Finite generation of symmetric ideals*, Trans. Amer. Math.
  Soc. **359** (2007), 5171--5192, `doi:10.1090/s0002-9947-07-04116-5`.
* D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics **150**, Springer, 1995,
  `doi:10.1007/978-1-4612-5350-1`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9781139171762`.
* Allan Berele, Peter Danchev, Bridget Eileen Tenner, *Two-Term Polynomial Identities*,
  arXiv:2407.09666 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped MonomialOrder

namespace MvPolynomial

/-! ### 1. $S$-ideals, monotone $S$-ideals, and lattice closure -/

section SIdeal

variable {R : Type u} [CommSemiring R]

/-- An ideal `I` of `MvPolynomial ℕ R` is an *$S$-ideal* if it is closed under variable renaming
along every strictly increasing map `σ : ℕ ↪o ℕ`. -/
def IsSIdeal (I : Ideal (MvPolynomial ℕ R)) : Prop :=
  ∀ (σ : ℕ ↪o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I

/-- Definitional equality for `IsSIdeal`. -/
theorem isSIdeal_def {I : Ideal (MvPolynomial ℕ R)} :
    IsSIdeal I = ∀ (σ : ℕ ↪o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I := by
  rfl

/-- Characterization of `IsSIdeal`. -/
theorem isSIdeal_iff {I : Ideal (MvPolynomial ℕ R)} :
    IsSIdeal I ↔ ∀ (σ : ℕ ↪o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I := by
  rfl

/-- An $S$-ideal is closed under renaming along every `σ : ℕ ↪o ℕ`. -/
theorem IsSIdeal.rename_mem {I : Ideal (MvPolynomial ℕ R)} (hI : IsSIdeal I) (σ : ℕ ↪o ℕ)
    {f : MvPolynomial ℕ R} (hf : f ∈ I) : rename σ f ∈ I :=
  hI σ hf

/-- The zero ideal is an $S$-ideal. -/
@[simp]
theorem isSIdeal_bot : IsSIdeal (⊥ : Ideal (MvPolynomial ℕ R)) := by
  intro σ f hf
  rw [Submodule.mem_bot] at hf ⊢
  rw [hf, map_zero]

/-- The unit ideal is an $S$-ideal. -/
@[simp]
theorem isSIdeal_top : IsSIdeal (⊤ : Ideal (MvPolynomial ℕ R)) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The intersection of two $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.inf {I J : Ideal (MvPolynomial ℕ R)} (hI : IsSIdeal I) (hJ : IsSIdeal J) :
    IsSIdeal (I ⊓ J) :=
  fun σ _ hf ↦ ⟨hI σ hf.1, hJ σ hf.2⟩

/-- The sum of two $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.sup {I J : Ideal (MvPolynomial ℕ R)} (hI : IsSIdeal I) (hJ : IsSIdeal J) :
    IsSIdeal (I ⊔ J) := by
  intro σ f hf
  rw [Submodule.mem_sup] at hf ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  exact ⟨rename σ a, hI σ ha, rename σ b, hJ σ hb, (map_add _ a b).symm⟩

/-- An arbitrary intersection of $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.iInf {ι : Sort*} {I : ι → Ideal (MvPolynomial ℕ R)}
    (hI : ∀ i, IsSIdeal (I i)) : IsSIdeal (⨅ i, I i) := by
  intro σ f hf
  rw [Submodule.mem_iInf] at hf ⊢
  exact fun i ↦ hI i σ (hf i)

private lemma rename_mem_ideal_span (σ : ℕ → ℕ)
    {A : Set (MvPolynomial ℕ R)} {I : Ideal (MvPolynomial ℕ R)}
    (hA : ∀ g ∈ A, rename σ g ∈ I) {f : MvPolynomial ℕ R} (hf : f ∈ Ideal.span A) :
    rename σ f ∈ I := by
  refine Submodule.span_induction (p := fun g _ ↦ rename σ g ∈ I) hA (by simp)
    (fun a b _ _ ha hb ↦ by simpa [map_add] using I.add_mem ha hb)
    (fun r a _ ha ↦ by simpa [smul_eq_mul, map_mul] using I.mul_mem_left (rename σ r) ha)
    hf

/-- An arbitrary supremum of $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.iSup {ι : Sort*} {I : ι → Ideal (MvPolynomial ℕ R)}
    (hI : ∀ i, IsSIdeal (I i)) : IsSIdeal (⨆ i, I i) := by
  intro σ f hf
  rw [Submodule.iSup_eq_span] at hf ⊢
  refine rename_mem_ideal_span σ (fun g hg ↦ ?_) hf
  rcases Set.mem_iUnion.1 hg with ⟨i, hi⟩
  exact Ideal.subset_span (Set.mem_iUnion.2 ⟨i, hI i σ hi⟩)

/-- The infimum of a set of $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.sInf {S : Set (Ideal (MvPolynomial ℕ R))} (hS : ∀ I ∈ S, IsSIdeal I) :
    IsSIdeal (sInf S) := by
  intro σ f hf
  rw [Submodule.mem_sInf] at hf ⊢
  exact fun I hI ↦ hS I hI σ (hf I hI)

/-- The supremum of a set of $S$-ideals is an $S$-ideal. -/
@[simp]
theorem IsSIdeal.sSup {S : Set (Ideal (MvPolynomial ℕ R))} (hS : ∀ I ∈ S, IsSIdeal I) :
    IsSIdeal (sSup S) := by
  rw [sSup_eq_iSup]
  exact IsSIdeal.iSup fun I ↦ IsSIdeal.iSup fun hI ↦ hS I hI

/-- The $S$-ideal closure of a subset `S ⊆ MvPolynomial ℕ R`, defined as the ideal generated by
all strictly increasing variable renamings of elements of `S`. -/
noncomputable def sIdealClosure (S : Set (MvPolynomial ℕ R)) : Ideal (MvPolynomial ℕ R) :=
  Ideal.span (⋃ σ : ℕ ↪o ℕ, rename σ '' S)

/-- Definitional equality for `sIdealClosure`. -/
theorem sIdealClosure_def (S : Set (MvPolynomial ℕ R)) :
    sIdealClosure S = Ideal.span (⋃ σ : ℕ ↪o ℕ, rename σ '' S) := by
  rfl

/-- The $S$-ideal closure of any subset is an $S$-ideal. -/
@[simp]
theorem isSIdeal_sIdealClosure (S : Set (MvPolynomial ℕ R)) : IsSIdeal (sIdealClosure S) := by
  intro σ f hf
  rw [sIdealClosure_def] at hf ⊢
  refine rename_mem_ideal_span σ (fun g hg ↦ ?_) hf
  rcases Set.mem_iUnion.1 hg with ⟨τ, h, hh, rfl⟩
  exact Ideal.subset_span (Set.mem_iUnion.2 ⟨τ.trans σ, h, hh, (rename_rename (⇑τ) (⇑σ) h).symm⟩)

/-- Any subset `S` is contained in its $S$-ideal closure. -/
theorem subset_sIdealClosure (S : Set (MvPolynomial ℕ R)) :
    S ⊆ (sIdealClosure S : Set (MvPolynomial ℕ R)) := by
  intro f hf
  refine Ideal.subset_span (Set.mem_iUnion.2 ⟨RelEmbedding.refl (· ≤ ·), f, hf, ?_⟩)
  change rename id f = f
  rw [rename_id, AlgHom.id_apply]

/-- Every element of `S` belongs to `sIdealClosure S`. -/
theorem mem_sIdealClosure_of_mem {S : Set (MvPolynomial ℕ R)} {f : MvPolynomial ℕ R} (hf : f ∈ S) :
    f ∈ sIdealClosure S :=
  subset_sIdealClosure S hf

/-- For any `f ∈ S` and `σ : ℕ ↪o ℕ`, `rename σ f` lies in `sIdealClosure S`. -/
theorem rename_mem_sIdealClosure {S : Set (MvPolynomial ℕ R)} (σ : ℕ ↪o ℕ)
    {f : MvPolynomial ℕ R} (hf : f ∈ S) : rename σ f ∈ sIdealClosure S :=
  (isSIdeal_sIdealClosure S).rename_mem σ (mem_sIdealClosure_of_mem hf)

/-- Inclusion criterion for `sIdealClosure S ≤ I` into an arbitrary ideal `I`. -/
theorem sIdealClosure_le_iff' {S : Set (MvPolynomial ℕ R)} {I : Ideal (MvPolynomial ℕ R)} :
    sIdealClosure S ≤ I ↔ ∀ (σ : ℕ ↪o ℕ), ∀ f ∈ S, rename σ f ∈ I := by
  rw [sIdealClosure_def, Ideal.span_le]
  constructor
  · intro h σ f hf
    exact h (Set.mem_iUnion.2 ⟨σ, f, hf, rfl⟩)
  · intro h g hg
    rcases Set.mem_iUnion.1 hg with ⟨σ, f, hf, rfl⟩
    exact h σ f hf

/-- Galois adjunction: for any $S$-ideal `I`, `sIdealClosure S ≤ I ↔ S ⊆ I`. -/
theorem sIdealClosure_le_iff {S : Set (MvPolynomial ℕ R)} {I : Ideal (MvPolynomial ℕ R)}
    (hI : IsSIdeal I) : sIdealClosure S ≤ I ↔ S ⊆ (I : Set (MvPolynomial ℕ R)) := by
  rw [sIdealClosure_le_iff']
  refine ⟨fun h f hf ↦ ?_, fun h σ f hf ↦ hI σ (h hf)⟩
  have hid := h (RelEmbedding.refl (· ≤ ·)) f hf
  change rename id f ∈ I at hid
  rwa [rename_id, AlgHom.id_apply] at hid

/-- An $S$-ideal equals its own $S$-ideal closure. -/
theorem sIdealClosure_eq_of_isSIdeal {I : Ideal (MvPolynomial ℕ R)} (hI : IsSIdeal I) :
    sIdealClosure (I : Set (MvPolynomial ℕ R)) = I := by
  exact le_antisymm ((sIdealClosure_le_iff hI).2 Set.Subset.rfl)
    (SetLike.coe_subset_coe.1 (subset_sIdealClosure (I : Set (MvPolynomial ℕ R))))

/-- Monotonicity of `sIdealClosure`. -/
theorem sIdealClosure_mono {S T : Set (MvPolynomial ℕ R)} (hST : S ⊆ T) :
    sIdealClosure S ≤ sIdealClosure T :=
  (sIdealClosure_le_iff (isSIdeal_sIdealClosure T)).2 (hST.trans (subset_sIdealClosure T))

/-- The $S$-ideal closure of the empty set is `⊥`. -/
@[simp]
theorem sIdealClosure_empty : sIdealClosure (∅ : Set (MvPolynomial ℕ R)) = ⊥ := by
  simp [sIdealClosure_def]

/-- An ideal `I` of `MvPolynomial ℕ R` is a *monotone $S$-ideal* if it is closed under variable
renaming along every monotone map `σ : ℕ →o ℕ`. -/
def IsMonotoneSIdeal (I : Ideal (MvPolynomial ℕ R)) : Prop :=
  ∀ (σ : ℕ →o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I

/-- Definitional equality for `IsMonotoneSIdeal`. -/
theorem isMonotoneSIdeal_def {I : Ideal (MvPolynomial ℕ R)} :
    IsMonotoneSIdeal I = ∀ (σ : ℕ →o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I := by
  rfl

/-- Characterization of `IsMonotoneSIdeal`. -/
theorem isMonotoneSIdeal_iff {I : Ideal (MvPolynomial ℕ R)} :
    IsMonotoneSIdeal I ↔ ∀ (σ : ℕ →o ℕ) {f : MvPolynomial ℕ R}, f ∈ I → rename σ f ∈ I := by
  rfl

/-- A monotone $S$-ideal is closed under renaming along every `σ : ℕ →o ℕ`. -/
theorem IsMonotoneSIdeal.rename_mem {I : Ideal (MvPolynomial ℕ R)} (hI : IsMonotoneSIdeal I)
    (σ : ℕ →o ℕ) {f : MvPolynomial ℕ R} (hf : f ∈ I) : rename σ f ∈ I :=
  hI σ hf

/-- Every monotone $S$-ideal is in particular an $S$-ideal. -/
theorem IsMonotoneSIdeal.isSIdeal {I : Ideal (MvPolynomial ℕ R)} (hI : IsMonotoneSIdeal I) :
    IsSIdeal I :=
  fun σ _ hf ↦ hI σ.toOrderHom hf

/-- The zero ideal is a monotone $S$-ideal. -/
@[simp]
theorem isMonotoneSIdeal_bot : IsMonotoneSIdeal (⊥ : Ideal (MvPolynomial ℕ R)) := by
  intro σ f hf
  rw [Submodule.mem_bot] at hf ⊢
  rw [hf, map_zero]

/-- The unit ideal is a monotone $S$-ideal. -/
@[simp]
theorem isMonotoneSIdeal_top : IsMonotoneSIdeal (⊤ : Ideal (MvPolynomial ℕ R)) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The intersection of two monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.inf {I J : Ideal (MvPolynomial ℕ R)} (hI : IsMonotoneSIdeal I)
    (hJ : IsMonotoneSIdeal J) : IsMonotoneSIdeal (I ⊓ J) :=
  fun σ _ hf ↦ ⟨hI σ hf.1, hJ σ hf.2⟩

/-- The sum of two monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.sup {I J : Ideal (MvPolynomial ℕ R)} (hI : IsMonotoneSIdeal I)
    (hJ : IsMonotoneSIdeal J) : IsMonotoneSIdeal (I ⊔ J) := by
  intro σ f hf
  rw [Submodule.mem_sup] at hf ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  exact ⟨rename σ a, hI σ ha, rename σ b, hJ σ hb, (map_add _ a b).symm⟩

/-- An arbitrary intersection of monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.iInf {ι : Sort*} {I : ι → Ideal (MvPolynomial ℕ R)}
    (hI : ∀ i, IsMonotoneSIdeal (I i)) : IsMonotoneSIdeal (⨅ i, I i) := by
  intro σ f hf
  rw [Submodule.mem_iInf] at hf ⊢
  exact fun i ↦ hI i σ (hf i)

/-- An arbitrary supremum of monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.iSup {ι : Sort*} {I : ι → Ideal (MvPolynomial ℕ R)}
    (hI : ∀ i, IsMonotoneSIdeal (I i)) : IsMonotoneSIdeal (⨆ i, I i) := by
  intro σ f hf
  rw [Submodule.iSup_eq_span] at hf ⊢
  refine rename_mem_ideal_span σ (fun g hg ↦ ?_) hf
  rcases Set.mem_iUnion.1 hg with ⟨i, hi⟩
  exact Ideal.subset_span (Set.mem_iUnion.2 ⟨i, hI i σ hi⟩)

/-- The infimum of a set of monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.sInf {S : Set (Ideal (MvPolynomial ℕ R))}
    (hS : ∀ I ∈ S, IsMonotoneSIdeal I) : IsMonotoneSIdeal (sInf S) := by
  intro σ f hf
  rw [Submodule.mem_sInf] at hf ⊢
  exact fun I hI ↦ hS I hI σ (hf I hI)

/-- The supremum of a set of monotone $S$-ideals is a monotone $S$-ideal. -/
@[simp]
theorem IsMonotoneSIdeal.sSup {S : Set (Ideal (MvPolynomial ℕ R))}
    (hS : ∀ I ∈ S, IsMonotoneSIdeal I) : IsMonotoneSIdeal (sSup S) := by
  rw [sSup_eq_iSup]
  exact IsMonotoneSIdeal.iSup fun I ↦ IsMonotoneSIdeal.iSup fun hI ↦ hS I hI

/-- The monotone $S$-ideal closure of a subset `S ⊆ MvPolynomial ℕ R`. -/
noncomputable def monotoneSIdealClosure (S : Set (MvPolynomial ℕ R)) : Ideal (MvPolynomial ℕ R) :=
  Ideal.span (⋃ σ : ℕ →o ℕ, rename σ '' S)

/-- Definitional equality for `monotoneSIdealClosure`. -/
theorem monotoneSIdealClosure_def (S : Set (MvPolynomial ℕ R)) :
    monotoneSIdealClosure S = Ideal.span (⋃ σ : ℕ →o ℕ, rename σ '' S) := by
  rfl

/-- The monotone $S$-ideal closure of any subset is a monotone $S$-ideal. -/
@[simp]
theorem isMonotoneSIdeal_monotoneSIdealClosure (S : Set (MvPolynomial ℕ R)) :
    IsMonotoneSIdeal (monotoneSIdealClosure S) := by
  intro σ f hf
  rw [monotoneSIdealClosure_def] at hf ⊢
  refine rename_mem_ideal_span σ (fun g hg ↦ ?_) hf
  rcases Set.mem_iUnion.1 hg with ⟨τ, h, hh, rfl⟩
  exact Ideal.subset_span (Set.mem_iUnion.2 ⟨σ.comp τ, h, hh, (rename_rename (⇑τ) (⇑σ) h).symm⟩)

/-- Any subset `S` is contained in its monotone $S$-ideal closure. -/
theorem subset_monotoneSIdealClosure (S : Set (MvPolynomial ℕ R)) :
    S ⊆ (monotoneSIdealClosure S : Set (MvPolynomial ℕ R)) := by
  intro f hf
  refine Ideal.subset_span (Set.mem_iUnion.2 ⟨OrderHom.id, f, hf, ?_⟩)
  change rename id f = f
  rw [rename_id, AlgHom.id_apply]

/-- Every element of `S` belongs to `monotoneSIdealClosure S`. -/
theorem mem_monotoneSIdealClosure_of_mem {S : Set (MvPolynomial ℕ R)} {f : MvPolynomial ℕ R}
    (hf : f ∈ S) : f ∈ monotoneSIdealClosure S :=
  subset_monotoneSIdealClosure S hf

/-- For any `f ∈ S` and `σ : ℕ →o ℕ`, `rename σ f` lies in `monotoneSIdealClosure S`. -/
theorem rename_mem_monotoneSIdealClosure {S : Set (MvPolynomial ℕ R)} (σ : ℕ →o ℕ)
    {f : MvPolynomial ℕ R} (hf : f ∈ S) : rename σ f ∈ monotoneSIdealClosure S :=
  (isMonotoneSIdeal_monotoneSIdealClosure S).rename_mem σ (mem_monotoneSIdealClosure_of_mem hf)

/-- Inclusion criterion for `monotoneSIdealClosure S ≤ I` into an arbitrary ideal `I`. -/
theorem monotoneSIdealClosure_le_iff' {S : Set (MvPolynomial ℕ R)}
    {I : Ideal (MvPolynomial ℕ R)} :
    monotoneSIdealClosure S ≤ I ↔ ∀ (σ : ℕ →o ℕ), ∀ f ∈ S, rename σ f ∈ I := by
  rw [monotoneSIdealClosure_def, Ideal.span_le]
  constructor
  · intro h σ f hf
    exact h (Set.mem_iUnion.2 ⟨σ, f, hf, rfl⟩)
  · intro h g hg
    rcases Set.mem_iUnion.1 hg with ⟨σ, f, hf, rfl⟩
    exact h σ f hf

/-- Galois adjunction: for any monotone $S$-ideal `I`, `monotoneSIdealClosure S ≤ I ↔ S ⊆ I`. -/
theorem monotoneSIdealClosure_le_iff {S : Set (MvPolynomial ℕ R)} {I : Ideal (MvPolynomial ℕ R)}
    (hI : IsMonotoneSIdeal I) :
    monotoneSIdealClosure S ≤ I ↔ S ⊆ (I : Set (MvPolynomial ℕ R)) := by
  rw [monotoneSIdealClosure_le_iff']
  refine ⟨fun h f hf ↦ ?_, fun h σ f hf ↦ hI σ (h hf)⟩
  have hid := h OrderHom.id f hf
  change rename id f ∈ I at hid
  rwa [rename_id, AlgHom.id_apply] at hid

/-- A monotone $S$-ideal equals its own monotone $S$-ideal closure. -/
theorem monotoneSIdealClosure_eq_of_isMonotoneSIdeal {I : Ideal (MvPolynomial ℕ R)}
    (hI : IsMonotoneSIdeal I) : monotoneSIdealClosure (I : Set (MvPolynomial ℕ R)) = I := by
  exact le_antisymm ((monotoneSIdealClosure_le_iff hI).2 Set.Subset.rfl)
    (SetLike.coe_subset_coe.1 (subset_monotoneSIdealClosure (I : Set (MvPolynomial ℕ R))))

/-- Monotonicity of `monotoneSIdealClosure`. -/
theorem monotoneSIdealClosure_mono {S T : Set (MvPolynomial ℕ R)} (hST : S ⊆ T) :
    monotoneSIdealClosure S ≤ monotoneSIdealClosure T :=
  (monotoneSIdealClosure_le_iff (isMonotoneSIdeal_monotoneSIdealClosure T)).2
    (hST.trans (subset_monotoneSIdealClosure T))

/-- The monotone $S$-ideal closure of the empty set is `⊥`. -/
@[simp]
theorem monotoneSIdealClosure_empty :
    monotoneSIdealClosure (∅ : Set (MvPolynomial ℕ R)) = ⊥ := by
  simp [monotoneSIdealClosure_def]

/-- The $S$-ideal closure of `S` is contained in its monotone $S$-ideal closure. -/
theorem sIdealClosure_le_monotoneSIdealClosure (S : Set (MvPolynomial ℕ R)) :
    sIdealClosure S ≤ monotoneSIdealClosure S :=
  (sIdealClosure_le_iff (isMonotoneSIdeal_monotoneSIdealClosure S).isSIdeal).2
    (subset_monotoneSIdealClosure S)

end SIdeal

/-! ### 2. Colexicographic leading terms under order embeddings -/

section ColexRename

variable {σ τ : Type*} [LinearOrder σ] [WellFoundedLT σ] [LinearOrder τ] [WellFoundedLT τ]
  {R : Type u} [CommSemiring R]

/-- Renaming variables along an order embedding commutes with
`PaperLib.MonomialOrder.colex.degree`. -/
theorem colex_degree_rename_orderEmbedding (e : σ ↪o τ) (f : MvPolynomial σ R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder τ).degree (rename e f) =
      ((PaperLib.MonomialOrder.colex : MonomialOrder σ).degree f).mapDomain e :=
  MonomialOrder.degree_rename (fun a b ↦ MonomialOrder.colex_mapDomain_le_iff e a b) f

/-- Renaming variables along an order embedding preserves
`PaperLib.MonomialOrder.colex.leadingCoeff`. -/
theorem colex_leadingCoeff_rename_orderEmbedding (e : σ ↪o τ) (f : MvPolynomial σ R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder τ).leadingCoeff (rename e f) =
      (PaperLib.MonomialOrder.colex : MonomialOrder σ).leadingCoeff f :=
  MonomialOrder.leadingCoeff_rename (fun a b ↦ MonomialOrder.colex_mapDomain_le_iff e a b) f

/-- Renaming variables along an order embedding commutes with
`PaperLib.MonomialOrder.colex.leadingTerm`. -/
theorem colex_leadingTerm_rename_orderEmbedding (e : σ ↪o τ) (f : MvPolynomial σ R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder τ).leadingTerm (rename e f) =
      rename e ((PaperLib.MonomialOrder.colex : MonomialOrder σ).leadingTerm f) :=
  MonomialOrder.leadingTerm_rename (fun a b ↦ MonomialOrder.colex_mapDomain_le_iff e a b) f

end ColexRename

/-! ### 3. Higman--Cohen divisibility quasi-order on `ℕ →₀ ℕ` -/

section SDvd

/-- Cohen's $S$-divisibility relation on exponent vectors `ℕ →₀ ℕ`: `m₁` $S$-divides `m₂` if
there exists a strictly increasing map `σ : ℕ ↪o ℕ` with `m₁.mapDomain σ ≤ m₂`. -/
def sDvd (m₁ m₂ : ℕ →₀ ℕ) : Prop :=
  ∃ σ : ℕ ↪o ℕ, m₁.mapDomain σ ≤ m₂

/-- Definitional equality for `sDvd`. -/
theorem sDvd_def {m₁ m₂ : ℕ →₀ ℕ} :
    sDvd m₁ m₂ = ∃ σ : ℕ ↪o ℕ, m₁.mapDomain σ ≤ m₂ := by
  rfl

/-- Additive characterization of `sDvd`: `m₁` $S$-divides `m₂` iff there exist `σ : ℕ ↪o ℕ` and
a cofactor `u : ℕ →₀ ℕ` with `m₁.mapDomain σ + u = m₂`. -/
theorem sDvd_iff {m₁ m₂ : ℕ →₀ ℕ} :
    sDvd m₁ m₂ ↔ ∃ (σ : ℕ ↪o ℕ) (u : ℕ →₀ ℕ), m₁.mapDomain σ + u = m₂ := by
  rw [sDvd_def]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, m₂ - m₁.mapDomain σ, add_tsub_cancel_of_le hσ⟩
  · rintro ⟨σ, u, rfl⟩
    exact ⟨σ, le_self_add⟩

private lemma mapDomain_mono_of_injective {f : ℕ → ℕ} (hf : Function.Injective f)
    {a b : ℕ →₀ ℕ} (hab : a ≤ b) : a.mapDomain f ≤ b.mapDomain f := by
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf]
    exact hab x
  · rw [Finsupp.mapDomain_of_notMem_range a y hy, Finsupp.mapDomain_of_notMem_range b y hy]

/-- Cohen's $S$-divisibility relation `sDvd` is a preorder on `ℕ →₀ ℕ`. -/
instance instIsPreorderSDvd : IsPreorder (ℕ →₀ ℕ) sDvd where
  refl m := ⟨RelEmbedding.refl (· ≤ ·), by
    change m.mapDomain id ≤ m
    simp⟩
  trans m₁ m₂ m₃ h₁₂ h₂₃ := by
    obtain ⟨σ₁, h₁⟩ := h₁₂
    obtain ⟨σ₂, h₂⟩ := h₂₃
    refine ⟨σ₁.trans σ₂, ?_⟩
    calc
      m₁.mapDomain (σ₁.trans σ₂) = (m₁.mapDomain σ₁).mapDomain σ₂ := by
        change m₁.mapDomain (σ₂ ∘ σ₁) = _
        exact Finsupp.mapDomain_comp
      _ ≤ m₂.mapDomain σ₂ := mapDomain_mono_of_injective σ₂.injective h₁
      _ ≤ m₃ := h₂

private def supportBound (m : ℕ →₀ ℕ) : ℕ :=
  m.support.sup Nat.succ

private lemma eq_zero_of_supportBound_le {m : ℕ →₀ ℕ} {x : ℕ} (hx : supportBound m ≤ x) :
    m x = 0 := by
  by_contra hnz
  have hmem : x ∈ m.support := Finsupp.mem_support_iff.2 hnz
  have hlt : x.succ ≤ supportBound m := Finset.le_sup (f := Nat.succ) hmem
  omega

private def toWord (m : ℕ →₀ ℕ) : List ℕ :=
  List.ofFn fun i : Fin (supportBound m) ↦ m i

private lemma sDvd_of_sublistForall₂_toWord {m₁ m₂ : ℕ →₀ ℕ}
    (h : List.SublistForall₂ (· ≤ ·) (toWord m₁) (toWord m₂)) : sDvd m₁ m₂ := by
  rw [List.sublistForall₂_iff] at h
  obtain ⟨l, hl₁, hl₂⟩ := h
  have hlen : l.length = supportBound m₁ := by
    simpa [toWord] using hl₁.length_eq.symm
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hl₂
  let f : Fin (supportBound m₁) ↪o Fin (supportBound m₂) :=
    ((Fin.castOrderIso hlen.symm).toOrderEmbedding.trans g).trans
      (Fin.castOrderIso
        (List.length_ofFn (f := fun j : Fin (supportBound m₂) ↦ m₂ j))).toOrderEmbedding
  have hf_le : ∀ i : Fin (supportBound m₁), m₁ i ≤ m₂ (f i) := by
    intro i
    have hi := (List.forall₂_iff_get.1 hl₁).2 i.val (by simp [toWord]) (by omega)
    have hgi := hg (Fin.cast hlen.symm i)
    simp only [toWord, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] at hi hgi
    have hveq : (f i : ℕ) = ((g (Fin.cast hlen.symm i) : Fin (toWord m₂).length) : ℕ) := rfl
    exact hi.trans_eq (hgi.trans (congrArg m₂ hveq.symm))
  let σFun : ℕ → ℕ := fun i ↦ if hi : i < supportBound m₁ then (f ⟨i, hi⟩ : ℕ) else
    supportBound m₂ + (i - supportBound m₁)
  have hσ_strict : StrictMono σFun := by
    intro i j hij
    by_cases hi : i < supportBound m₁ <;> by_cases hj : j < supportBound m₁
    · simp only [σFun, hi, hj, ↓reduceDIte]
      exact f.strictMono (Fin.mk_lt_mk.2 hij)
    · simp only [σFun, hi, hj, ↓reduceDIte]
      have : (f ⟨i, hi⟩ : ℕ) < supportBound m₂ := (f ⟨i, hi⟩).isLt
      omega
    · exfalso
      exact hi (hij.trans hj)
    · simp only [σFun, hi, hj, ↓reduceDIte]
      omega
  let σ : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono σFun hσ_strict
  refine ⟨σ, fun y ↦ ?_⟩
  by_cases hy : y ∈ Set.range σ
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective σ.injective]
    by_cases hx : x < supportBound m₁
    · have hσx : σ x = (f ⟨x, hx⟩ : ℕ) := by simp [σ, σFun, hx]
      rw [hσx]
      exact hf_le ⟨x, hx⟩
    · rw [eq_zero_of_supportBound_le (Nat.le_of_not_lt hx)]
      exact Nat.zero_le _
  · rw [Finsupp.mapDomain_of_notMem_range m₁ y hy]
    exact Nat.zero_le _

/-- Cohen's $S$-divisibility quasi-order `sDvd` is partially well-ordered on `Set.univ`. -/
theorem partiallyWellOrderedOn_sDvd : (Set.univ : Set (ℕ →₀ ℕ)).PartiallyWellOrderedOn sDvd := by
  have hnat : (Set.univ : Set ℕ).PartiallyWellOrderedOn (· ≤ ·) :=
    Set.isPWO_of_wellQuasiOrderedLE Set.univ
  have hlist : (Set.univ : Set (List ℕ)).PartiallyWellOrderedOn (List.SublistForall₂ (· ≤ ·)) := by
    simpa using hnat.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hlist ⊢
  intro seq _
  obtain ⟨i, j, hij, hsub⟩ := hlist (fun n ↦ toWord (seq n)) fun _ ↦ Set.mem_univ _
  exact ⟨i, j, hij, sDvd_of_sublistForall₂_toWord hsub⟩

/-- Cohen's $S$-divisibility quasi-order `sDvd` is a well-quasi-order on `ℕ →₀ ℕ`. -/
theorem wellQuasiOrdered_sDvd : WellQuasiOrdered sDvd :=
  Set.partiallyWellOrderedOn_univ_iff.1 partiallyWellOrderedOn_sDvd

end SDvd

/-! ### 4. Cohen's equivariant basis theorem for $S$-ideals -/

section CohenTheorem

private noncomputable def minStepSet {R : Type u} [CommRing R]
    (I A : Ideal (MvPolynomial ℕ R)) : Set (PaperLib.MonomialOrder.colex (X := ℕ)).syn :=
  {d | ∃ g ∈ I, g ∉ A ∧
    (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).toSyn
      ((PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g) = d}

private lemma minStepSet_nonempty {R : Type u} [CommRing R] {I A : Ideal (MvPolynomial ℕ R)}
    (h : ∃ g ∈ I, g ∉ A) : (minStepSet I A).Nonempty := by
  obtain ⟨g, hgI, hgA⟩ := h
  exact ⟨_, g, hgI, hgA, rfl⟩

private noncomputable def minStep {R : Type u} [CommRing R]
    (I A : Ideal (MvPolynomial ℕ R)) : MvPolynomial ℕ R := by
  classical
  exact if h : ∃ g ∈ I, g ∉ A then
    Classical.choose ((PaperLib.MonomialOrder.colex (X := ℕ)).wellFoundedLT_syn.min_mem
      (minStepSet I A) (minStepSet_nonempty h))
  else 0

private lemma minStep_spec {R : Type u} [CommRing R] {I A : Ideal (MvPolynomial ℕ R)}
    (h : ∃ g ∈ I, g ∉ A) :
    minStep I A ∈ I ∧ minStep I A ∉ A ∧
      ∀ g ∈ I, g ∉ A →
        (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree (minStep I A)
          ≼[PaperLib.MonomialOrder.colex]
          (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g := by
  classical
  have hD := minStepSet_nonempty h
  have hmin := Classical.choose_spec
    ((PaperLib.MonomialOrder.colex (X := ℕ)).wellFoundedLT_syn.min_mem (minStepSet I A) hD)
  have hval : minStep I A =
      Classical.choose ((PaperLib.MonomialOrder.colex (X := ℕ)).wellFoundedLT_syn.min_mem
        (minStepSet I A) hD) := by
    simp [minStep, h]
  rw [hval]
  refine ⟨hmin.1, hmin.2.1, fun g hgI hgA ↦ ?_⟩
  rw [hmin.2.2]
  exact not_lt.1 ((PaperLib.MonomialOrder.colex (X := ℕ)).wellFoundedLT_syn.not_lt_min
    (minStepSet I A)
    (show (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).toSyn
        ((PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g) ∈ minStepSet I A from
      ⟨g, hgI, hgA, rfl⟩))

private noncomputable def minFinset {R : Type u} [CommRing R]
    (I : Ideal (MvPolynomial ℕ R)) : ℕ → Finset (MvPolynomial ℕ R)
  | 0 => ∅
  | n + 1 => by
    classical
    exact insert (minStep I (sIdealClosure (minFinset I n : Set (MvPolynomial ℕ R))))
      (minFinset I n)

private lemma minFinset_mono {R : Type u} [CommRing R] (I : Ideal (MvPolynomial ℕ R))
    {m n : ℕ} (hmn : m ≤ n) : minFinset I m ⊆ minFinset I n := by
  classical
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

private lemma mem_minFinset_of_lt {R : Type u} [CommRing R] (I : Ideal (MvPolynomial ℕ R))
    {m n : ℕ} (hmn : m < n) :
    minStep I (sIdealClosure (minFinset I m : Set (MvPolynomial ℕ R))) ∈ minFinset I n := by
  classical
  have hmem : minStep I (sIdealClosure (minFinset I m : Set (MvPolynomial ℕ R))) ∈
      minFinset I (m + 1) :=
    Finset.mem_insert_self _ _
  exact minFinset_mono I hmn hmem

/-- **Cohen's Theorem (finite $S$-ideal generation)**: if `R` is a Noetherian commutative ring,
every $S$-ideal `I` of `MvPolynomial ℕ R` is generated as an $S$-ideal by a finite subset of `I`. -/
theorem exists_finset_sIdealClosure_eq {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal (MvPolynomial ℕ R)) (hI : IsSIdeal I) :
    ∃ s : Finset (MvPolynomial ℕ R), (s : Set (MvPolynomial ℕ R)) ⊆ I ∧
      sIdealClosure (s : Set (MvPolynomial ℕ R)) = I := by
  by_contra hno
  classical
  -- Step 1: Build a minimal-degree witness sequence `f n ∈ I \ ⟨f 0, ..., f (n - 1)⟩_S`.
  have hex : ∀ s : Finset (MvPolynomial ℕ R), (s : Set (MvPolynomial ℕ R)) ⊆ I →
      ∃ g ∈ I, g ∉ sIdealClosure (s : Set (MvPolynomial ℕ R)) := by
    intro s hs
    have hle : sIdealClosure (s : Set (MvPolynomial ℕ R)) ≤ I := (sIdealClosure_le_iff hI).2 hs
    have hne : sIdealClosure (s : Set (MvPolynomial ℕ R)) ≠ I := fun heq ↦ hno ⟨s, hs, heq⟩
    have hnot : ¬ (I : Set (MvPolynomial ℕ R)) ⊆ sIdealClosure (s : Set (MvPolynomial ℕ R)) := by
      intro hsub
      exact hne (le_antisymm hle hsub)
    exact Set.not_subset.1 hnot
  let f : ℕ → MvPolynomial ℕ R :=
    fun n ↦ minStep I (sIdealClosure (minFinset I n : Set (MvPolynomial ℕ R)))
  have hsub : ∀ n : ℕ, (minFinset I n : Set (MvPolynomial ℕ R)) ⊆ I := by
    intro n
    induction n with
    | zero => simp [minFinset]
    | succ n ih =>
      intro x hx
      rw [minFinset, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxn
      · exact (minStep_spec (hex _ ih)).1
      · exact ih hxn
  have hf_spec : ∀ n : ℕ, f n ∈ I ∧ f n ∉ sIdealClosure (minFinset I n : Set (MvPolynomial ℕ R)) ∧
      ∀ g ∈ I, g ∉ sIdealClosure (minFinset I n : Set (MvPolynomial ℕ R)) →
        (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree (f n)
          ≼[PaperLib.MonomialOrder.colex]
          (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g :=
    fun n ↦ minStep_spec (hex _ (hsub n))
  -- Step 2: Extract an `sDvd`-monotone subsequence of leading exponents via Higman--Cohen WQO.
  let m : ℕ → (ℕ →₀ ℕ) := fun n ↦ (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree (f n)
  let c : ℕ → R := fun n ↦ (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).leadingCoeff (f n)
  obtain ⟨φ, hφ⟩ := wellQuasiOrdered_sDvd.exists_monotone_subseq m
  -- Step 3: Use Noetherianity of `R` to express `c (φ (r + 1))` via earlier leading coefficients.
  let J : ℕ →o Ideal R :=
    { toFun := fun k ↦ Ideal.span (Set.range (fun j : Fin (k + 1) ↦ c (φ j.val)))
      monotone' := by
        intro k₁ k₂ hk
        refine Ideal.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.add_le_add_right hk 1)⟩, rfl⟩ }
  obtain ⟨r, hr⟩ := (monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)) J
  have hc_mem : c (φ (r + 1)) ∈ J r := by
    rw [hr (r + 1) (Nat.le_succ r)]
    exact Ideal.subset_span ⟨Fin.last (r + 1), rfl⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hc_mem
  -- Step 4: Construct `q ∈ ⟨f 0, ..., f (φ (r + 1) - 1)⟩_S` with the same leading term.
  have hsdvd : ∀ j : Fin (r + 1), sDvd (m (φ j.val)) (m (φ (r + 1))) :=
    fun j ↦ hφ j.val (r + 1) j.isLt.le
  choose σ hσ using hsdvd
  let u : Fin (r + 1) → (ℕ →₀ ℕ) := fun j ↦ m (φ (r + 1)) - (m (φ j.val)).mapDomain (σ j)
  have hu_add : ∀ j : Fin (r + 1), u j + (m (φ j.val)).mapDomain (σ j) = m (φ (r + 1)) := by
    intro j
    rw [add_comm]
    exact add_tsub_cancel_of_le (hσ j)
  let term : Fin (r + 1) → MvPolynomial ℕ R :=
    fun j ↦ C (a j) * monomial (u j) 1 * rename (σ j) (f (φ j.val))
  let q : MvPolynomial ℕ R := ∑ j : Fin (r + 1), term j
  let g : MvPolynomial ℕ R := f (φ (r + 1)) - q
  have hq_mem : q ∈ sIdealClosure (minFinset I (φ (r + 1)) : Set (MvPolynomial ℕ R)) := by
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    have hf_mem : f (φ j.val) ∈ (minFinset I (φ (r + 1)) : Set (MvPolynomial ℕ R)) :=
      mem_minFinset_of_lt I (φ.strictMono j.isLt)
    exact Ideal.mul_mem_left _ _ (rename_mem_sIdealClosure (σ j) hf_mem)
  have hq_I : q ∈ I := (sIdealClosure_le_iff hI).2 (hsub (φ (r + 1))) hq_mem
  have hg_I : g ∈ I := I.sub_mem (hf_spec (φ (r + 1))).1 hq_I
  have hg_not : g ∉ sIdealClosure (minFinset I (φ (r + 1)) : Set (MvPolynomial ℕ R)) := by
    intro hg_mem
    have hf_mem :
        f (φ (r + 1)) ∈ sIdealClosure (minFinset I (φ (r + 1)) : Set (MvPolynomial ℕ R)) := by
      simpa [g, sub_add_cancel] using add_mem hg_mem hq_mem
    exact (hf_spec (φ (r + 1))).2.1 hf_mem
  have hgq_ne : f (φ (r + 1)) - q ≠ 0 := fun hzero ↦ by
    apply hg_not
    change f (φ (r + 1)) - q ∈ _
    rw [hzero]
    exact Ideal.zero_mem _
  -- Step 5: Cancel the leading term to contradict minimality of `f (φ (r + 1))`.
  have hdeg_q : (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree q
      ≼[PaperLib.MonomialOrder.colex] m (φ (r + 1)) := by
    refine (PaperLib.MonomialOrder.colex.degree_sum_le).trans (Finset.sup_le fun j _ ↦ ?_)
    have h1 := (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).toSyn_degree_monomial_mul_le
      (u j) (a j) (rename (σ j) (f (φ j.val)))
    have hmul : C (a j) * monomial (u j) (1 : R) = monomial (u j) (a j) := by
      rw [C_mul_monomial, mul_one]
    dsimp only [term]
    rw [hmul]
    rw [colex_degree_rename_orderEmbedding, hu_add j] at h1
    exact h1
  have hcoeff_q : q.coeff (m (φ (r + 1))) = c (φ (r + 1)) := by
    rw [coeff_sum]
    have hterm : ∀ j : Fin (r + 1), (term j).coeff (m (φ (r + 1))) = a j * c (φ j.val) := by
      intro j
      dsimp only [term]
      rw [← hu_add j, C_mul_monomial, mul_one, coeff_monomial_mul,
        ← colex_degree_rename_orderEmbedding (σ j), ← MonomialOrder.leadingCoeff,
        colex_leadingCoeff_rename_orderEmbedding]
    simp_rw [hterm]
    exact ha
  have hlt : (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g
      ≺[PaperLib.MonomialOrder.colex] m (φ (r + 1)) :=
    (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree_sub_lt hgq_ne hdeg_q hcoeff_q
  have hle_min : m (φ (r + 1)) ≼[PaperLib.MonomialOrder.colex]
      (PaperLib.MonomialOrder.colex : MonomialOrder ℕ).degree g :=
    (hf_spec (φ (r + 1))).2.2 g hg_I hg_not
  exact hlt.not_ge hle_min

/-- **Cohen's Theorem (ACC for $S$-ideals)**: over a Noetherian commutative ring `R`, every
ascending chain of $S$-ideals in `MvPolynomial ℕ R` stabilizes. -/
theorem sIdeal_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : ℕ →o Ideal (MvPolynomial ℕ R)) (hI : ∀ n, IsSIdeal (I n)) :
    ∃ N, ∀ n, N ≤ n → I n = I N := by
  let J : Ideal (MvPolynomial ℕ R) := ⨆ n, I n
  have hJ : IsSIdeal J := IsSIdeal.iSup hI
  obtain ⟨s, hsJ, hs_eq⟩ := exists_finset_sIdealClosure_eq J hJ
  have hdir : Directed (· ≤ ·) I := I.monotone.directed_le
  have hex : ∀ g ∈ s, ∃ n, g ∈ I n := fun g hg ↦
    (Submodule.mem_iSup_of_directed I hdir).1 (hsJ hg)
  classical
  choose idx hidx using hex
  let N : ℕ := s.attach.sup fun g ↦ idx g.val g.property
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (I.monotone hn)⟩
  have hsIN : (s : Set (MvPolynomial ℕ R)) ⊆ (I N : Set (MvPolynomial ℕ R)) := by
    intro g hg
    have hle : idx g hg ≤ N :=
      Finset.le_sup (f := fun y : s ↦ idx y.val y.property) (Finset.mem_attach s ⟨g, hg⟩)
    exact I.monotone hle (hidx g hg)
  have hJIN : J ≤ I N := by
    rw [← hs_eq]
    exact (sIdealClosure_le_iff (hI N)).2 hsIN
  exact (le_iSup I n).trans hJIN

/-- Over a Noetherian commutative ring `R`, strict reverse inclusion on the subtype of $S$-ideals
of `MvPolynomial ℕ R` is well-founded (`WellFoundedGT`). -/
theorem wellFoundedGT_sIdeal {R : Type u} [CommRing R] [IsNoetherianRing R] :
    WellFoundedGT {I : Ideal (MvPolynomial ℕ R) // IsSIdeal I} := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro f
  let f' : ℕ →o Ideal (MvPolynomial ℕ R) := ⟨fun n ↦ (f n).val, fun _ _ hmn ↦ f.monotone hmn⟩
  obtain ⟨N, hN⟩ := sIdeal_noetherian f' fun n ↦ (f n).property
  exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn).symm⟩

/-- Over a Noetherian commutative ring `R`, there is no strictly ascending infinite chain of
$S$-ideals in `MvPolynomial ℕ R`. -/
theorem not_exists_strictMono_sIdeal {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ¬ ∃ I : ℕ → Ideal (MvPolynomial ℕ R), StrictMono I ∧ ∀ n, IsSIdeal (I n) := by
  rintro ⟨I, hI, hs⟩
  let I' : ℕ →o Ideal (MvPolynomial ℕ R) := ⟨I, hI.monotone⟩
  obtain ⟨N, hN⟩ := sIdeal_noetherian I' hs
  have hlt : I N < I (N + 1) := hI (Nat.lt_succ_self N)
  have heq : I (N + 1) = I N := hN (N + 1) (Nat.le_succ N)
  exact hlt.ne heq.symm

/-- Over a Noetherian commutative ring `R`, every monotone $S$-ideal of `MvPolynomial ℕ R` is
finitely generated as a monotone $S$-ideal. -/
theorem exists_finset_monotoneSIdealClosure_eq {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal (MvPolynomial ℕ R)) (hI : IsMonotoneSIdeal I) :
    ∃ s : Finset (MvPolynomial ℕ R), (s : Set (MvPolynomial ℕ R)) ⊆ I ∧
      monotoneSIdealClosure (s : Set (MvPolynomial ℕ R)) = I := by
  obtain ⟨s, hs, hseq⟩ := exists_finset_sIdealClosure_eq I hI.isSIdeal
  refine ⟨s, hs, le_antisymm ((monotoneSIdealClosure_le_iff hI).2 hs) ?_⟩
  rw [← hseq]
  exact sIdealClosure_le_monotoneSIdealClosure (s : Set (MvPolynomial ℕ R))

/-- Over a Noetherian commutative ring `R`, every ascending chain of monotone $S$-ideals in
`MvPolynomial ℕ R` stabilizes. -/
theorem isMonotoneSIdeal_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : ℕ →o Ideal (MvPolynomial ℕ R)) (hI : ∀ n, IsMonotoneSIdeal (I n)) :
    ∃ N, ∀ n, N ≤ n → I n = I N :=
  sIdeal_noetherian I fun n ↦ (hI n).isSIdeal

end CohenTheorem

/-! ### 5. Concrete witnesses and separation examples -/

section Witnesses

private def shiftBy (n : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (n + ·) fun _ _ h ↦ Nat.add_lt_add_left h n

private lemma shiftBy_apply (n k : ℕ) : shiftBy n k = n + k := by
  rfl

/-- The $S$-ideal closure of `{X 0}` in `MvPolynomial ℕ R` equals the ideal generated by all
indeterminates `Set.range X`. -/
theorem sIdealClosure_singleton_X_zero {R : Type u} [CommSemiring R] :
    sIdealClosure ({X 0} : Set (MvPolynomial ℕ R)) =
      Ideal.span (Set.range (X : ℕ → MvPolynomial ℕ R)) := by
  rw [sIdealClosure_def]
  congr 1
  ext p
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨σ, _, rfl, rfl⟩
    exact ⟨σ 0, by simp⟩
  · rintro ⟨n, rfl⟩
    refine ⟨shiftBy n, X 0, rfl, ?_⟩
    simp [shiftBy_apply]

/-- Over any nontrivial commutative semiring `R`, the ordinary principal ideal generated by `X 0`
is not an $S$-ideal of `MvPolynomial ℕ R`. -/
theorem not_isSIdeal_span_X_zero_of_nontrivial {R : Type u} [CommSemiring R] [Nontrivial R] :
    ¬ IsSIdeal (Ideal.span {(X 0 : MvPolynomial ℕ R)}) := by
  intro hI
  have hmem : (X 1 : MvPolynomial ℕ R) ∈ Ideal.span {(X 0 : MvPolynomial ℕ R)} := by
    have h0 : (X 0 : MvPolynomial ℕ R) ∈ Ideal.span {(X 0 : MvPolynomial ℕ R)} :=
      Ideal.subset_span (Set.mem_singleton _)
    simpa [shiftBy_apply] using hI (shiftBy 1) h0
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have heval := congrArg (eval fun n : ℕ ↦ if n = 1 then (1 : R) else 0) hq
  simp at heval

/-- Over `ℚ`, the ordinary principal ideal generated by `X 0` is not an $S$-ideal. -/
theorem not_isSIdeal_span_X_zero :
    ¬ IsSIdeal (Ideal.span {(X 0 : MvPolynomial ℕ ℚ)}) :=
  not_isSIdeal_span_X_zero_of_nontrivial

/-- In `MvPolynomial ℕ ℚ`, `sIdealClosure {X 0 * X 1}` is an $S$-ideal that fails to be a
monotone $S$-ideal, witnessing that monotone $S$-ideals form a strictly smaller class. -/
theorem not_isMonotoneSIdeal_sIdealClosure_witness :
    ¬ IsMonotoneSIdeal (sIdealClosure ({X 0 * X 1} : Set (MvPolynomial ℕ ℚ))) := by
  intro hm
  let v : ℕ → ℚ := fun n ↦ if n = 0 then 1 else 0
  have hzero : ∀ p ∈ sIdealClosure ({X 0 * X 1} : Set (MvPolynomial ℕ ℚ)), eval v p = 0 := by
    intro p hp
    rw [sIdealClosure_def] at hp
    refine Submodule.span_induction (p := fun g _ ↦ eval v g = 0) ?_
      (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [smul_eq_mul, ha]) hp
    intro y hy
    rcases Set.mem_iUnion.1 hy with ⟨σ, g, hg, rfl⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hlt : 0 < σ 1 := lt_of_le_of_lt (Nat.zero_le (σ 0)) (σ.strictMono zero_lt_one)
    simp [v, hlt.ne']
  have hsq : (X 0 * X 0 : MvPolynomial ℕ ℚ) ∈
      sIdealClosure ({X 0 * X 1} : Set (MvPolynomial ℕ ℚ)) := by
    have hmem : (X 0 * X 1 : MvPolynomial ℕ ℚ) ∈
        sIdealClosure ({X 0 * X 1} : Set (MvPolynomial ℕ ℚ)) :=
      mem_sIdealClosure_of_mem (Set.mem_singleton _)
    simpa using hm (OrderHom.const ℕ 0) hmem
  have heval := hzero _ hsq
  simp [v] at heval

end Witnesses

end MvPolynomial

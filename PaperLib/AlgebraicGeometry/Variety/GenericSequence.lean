/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Topology.KrullDimension

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Generic Sequences, Countable-Subfield Descent, and Unbounded Height Sequences

This module develops the topological and classical affine-algebraic theory of generic sequences:
sequences in a topological space (or a closed irreducible subset) that visit every proper closed
subset only finitely many times.

## Main declarations

* `Topology.IsGenericSequence`, `Topology.IsGenericSequenceIn`: generic sequences in a topological
  space `X` and in a subset `S ⊆ X`, with `@[simp]`/`_def`/`_iff` API lemmas
  `Topology.isGenericSequence_def`, `Topology.isGenericSequenceIn_def`,
  `Topology.isGenericSequence_iff_isGenericSequenceIn_univ`,
  `Topology.isGenericSequence_iff_forall_strictMono_dense`,
  `Topology.isGenericSequenceIn_iff_forall_strictMono_closure_eq`,
  `Topology.isGenericSequenceIn_iff_subtype`,
  `Topology.IsGenericSequence.comp_strictMono`, `Topology.IsGenericSequenceIn.comp_strictMono`.
* `Topology.eventually_of_forall_strictMono_exists_strictMono`,
  `Topology.tendsto_of_forall_strictMono_exists_strictMono`: the subsequence principle for
  eventually-holding predicates and filter convergence of sequences indexed by `ℕ`.
* `Topology.exists_strictMono_isGenericSequence_of_countable_closed`,
  `Topology.exists_strictMono_isGenericSequenceIn_of_countable_closed`: extraction of a generic
  subsequence from any dense sequence in an irreducible `T₁` space (or closed irreducible subset)
  having countably many closed subsets.
* `MvPolynomial.vanishingIdeal_image_algebraMap_eq_map_vanishingIdeal`,
  `MvPolynomial.vanishingIdeal_image_algebraMap_eq_of_vanishingIdeal_eq`: linear-algebraic
  base-change invariance of vanishing ideals under arbitrary field extensions `K / k`.
* `AlgebraicGeometry.noetherianSpace_affineZariski`,
  `AlgebraicGeometry.topologicalKrullDim_affineZariski_le`,
  `AlgebraicGeometry.topologicalKrullDim_affineZariski_lt_top`,
  `AlgebraicGeometry.exists_strictMono_isGenericSequenceIn_affineZariski`: Noetherianity, finite
  Krull dimension, and countable-subfield descent yielding generic subsequences of Zariski-dense
  sequences in arbitrary irreducible affine Zariski-closed subsets over any field `K`.
* `Topology.topologicalKrullDim_lt_top_iff_exists_bound_length`,
  `Topology.exists_isGenericSequence_tendsto_atTop`: existence of a generic sequence along which a
  real-valued function unbounded above on every nonempty open set tends to `+∞`, in any Noetherian
  irreducible space of finite topological Krull dimension satisfying hereditary generic subsequence
  extraction.
* `AlgebraicGeometry.exists_isGenericSequenceIn_affineZariski_tendsto_atTop`: specialization to
  arbitrary irreducible Zariski-closed subsets `V ⊆ σ → K` over any field `K` and finite coordinate
  type `σ`.
* Positive and negative witnesses on `Fin 1 → ℝ`
  (`AlgebraicGeometry.isGenericSequence_natCast_finOne`,
  `AlgebraicGeometry.not_isGenericSequence_const_finOne`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

/-! ### Generic sequences and the subsequence principle in topological spaces -/

namespace Topology

section GenericSequence

variable {X : Type*} [TopologicalSpace X]

/-- A sequence `x : ℕ → X` is *generic* in `X` if it visits every proper closed subset `Z ⊊ X`
only finitely many times. -/
def IsGenericSequence (x : ℕ → X) : Prop :=
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Set.Finite {n : ℕ | x n ∈ Z}

/-- A sequence `x : ℕ → X` is *generic in `S`* if all of its terms lie in `S` and it visits every
closed subset `Z` not containing `S` only finitely many times. -/
def IsGenericSequenceIn (S : Set X) (x : ℕ → X) : Prop :=
  (∀ n, x n ∈ S) ∧ ∀ Z : Set X, IsClosed Z → ¬ S ⊆ Z → Set.Finite {n : ℕ | x n ∈ Z}

theorem isGenericSequence_def {x : ℕ → X} :
    IsGenericSequence x ↔ ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Set.Finite {n : ℕ | x n ∈ Z} :=
  Iff.rfl

theorem isGenericSequenceIn_def {S : Set X} {x : ℕ → X} :
    IsGenericSequenceIn S x ↔
      (∀ n, x n ∈ S) ∧ ∀ Z : Set X, IsClosed Z → ¬ S ⊆ Z → Set.Finite {n : ℕ | x n ∈ Z} :=
  Iff.rfl

/-- Being a generic sequence in `X` is equivalent to being a generic sequence in `Set.univ`. -/
@[simp]
theorem isGenericSequence_iff_isGenericSequenceIn_univ {x : ℕ → X} :
    IsGenericSequence x ↔ IsGenericSequenceIn (Set.univ : Set X) x := by
  simp [IsGenericSequence, IsGenericSequenceIn, Set.univ_subset_iff]

/-- Every strictly increasing subsequence of a generic sequence is generic. -/
theorem IsGenericSequence.comp_strictMono {x : ℕ → X} (hx : IsGenericSequence x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsGenericSequence (x ∘ φ) := by
  intro Z hZ hZu
  exact (hx Z hZ hZu).preimage (f := φ) hφ.injective.injOn

/-- Every strictly increasing subsequence of a sequence generic in `S` is generic in `S`. -/
theorem IsGenericSequenceIn.comp_strictMono {S : Set X} {x : ℕ → X}
    (hx : IsGenericSequenceIn S x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsGenericSequenceIn S (x ∘ φ) :=
  ⟨fun n ↦ hx.1 (φ n), fun Z hZ hSZ ↦ (hx.2 Z hZ hSZ).preimage (f := φ) hφ.injective.injOn⟩

/-- A sequence in `X` is generic if and only if every strictly increasing subsequence has dense
range in `X`. -/
theorem isGenericSequence_iff_forall_strictMono_dense {x : ℕ → X} :
    IsGenericSequence x ↔ ∀ φ : ℕ → ℕ, StrictMono φ → Dense (Set.range (x ∘ φ)) := by
  constructor
  · intro hx φ hφ
    rw [dense_iff_closure_eq]
    by_contra hne
    have hfin : Set.Finite {n : ℕ | x (φ n) ∈ closure (Set.range (x ∘ φ))} :=
      (hx.comp_strictMono hφ) _ isClosed_closure hne
    have huniv : {n : ℕ | x (φ n) ∈ closure (Set.range (x ∘ φ))} = Set.univ :=
      Set.eq_univ_of_forall fun n ↦ subset_closure ⟨n, rfl⟩
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · intro h Z hZ hZu
    by_contra hinf
    obtain ⟨φ, hφ, hφZ⟩ := Filter.extraction_of_frequently_atTop
      (Nat.frequently_atTop_iff_infinite.2 hinf)
    have hcl : closure (Set.range (x ∘ φ)) ⊆ Z :=
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact hφZ n) hZ
    have hden : closure (Set.range (x ∘ φ)) = Set.univ := dense_iff_closure_eq.1 (h φ hφ)
    exact hZu (Set.univ_subset_iff.1 (hden ▸ hcl))

/-- For a closed set `S` containing all terms of `x`, the sequence `x` is generic in `S` if and
only if every strictly increasing subsequence of `x` has closure equal to `S`. -/
theorem isGenericSequenceIn_iff_forall_strictMono_closure_eq {S : Set X} {x : ℕ → X}
    (hS : IsClosed S) (hxS : ∀ n, x n ∈ S) :
    IsGenericSequenceIn S x ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → closure (Set.range (x ∘ φ)) = S := by
  constructor
  · intro hx φ hφ
    refine subset_antisymm (closure_minimal (by rintro _ ⟨n, rfl⟩; exact hxS (φ n)) hS) ?_
    by_contra hsub
    have hfin : Set.Finite {n : ℕ | x (φ n) ∈ closure (Set.range (x ∘ φ))} :=
      (hx.comp_strictMono hφ).2 _ isClosed_closure hsub
    have huniv : {n : ℕ | x (φ n) ∈ closure (Set.range (x ∘ φ))} = Set.univ :=
      Set.eq_univ_of_forall fun n ↦ subset_closure ⟨n, rfl⟩
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · intro h
    refine ⟨hxS, fun Z hZ hSZ ↦ ?_⟩
    by_contra hinf
    obtain ⟨φ, hφ, hφZ⟩ := Filter.extraction_of_frequently_atTop
      (Nat.frequently_atTop_iff_infinite.2 hinf)
    have hcl : closure (Set.range (x ∘ φ)) ⊆ Z :=
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact hφZ n) hZ
    rw [h φ hφ] at hcl
    exact hSZ hcl

/-- A sequence `x` with values in `S` is generic in `S` if and only if its lift to the subspace
`S` is a generic sequence in `S`. -/
theorem isGenericSequenceIn_iff_subtype {S : Set X} {x : ℕ → X} (hxS : ∀ n, x n ∈ S) :
    IsGenericSequenceIn S x ↔
      IsGenericSequence (X := S) (fun n ↦ (⟨x n, hxS n⟩ : S)) := by
  constructor
  · intro hx Z hZ hZu
    obtain ⟨F, hF, rfl⟩ := isClosed_induced_iff.1 hZ
    have hSF : ¬ S ⊆ F := fun hsub ↦ hZu <| Set.eq_univ_of_forall fun y ↦ hsub y.property
    exact hx.2 F hF hSF
  · intro hx
    refine ⟨hxS, fun F hF hSF ↦ ?_⟩
    have hne : ((↑) : S → X) ⁻¹' F ≠ Set.univ := fun huniv ↦ hSF fun y hy ↦ by
      have : (⟨y, hy⟩ : S) ∈ ((↑) : S → X) ⁻¹' F := huniv ▸ Set.mem_univ _
      exact this
    exact hx (((↑) : S → X) ⁻¹' F) (hF.preimage continuous_subtypeVal) hne

end GenericSequence

section SubsequencePrinciple

/-- Subsequence principle for eventual predicates: if every strictly increasing subsequence of
`x : ℕ → α` has a further strictly increasing subsequence eventually satisfying `P`, then `x`
itself eventually satisfies `P`. -/
theorem eventually_of_forall_strictMono_exists_strictMono {α : Type*} {x : ℕ → α} {P : α → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ n in atTop, P (x (φ (ψ n)))) :
    ∀ᶠ n in atTop, P (x n) := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ P (x n) := Filter.not_eventually.1 hnot
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  obtain ⟨n, hn⟩ := hψ.exists
  exact hφP (ψ n) hn

/-- Subsequence principle for convergence: if every strictly increasing subsequence of `x : ℕ → α`
admits a further strictly increasing subsequence tending to a filter `L`, then `x` tends to `L`. -/
theorem tendsto_of_forall_strictMono_exists_strictMono {α : Type*} {x : ℕ → α} {L : Filter α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ φ ∘ ψ) atTop L) :
    Tendsto x atTop L := by
  rw [Filter.tendsto_def]
  intro s hs
  refine eventually_of_forall_strictMono_exists_strictMono (P := fun a ↦ a ∈ s) fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ, ht⟩ := h φ hφ
  exact ⟨ψ, hψ, ht.eventually_mem hs⟩

end SubsequencePrinciple

section CountableClosedExtraction

variable {X : Type*} [TopologicalSpace X]

/-- In an irreducible `T₁` space with countably many closed subsets, every dense sequence admits a
generic strictly increasing subsequence. -/
theorem exists_strictMono_isGenericSequence_of_countable_closed [IrreducibleSpace X] [T1Space X]
    (hcount : {Z : Set X | IsClosed Z}.Countable) {x : ℕ → X} (hdense : Dense (Set.range x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequence (x ∘ φ) := by
  classical
  have hpre : IsPreirreducible (Set.univ : Set X) :=
    (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
  -- Either `X` is a subsingleton (so every sequence is trivially generic) or `X` is nontrivial.
  by_cases hsub : Subsingleton X
  · refine ⟨id, strictMono_id, fun Z _ hZu ↦ ?_⟩
    by_cases hne : Z.Nonempty
    · obtain ⟨z, hz⟩ := hne
      exact absurd (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y z ▸ hz) hZu
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      simp
  · -- When `X` is nontrivial, `IrreducibleSpace X` and `T1Space X` imply every nonempty open set
    -- meets `Set.range x` at infinitely many indices.
    have hinf_open : ∀ U : Set X, IsOpen U → U.Nonempty → Set.Infinite {n : ℕ | x n ∈ U} := by
      intro U hU hUne hfin
      have himg_fin : (x '' {n : ℕ | x n ∈ U}).Finite := hfin.image x
      have himg_closed : IsClosed (x '' {n : ℕ | x n ∈ U}) := himg_fin.isClosed
      let V : Set X := U ∩ (x '' {n : ℕ | x n ∈ U})ᶜ
      have hVopen : IsOpen V := hU.inter himg_closed.isOpen_compl
      have hVne : V.Nonempty := by
        by_contra hVempty
        rw [Set.not_nonempty_iff_eq_empty] at hVempty
        have hUsub : U ⊆ x '' {n : ℕ | x n ∈ U} := Set.sdiff_eq_empty.1 hVempty
        have hUfin : U.Finite := himg_fin.subset hUsub
        have hUcl : IsClosed U := hUfin.isClosed
        -- In an irreducible space, a nonempty clopen set must be `Set.univ`.
        have hUuniv : U = Set.univ := by
          by_contra hne
          have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.2 hne
          obtain ⟨z, -, hzU, hzUc⟩ := hpre U Uᶜ hU hUcl.isOpen_compl
            (by simpa using hUne) (by simpa using hUc_ne)
          exact hzUc hzU
        -- Hence `X` is finite and `T₁`, so discrete, contradicting irreducibility and
        -- nontriviality.
        have hXfin : (Set.univ : Set X).Finite := hUuniv ▸ hUfin
        obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.1 hsub
        have ha_open : IsOpen ({a} : Set X) :=
          isClosed_compl_iff.1 ((hXfin.subset (Set.subset_univ _)).isClosed)
        have hb_open : IsOpen ({b} : Set X) :=
          isClosed_compl_iff.1 ((hXfin.subset (Set.subset_univ _)).isClosed)
        obtain ⟨z, -, hza, hzb⟩ := hpre {a} {b} ha_open hb_open
          ⟨a, Set.mem_univ a, rfl⟩ ⟨b, Set.mem_univ b, rfl⟩
        exact hab (hza.symm.trans hzb)
      obtain ⟨y, hyV, n, rfl⟩ := hdense.inter_open_nonempty V hVopen hVne
      exact hyV.2 ⟨n, hyV.1, rfl⟩
    -- Enumerate all proper closed subsets `Z ⊊ X`.
    let P : Set (Set X) := {Z : Set X | IsClosed Z ∧ Z ≠ Set.univ}
    have hPcount : P.Countable := hcount.mono fun _ h ↦ h.1
    by_cases hPempty : P.Nonempty
    · have : Nonempty P := hPempty.to_subtype
      have : Countable P := hPcount.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat P
      -- For each `k : ℕ`, `W k := ⋂ i ≤ k, (enum i).1ᶜ` is a nonempty open subset of `X`.
      let W : ℕ → Set X := fun k ↦ ⋂ i ∈ Finset.range (k + 1), (enum i : Set X)ᶜ
      have hWopen (k : ℕ) : IsOpen (W k) :=
        isOpen_biInter_finset fun i _ ↦ (enum i).property.1.isOpen_compl
      have hWne (k : ℕ) : (W k).Nonempty := by
        induction k with
        | zero =>
          simpa [W] using Set.nonempty_compl.2 (enum 0).property.2
        | succ k ih =>
          have hstep : W (k + 1) = W k ∩ (enum (k + 1) : Set X)ᶜ := by
            ext z
            simp only [W, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_range,
              Nat.lt_succ_iff]
            constructor
            · intro h
              exact ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl⟩
            · rintro ⟨h1, h2⟩ i hi
              rcases Nat.lt_or_eq_of_le hi with hlt | rfl
              · exact h1 i (Nat.lt_succ_iff.1 hlt)
              · exact h2
          rw [hstep]
          have hne_c : ((enum (k + 1) : Set X)ᶜ).Nonempty :=
            Set.nonempty_compl.2 (enum (k + 1)).property.2
          obtain ⟨z, -, hz1, hz2⟩ := hpre (W k) (enum (k + 1) : Set X)ᶜ (hWopen k)
            (enum (k + 1)).property.1.isOpen_compl (by simpa using ih) (by simpa using hne_c)
          exact ⟨z, hz1, hz2⟩
      -- Recursively choose `φ k` strictly increasing with `x (φ k) ∈ W k`.
      have hstep_exists : ∀ (k m : ℕ), ∃ n : ℕ, m < n ∧ x n ∈ W k := by
        intro k m
        have hinf : {n : ℕ | x n ∈ W k}.Infinite := hinf_open (W k) (hWopen k) (hWne k)
        obtain ⟨n, hnW, hmn⟩ := hinf.exists_gt m
        exact ⟨n, hmn, hnW⟩
      let φ : ℕ → ℕ := Nat.rec
        (Classical.choose (hstep_exists 0 0))
        (fun k prev ↦ Classical.choose (hstep_exists (k + 1) prev))
      have hφ_lt (k : ℕ) : φ k < φ (k + 1) :=
        (Classical.choose_spec (hstep_exists (k + 1) (φ k))).1
      have hφ_mem (k : ℕ) : x (φ k) ∈ W k := by
        cases k with
        | zero => exact (Classical.choose_spec (hstep_exists 0 0)).2
        | succ k => exact (Classical.choose_spec (hstep_exists (k + 1) (φ k))).2
      refine ⟨φ, strictMono_nat_of_lt_succ hφ_lt, fun Z hZ hZu ↦ ?_⟩
      obtain ⟨i, hi⟩ := henum ⟨Z, hZ, hZu⟩
      refine (Set.finite_lt_nat i).subset fun k hk ↦ ?_
      change k < i
      by_contra hge
      have hik : i < k + 1 := by omega
      have hnotZ : x (φ k) ∈ (enum i : Set X)ᶜ :=
        Set.mem_iInter₂.1 (hφ_mem k) i (Finset.mem_range.2 hik)
      have hZeq : (enum i : Set X) = Z := congrArg Subtype.val hi
      exact hnotZ (hZeq.symm ▸ hk)
    · refine ⟨id, strictMono_id, fun Z hZ hZu ↦ ?_⟩
      exact False.elim (hPempty ⟨Z, hZ, hZu⟩)

/-- Subspace form of `exists_strictMono_isGenericSequence_of_countable_closed`: for an irreducible
subset `S` of a `T₁` space with countably many closed subsets, every sequence in `S` whose closure
equals `S` admits a strictly increasing subsequence generic in `S`. -/
theorem exists_strictMono_isGenericSequenceIn_of_countable_closed [T1Space X]
    (hcount : {Z : Set X | IsClosed Z}.Countable) {S : Set X}
    (hSirr : IsIrreducible S) {x : ℕ → X} (hxS : ∀ n, x n ∈ S)
    (hclosure : closure (Set.range x) = S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequenceIn S (x ∘ φ) := by
  have : IrreducibleSpace S := Subtype.irreducibleSpace hSirr
  have hcountS : {Z : Set S | IsClosed Z}.Countable := by
    have hsub : {Z : Set S | IsClosed Z} ⊆
        (fun F : Set X ↦ ((↑) : S → X) ⁻¹' F) '' {F : Set X | IsClosed F} := by
      intro Z hZ
      obtain ⟨F, hF, rfl⟩ := isClosed_induced_iff.1 hZ
      exact ⟨F, hF, rfl⟩
    exact (hcount.image _).mono hsub
  let xS : ℕ → S := fun n ↦ ⟨x n, hxS n⟩
  have hdenseS : Dense (Set.range xS) := by
    rw [dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : Subtype.val '' Set.range xS = Set.range x := by
      ext z
      simp [xS]
    simp [himg, hclosure]
  obtain ⟨φ, hφ, hgen⟩ :=
    exists_strictMono_isGenericSequence_of_countable_closed hcountS hdenseS
  exact ⟨φ, hφ, (isGenericSequenceIn_iff_subtype (fun n ↦ hxS (φ n))).2 hgen⟩

end CountableClosedExtraction

end Topology

/-! ### Vanishing ideals under field extensions -/

namespace MvPolynomial

section FieldExtension

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

private lemma aeval_algebraMap_map (p : MvPolynomial σ k) (q : σ → k) :
    aeval (fun i ↦ algebraMap k K (q i)) (MvPolynomial.map (algebraMap k K) p) =
      algebraMap k K (eval q p) := by
  rw [aeval_def, eval₂_map]
  have h := MvPolynomial.hom_eval₂ p (RingHom.id k) (algebraMap k K) q
  rw [RingHom.comp_id] at h
  have hcomp : (algebraMap k K).comp (RingHom.id k) = algebraMap k K := RingHom.comp_id _
  rw [eval]
  simpa [hcomp, Function.comp_def] using h.symm

/-- Linear-algebraic base-change formula for vanishing ideals under an arbitrary field extension
`K / k`: if `S ⊆ σ → k` is embedded into `σ → K` via `algebraMap k K`, then the vanishing ideal in
`MvPolynomial σ K` of the image of `S` is generated over `MvPolynomial σ K` by the vanishing ideal
in `MvPolynomial σ k` of `S`. -/
theorem vanishingIdeal_image_algebraMap_eq_map_vanishingIdeal (S : Set (σ → k)) :
    vanishingIdeal K ((fun p i ↦ algebraMap k K (p i)) '' S) =
      Ideal.map (MvPolynomial.map (algebraMap k K)) (vanishingIdeal k S) := by
  classical
  let emb : (σ → k) → (σ → K) := fun p i ↦ algebraMap k K (p i)
  refine le_antisymm ?_ ?_
  · intro f hf
    let b := Module.Basis.ofVectorSpace k K
    -- For each basis index `j`, project the coefficients of `f` onto the `j`-th `k`-coordinate.
    let proj (j : Module.Basis.ofVectorSpaceIndex k K) : MvPolynomial σ k :=
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun c : K ↦ b.repr c j) (by simp)
        (AddMonoidAlgebra.coeff f))
    have hcoeff_proj (j : Module.Basis.ofVectorSpaceIndex k K) (m : σ →₀ ℕ) :
        (proj j).coeff m = b.repr (f.coeff m) j := rfl
    -- Collect the finite set `J` of basis indices occurring in coefficients of `f`.
    let J : Finset (Module.Basis.ofVectorSpaceIndex k K) :=
      f.support.biUnion fun m ↦ (b.repr (f.coeff m)).support
    -- Express `f` as `∑ j ∈ J, C (b j) * map (algebraMap k K) (proj j)`.
    have hf_decomp :
        f = ∑ j ∈ J, C (b j) * MvPolynomial.map (algebraMap k K) (proj j) := by
      ext m
      rw [coeff_sum]
      simp_rw [coeff_C_mul, coeff_map, hcoeff_proj]
      have hcomm :
          ∑ j ∈ J, b j * algebraMap k K (b.repr (f.coeff m) j) =
            ∑ j ∈ J, b.repr (f.coeff m) j • b j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, mul_comm]
      have hsum :
          ∑ j ∈ (b.repr (f.coeff m)).support, b.repr (f.coeff m) j • b j =
            ∑ j ∈ J, b.repr (f.coeff m) j • b j := by
        refine Finset.sum_subset ?_ fun j _ hj ↦ ?_
        · intro j hj
          by_cases hm : m ∈ f.support
          · exact Finset.mem_biUnion.2 ⟨m, hm, hj⟩
          · have hm0 : f.coeff m = 0 := by simpa [mem_support_iff] using hm
            simp [hm0] at hj
        · have hj0 : b.repr (f.coeff m) j = 0 := by simpa using hj
          simp [hj0]
      have hlin := b.linearCombination_repr (f.coeff m)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      rw [hcomm, ← hsum, hlin]
    -- Show each projected polynomial `proj j` vanishes on `S`.
    have hproj_mem (j : Module.Basis.ofVectorSpaceIndex k K) :
        proj j ∈ vanishingIdeal k S := by
      rw [mem_vanishingIdeal_iff]
      intro p hp
      have hfev : eval (emb p) f = 0 := by
        simpa [aeval_def, emb] using mem_vanishingIdeal_iff.1 hf (emb p) ⟨p, hp, rfl⟩
      have hdecomp_eval :
          eval (emb p) f = ∑ i ∈ J, (eval p (proj i)) • b i := by
        conv_lhs => rw [hf_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, eval_C]
        have heval2 : eval (emb p) (MvPolynomial.map (algebraMap k K) (proj i)) =
            algebraMap k K (eval p (proj i)) := by
          simpa [aeval_def, emb] using aeval_algebraMap_map (K := K) (proj i) p
        rw [heval2, Algebra.smul_def, mul_comm]
      rw [hdecomp_eval] at hfev
      by_cases hj : j ∈ J
      · have hzero := linearIndependent_iff'.1 b.linearIndependent J (fun i ↦ eval p (proj i))
          hfev j hj
        simpa [aeval_def] using hzero
      · have hproj0 : proj j = 0 := by
          ext m
          rw [hcoeff_proj, AddMonoidAlgebra.coeff_zero]
          by_contra hne
          have hm : m ∈ f.support := by
            rw [mem_support_iff]
            intro hm0
            exact hne (by simp [hm0])
          exact hj (Finset.mem_biUnion.2 ⟨m, hm, Finsupp.mem_support_iff.2 hne⟩)
        simp [hproj0]
    rw [hf_decomp]
    exact Ideal.sum_mem _ fun j _ ↦
      Ideal.mul_mem_left _ (C (b j)) (Ideal.mem_map_of_mem _ (hproj_mem j))
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    rintro _ ⟨q, hq, rfl⟩
    have hpq : eval q p = 0 := by simpa [aeval_def] using mem_vanishingIdeal_iff.1 hp q hq
    rw [aeval_algebraMap_map, hpq, map_zero]

/-- If two subsets `S₁, S₂ ⊆ σ → k` have the same vanishing ideal over `k`, then their images in
`σ → K` under `algebraMap k K` have the same vanishing ideal over `K`. -/
theorem vanishingIdeal_image_algebraMap_eq_of_vanishingIdeal_eq {S₁ S₂ : Set (σ → k)}
    (h : vanishingIdeal k S₁ = vanishingIdeal k S₂) :
    vanishingIdeal K ((fun p i ↦ algebraMap k K (p i)) '' S₁) =
      vanishingIdeal K ((fun p i ↦ algebraMap k K (p i)) '' S₂) := by
  rw [vanishingIdeal_image_algebraMap_eq_map_vanishingIdeal,
    vanishingIdeal_image_algebraMap_eq_map_vanishingIdeal, h]

end FieldExtension

end MvPolynomial

/-! ### Classical affine Zariski Noetherianity, Krull dimension, and countable-subfield descent -/

namespace AlgebraicGeometry

open MvPolynomial

section AffineZariskiProperties

variable {K σ : Type*} [Field K]

/-- For a finite coordinate type `σ`, the classical affine Zariski topology on `σ → K` is a
Noetherian topological space. -/
theorem noetherianSpace_affineZariski [Finite σ] :
    @NoetherianSpace (σ → K) (affineZariskiTopology K σ) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [NoetherianSpace]
  have hwf_closed : WellFounded (fun Z₁ Z₂ : Closeds (σ → K) ↦ Z₁ < Z₂) := by
    have hwf_ideal : WellFounded (fun I J : Ideal (MvPolynomial σ K) ↦ J < I) :=
      isNoetherian_iff.1 (inferInstance : IsNoetherianRing (MvPolynomial σ K))
    let f : Closeds (σ → K) → Ideal (MvPolynomial σ K) :=
      fun Z ↦ MvPolynomial.vanishingIdeal K (Z : Set (σ → K))
    have hf : ∀ ⦃Z₁ Z₂ : Closeds (σ → K)⦄, Z₁ < Z₂ → f Z₂ < f Z₁ := by
      intro Z₁ Z₂ hlt
      refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hlt.le) fun heq ↦ hlt.ne ?_
      apply Closeds.ext
      have h1 : MvPolynomial.zariskiClosure K (Z₁ : Set (σ → K)) = (Z₁ : Set (σ → K)) :=
        isClosed_affineZariski_iff_zariskiClosure.1 Z₁.isClosed'
      have h2 : MvPolynomial.zariskiClosure K (Z₂ : Set (σ → K)) = (Z₂ : Set (σ → K)) :=
        isClosed_affineZariski_iff_zariskiClosure.1 Z₂.isClosed'
      rw [← h1, ← h2, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply]
      exact congrArg (MvPolynomial.zeroLocus K) heq.symm
    exact Subrelation.wf (fun {a b} h ↦ hf h) (InvImage.wf f hwf_ideal)
  -- Transfer well-foundedness from `Closeds` to `Opens` via complementation.
  let c : Opens (σ → K) → Closeds (σ → K) := fun U ↦ ⟨(U : Set (σ → K))ᶜ, U.is_open'.isClosed_compl⟩
  have hc : ∀ ⦃U V : Opens (σ → K)⦄, V < U → c U < c V := by
    intro U V hlt
    change ((U : Set (σ → K))ᶜ : Set (σ → K)) ⊂ ((V : Set (σ → K))ᶜ : Set (σ → K))
    exact Set.compl_subset_compl.2 hlt.le |>.ssubset_of_ne fun heq ↦
      hlt.ne (Opens.ext (compl_injective heq).symm)
  refine ⟨fun U ↦ (Subrelation.wf (q := fun U V : Opens (σ → K) ↦ V < U)
    (fun {U V} h ↦ hc h) (InvImage.wf c hwf_closed)).apply U⟩

/-- For a finite coordinate type `σ`, the topological Krull dimension of `affineZariskiTopology K σ`
is at most `Nat.card σ`. -/
theorem topologicalKrullDim_affineZariski_le [Finite σ] :
    @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) ≤ (Nat.card σ : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let emb : IrreducibleCloseds (σ → K) → (PrimeSpectrum (MvPolynomial σ K))ᵒᵈ :=
    fun Z ↦ OrderDual.toDual ⟨MvPolynomial.vanishingIdeal K (Z : Set (σ → K)),
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 Z.isIrreducible⟩
  have hemb : StrictMono emb := by
    intro Z₁ Z₂ hlt
    change (⟨MvPolynomial.vanishingIdeal K (Z₂ : Set (σ → K)), _⟩ :
        PrimeSpectrum (MvPolynomial σ K)) <
      ⟨MvPolynomial.vanishingIdeal K (Z₁ : Set (σ → K)), _⟩
    change MvPolynomial.vanishingIdeal K (Z₂ : Set (σ → K)) <
      MvPolynomial.vanishingIdeal K (Z₁ : Set (σ → K))
    refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hlt.le) fun heq ↦ hlt.ne ?_
    apply IrreducibleCloseds.ext
    have h1 : MvPolynomial.zariskiClosure K (Z₁ : Set (σ → K)) = (Z₁ : Set (σ → K)) :=
      isClosed_affineZariski_iff_zariskiClosure.1 Z₁.isClosed
    have h2 : MvPolynomial.zariskiClosure K (Z₂ : Set (σ → K)) = (Z₂ : Set (σ → K)) :=
      isClosed_affineZariski_iff_zariskiClosure.1 Z₂.isClosed
    rw [← h1, ← h2, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, heq]
  have hle : topologicalKrullDim (σ → K) ≤ ringKrullDim (MvPolynomial σ K) := by
    rw [topologicalKrullDim]
    calc
      Order.krullDim (IrreducibleCloseds (σ → K))
          ≤ Order.krullDim (PrimeSpectrum (MvPolynomial σ K))ᵒᵈ :=
        Order.krullDim_le_of_strictMono emb hemb
      _ = Order.krullDim (PrimeSpectrum (MvPolynomial σ K)) := Order.krullDim_orderDual
      _ = ringKrullDim (MvPolynomial σ K) := rfl
  refine hle.trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field K,
    zero_add]

/-- For a finite coordinate type `σ`, the classical affine Zariski topology on `σ → K` has finite
topological Krull dimension. -/
theorem topologicalKrullDim_affineZariski_lt_top [Finite σ] :
    @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) < ⊤ :=
  lt_of_le_of_lt topologicalKrullDim_affineZariski_le
    (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top (Nat.card σ)))

/-- The subfield generated by a countable subset of a field `K` is countable. -/
private lemma countable_subfield_closure {s : Set K} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  classical
  let step (A : Set K) : Set K :=
    A ∪ {0, 1} ∪ ((fun p : K × K ↦ p.1 + p.2) '' (A ×ˢ A)) ∪
      ((fun p : K × K ↦ p.1 * p.2) '' (A ×ˢ A)) ∪
      ((fun a : K ↦ -a) '' A) ∪ ((fun a : K ↦ a⁻¹) '' A)
  have hstep_count {A : Set K} (hA : A.Countable) : (step A).Countable :=
    (((((hA.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))).union
      ((hA.prod hA).image _)).union ((hA.prod hA).image _)).union (hA.image _)).union
      (hA.image _))
  let S : ℕ → Set K := Nat.rec s (fun _ prev ↦ step prev)
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n x hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hS_count (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih => exact hstep_count ih
  let U : Set K := ⋃ n, S n
  have hU_count : U.Countable := Set.countable_iUnion hS_count
  let F : Subfield K :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.2 ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := Set.mem_iUnion.2 ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := by
        rintro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        refine Set.mem_iUnion.2 ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ?_, rfl⟩)))⟩
        exact ⟨hS_mono (le_max_left m n) hm, hS_mono (le_max_right m n) hn⟩
      neg_mem' := by
        rintro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        exact Set.mem_iUnion.2 ⟨m + 1, Or.inl (Or.inr ⟨a, hm, rfl⟩)⟩
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        refine Set.mem_iUnion.2 ⟨max m n + 1, Or.inl (Or.inl (Or.inr ⟨(a, b), ?_, rfl⟩))⟩
        exact ⟨hS_mono (le_max_left m n) hm, hS_mono (le_max_right m n) hn⟩
      inv_mem' := by
        rintro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        exact Set.mem_iUnion.2 ⟨m + 1, Or.inr ⟨a, hm, rfl⟩⟩ }
  have hle : Subfield.closure s ≤ F :=
    Subfield.closure_le.2 fun x hx ↦ Set.mem_iUnion.2 ⟨0, hx⟩
  exact (hU_count.mono hle).to_subtype

/-- Over a countable field `K` and finite coordinate type `σ`, the classical affine Zariski
topology on `σ → K` has only countably many closed subsets. -/
private lemma countable_isClosed_affineZariski [Finite σ] [Countable K] :
    {Z : Set (σ → K) | @IsClosed (σ → K) (affineZariskiTopology K σ) Z}.Countable := by
  classical
  have : Countable (MvPolynomial σ K) :=
    Countable.of_equiv ((σ →₀ ℕ) →₀ K) AddMonoidAlgebra.coeffEquiv.symm
  have hIcount : Countable (Ideal (MvPolynomial σ K)) := by
    have hsurj : Function.Surjective
        (fun s : Finset (MvPolynomial σ K) ↦ Ideal.span (s : Set (MvPolynomial σ K))) := by
      intro I
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
      exact ⟨s, hs⟩
    exact hsurj.countable
  have hsub : {Z : Set (σ → K) | @IsClosed (σ → K) (affineZariskiTopology K σ) Z} ⊆
      Set.range (fun I : Ideal (MvPolynomial σ K) ↦ MvPolynomial.zeroLocus K I) := by
    intro Z hZ
    exact isClosed_affineZariski_iff.1 hZ
  exact (Set.countable_range _).mono hsub

/-- Countable-subfield descent for generic subsequences in classical affine varieties: over an
arbitrary field `K` and finite coordinate type `σ`, if `V ⊆ σ → K` is Zariski closed and
irreducible and `x : ℕ → (σ → K)` is a sequence in `V` whose Zariski closure equals `V`, then `x`
admits a strictly increasing subsequence that is generic in `V`. -/
theorem exists_strictMono_isGenericSequenceIn_affineZariski [Finite σ]
    {V : Set (σ → K)}
    (hVclosed : @IsClosed (σ → K) (affineZariskiTopology K σ) V)
    (hVirr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) V)
    {x : ℕ → σ → K} (hxV : ∀ n, x n ∈ V)
    (hclosure : @closure (σ → K) (affineZariskiTopology K σ) (Set.range x) = V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      @IsGenericSequenceIn (σ → K) (affineZariskiTopology K σ) V (x ∘ φ) := by
  classical
  let coords : Set K := Set.range (fun p : ℕ × σ ↦ x p.1 p.2)
  have hcoords_count : coords.Countable := Set.countable_range _
  let k : Subfield K := Subfield.closure coords
  have hk_count : Countable k := countable_subfield_closure hcoords_count
  let emb : (σ → k) → (σ → K) := fun p i ↦ algebraMap k K (p i)
  let x₀ : ℕ → σ → k := fun n i ↦ ⟨x n i, Subfield.subset_closure ⟨(n, i), rfl⟩⟩
  have hemb_x₀ (n : ℕ) : emb (x₀ n) = x n := rfl
  let V₀ : Set (σ → k) := @closure (σ → k) (affineZariskiTopology k σ) (Set.range x₀)
  have hV₀_closed : @IsClosed (σ → k) (affineZariskiTopology k σ) V₀ :=
    @isClosed_closure (σ → k) (affineZariskiTopology k σ) _
  -- Show `vanishingIdeal k V₀ = (vanishingIdeal K V).comap (MvPolynomial.map (algebraMap k K))`,
  -- hence `V₀` is Zariski irreducible over `k`.
  have hvan_eq : MvPolynomial.vanishingIdeal k V₀ =
      (MvPolynomial.vanishingIdeal K V).comap (MvPolynomial.map (algebraMap k K)) := by
    have hV₀_zar : V₀ = MvPolynomial.zariskiClosure k (Set.range x₀) :=
      closure_affineZariski_eq_zariskiClosure (Set.range x₀)
    have hV_zar : V = MvPolynomial.zariskiClosure K (Set.range x) := by
      rw [← hclosure, closure_affineZariski_eq_zariskiClosure]
    rw [hV₀_zar, MvPolynomial.vanishingIdeal_zariskiClosure, hV_zar,
      MvPolynomial.vanishingIdeal_zariskiClosure]
    ext p
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hp n
      have hmap_eval : aeval (x n) (MvPolynomial.map (algebraMap k K) p) =
          algebraMap k K (eval (x₀ n) p) := by
        simpa [emb, hemb_x₀] using MvPolynomial.aeval_algebraMap_map (K := K) p (x₀ n)
      have hp0 : eval (x₀ n) p = 0 := by simpa [aeval_def] using hp n
      rw [hmap_eval, hp0, map_zero]
    · intro hp n
      have hmap_eval : aeval (x n) (MvPolynomial.map (algebraMap k K) p) =
          algebraMap k K (eval (x₀ n) p) := by
        simpa [emb, hemb_x₀] using MvPolynomial.aeval_algebraMap_map (K := K) p (x₀ n)
      have h0 : algebraMap k K (eval (x₀ n) p) = 0 := hmap_eval.symm.trans (hp n)
      simpa [aeval_def] using (algebraMap k K).injective (h0.trans (map_zero _).symm)
  have hV₀_irr : @IsIrreducible (σ → k) (affineZariskiTopology k σ) V₀ := by
    rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, hvan_eq]
    have hVprime : (MvPolynomial.vanishingIdeal K V).IsPrime :=
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hVirr
    exact hVprime.comap _
  have hx₀V₀ : ∀ n, x₀ n ∈ V₀ := fun n ↦
    @subset_closure (σ → k) (affineZariskiTopology k σ) (Set.range x₀) (x₀ n) ⟨n, rfl⟩
  -- Apply countable-closed generic subsequence extraction over `k`.
  obtain ⟨φ, hφ, hgen₀⟩ :=
    @exists_strictMono_isGenericSequenceIn_of_countable_closed (σ → k)
      (affineZariskiTopology k σ) t1Space_affineZariski countable_isClosed_affineZariski
      V₀ hV₀_irr x₀ hx₀V₀ rfl
  -- Lift genericity back to `V ⊆ σ → K` using vanishing-ideal base-change invariance.
  refine ⟨φ, hφ, ?_⟩
  rw [@isGenericSequenceIn_iff_forall_strictMono_closure_eq (σ → K)
    (affineZariskiTopology K σ) V (x ∘ φ) hVclosed (fun n ↦ hxV (φ n))]
  intro ψ hψ
  have hcl₀ : @closure (σ → k) (affineZariskiTopology k σ) (Set.range ((x₀ ∘ φ) ∘ ψ)) = V₀ :=
    (@isGenericSequenceIn_iff_forall_strictMono_closure_eq (σ → k)
      (affineZariskiTopology k σ) V₀ (x₀ ∘ φ) hV₀_closed (fun n ↦ hx₀V₀ (φ n))).1 hgen₀ ψ hψ
  have hvan₀ : MvPolynomial.vanishingIdeal k (Set.range ((x₀ ∘ φ) ∘ ψ)) =
      MvPolynomial.vanishingIdeal k (Set.range x₀) := by
    rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := k) (Set.range ((x₀ ∘ φ) ∘ ψ)),
      ← closure_affineZariski_eq_zariskiClosure, hcl₀]
    dsimp only [V₀]
    rw [closure_affineZariski_eq_zariskiClosure, MvPolynomial.vanishingIdeal_zariskiClosure]
  have himg_sub : emb '' Set.range ((x₀ ∘ φ) ∘ ψ) = Set.range ((x ∘ φ) ∘ ψ) := by
    ext z; simp [emb, hemb_x₀]
  have himg_full : emb '' Set.range x₀ = Set.range x := by
    ext z; simp [emb, hemb_x₀]
  have hvanK : MvPolynomial.vanishingIdeal K (Set.range ((x ∘ φ) ∘ ψ)) =
      MvPolynomial.vanishingIdeal K (Set.range x) := by
    rw [← himg_sub, ← himg_full]
    exact MvPolynomial.vanishingIdeal_image_algebraMap_eq_of_vanishingIdeal_eq hvan₀
  rw [closure_affineZariski_eq_zariskiClosure, MvPolynomial.zariskiClosure_apply, hvanK,
    ← MvPolynomial.zariskiClosure_apply, ← closure_affineZariski_eq_zariskiClosure, hclosure]

end AffineZariskiProperties

end AlgebraicGeometry

/-! ### Generic sequences with unbounded height in finite-Krull-dimension Noetherian spaces -/

namespace Topology

section UnboundedHeight

variable {X : Type*} [TopologicalSpace X]

/-- A topological space has finite topological Krull dimension (`topologicalKrullDim X < ⊤`) if
and only if there is a uniform natural-number upper bound on the lengths of strictly increasing
chains of irreducible closed subsets. -/
theorem topologicalKrullDim_lt_top_iff_exists_bound_length :
    topologicalKrullDim X < ⊤ ↔
      ∃ d : ℕ, ∀ c : LTSeries (IrreducibleCloseds X), c.length ≤ d := by
  constructor
  · intro hlt
    cases hd : topologicalKrullDim X with
    | bot =>
      refine ⟨0, fun c ↦ ?_⟩
      exfalso
      have hne : Nonempty (IrreducibleCloseds X) := ⟨c.head⟩
      exact (Order.krullDim_ne_bot_iff.2 hne) hd
    | coe n =>
      cases n with
      | top =>
        rw [hd] at hlt
        exact absurd hlt (lt_irrefl _)
      | coe d =>
        refine ⟨d, fun c ↦ ?_⟩
        have hle : (c.length : WithBot ℕ∞) ≤ topologicalKrullDim X :=
          Order.LTSeries.length_le_krullDim c
        rw [hd] at hle
        exact WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hle)
  · rintro ⟨d, hd⟩
    refine lt_of_le_of_lt ?_ (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top d))
    rw [topologicalKrullDim, Order.krullDim]
    exact iSup_le fun c ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (hd c))

/-- Given an infinite family `s : ℕ → Set X` of irreducible subsets in a Noetherian space `X`,
there exists a minimal closed subset `W` containing `s i` for infinitely many `i`, and `W` is
automatically irreducible. -/
private lemma exists_min_closed_infinite_subset [NoetherianSpace X] {s : ℕ → Set X}
    (hs : ∀ i, IsIrreducible (s i)) :
    ∃ W : Closeds X, Set.Infinite {i : ℕ | s i ⊆ (W : Set X)} ∧
      (∀ F : Closeds X, Set.Infinite {i : ℕ | s i ⊆ (F : Set X)} → ¬ F < W) ∧
      IsIrreducible (W : Set X) := by
  let D : Set (Closeds X) := {F : Closeds X | Set.Infinite {i : ℕ | s i ⊆ (F : Set X)}}
  have hDne : D.Nonempty := ⟨⊤, by
    change Set.Infinite {i : ℕ | s i ⊆ ((⊤ : Closeds X) : Set X)}
    have hEq : {i : ℕ | s i ⊆ ((⊤ : Closeds X) : Set X)} = Set.univ :=
      Set.eq_univ_of_forall fun _ _ _ ↦ trivial
    rw [hEq]
    exact Set.infinite_univ⟩
  obtain ⟨W, hWD, hWmin⟩ := (wellFounded_lt (α := Closeds X)).has_min D hDne
  refine ⟨W, hWD, hWmin, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hWD.nonempty
    obtain ⟨z, hz⟩ := (hs i).nonempty
    exact ⟨z, hi hz⟩
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro F₁ F₂ hF₁ hF₂ hWsub
    by_contra hnot
    rw [not_or] at hnot
    have hfin (F : Set X) (hFc : IsClosed F) (hWF : ¬ (W : Set X) ⊆ F) :
        {i : ℕ | s i ⊆ (W : Set X) ∩ F}.Finite := by
      by_contra hinf
      exact hWmin ⟨(W : Set X) ∩ F, W.isClosed'.inter hFc⟩ hinf
        (Set.inter_subset_left.ssubset_of_ne fun heq ↦ hWF (heq ▸ Set.inter_subset_right))
    have hcov : {i : ℕ | s i ⊆ (W : Set X)} ⊆
        {i : ℕ | s i ⊆ (W : Set X) ∩ F₁} ∪ {i : ℕ | s i ⊆ (W : Set X) ∩ F₂} := by
      intro i hi
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (hs i).isPreirreducible
          F₁ F₂ hF₁ hF₂ (hi.trans hWsub) with h1 | h2
      · exact Or.inl (Set.subset_inter hi h1)
      · exact Or.inr (Set.subset_inter hi h2)
    exact hWD (((hfin F₁ hF₁ hnot.1).union (hfin F₂ hF₂ hnot.2)).subset hcov)

/-- Given a Noetherian space `X`, a sequence `y₀ : ℕ → X` in `U` with `h (y₀ n) → +∞`, and
hereditary generic-subsequence extraction, there exist an irreducible closed set `Z ⊆ X` and a
generic sequence `z` in `Z` taking values in `U` with `h (z n) → +∞`. -/
private lemma exists_closed_irreducible_generic_of_tendsto [NoetherianSpace X]
    (hgen : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∀ y : ℕ → X,
      (∀ n, y n ∈ Z) → closure (Set.range y) = Z →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequenceIn Z (y ∘ φ))
    {U : Set X} {h : X → ℝ} {y₀ : ℕ → X} (hy₀U : ∀ n, y₀ n ∈ U)
    (hy₀h : Tendsto (h ∘ y₀) atTop atTop) :
    ∃ (Z : Set X) (z : ℕ → X), IsClosed Z ∧ IsIrreducible Z ∧ (∀ n, z n ∈ U) ∧
      IsGenericSequenceIn Z z ∧ Tendsto (h ∘ z) atTop atTop := by
  classical
  obtain ⟨Z, hZC, hZmin, hZ_irr⟩ :=
    exists_min_closed_infinite_subset (s := fun n ↦ {y₀ n}) (fun _ ↦ isIrreducible_singleton)
  have hZC' : Set.Infinite {n : ℕ | y₀ n ∈ (Z : Set X)} := by
    simpa [Set.singleton_subset_iff] using hZC
  let ι : ℕ → ℕ := Nat.nth (fun n ↦ y₀ n ∈ (Z : Set X))
  have hι_strict : StrictMono ι := Nat.nth_strictMono hZC'
  have hι_mem (k : ℕ) : y₀ (ι k) ∈ (Z : Set X) := Nat.nth_mem_of_infinite hZC' k
  have hι_range : Set.range ι = {n : ℕ | y₀ n ∈ (Z : Set X)} := Nat.range_nth_of_infinite hZC'
  let y₁ : ℕ → X := y₀ ∘ ι
  have hy₁_cl : closure (Set.range y₁) = (Z : Set X) := by
    refine subset_antisymm (closure_minimal (by rintro _ ⟨k, rfl⟩; exact hι_mem k) Z.isClosed') ?_
    by_contra hnot
    have hlt : closure (Set.range y₁) ⊂ (Z : Set X) :=
      (closure_minimal (by rintro _ ⟨k, rfl⟩; exact hι_mem k) Z.isClosed').ssubset_of_ne fun heq ↦
        hnot (heq ▸ Subset.rfl)
    have hinf_cl : Set.Infinite {n : ℕ | {y₀ n} ⊆ closure (Set.range y₁)} := by
      refine hZC'.mono fun n hn ↦ ?_
      obtain ⟨k, rfl⟩ : n ∈ Set.range ι := hι_range.symm ▸ hn
      exact Set.singleton_subset_iff.2 (subset_closure ⟨k, rfl⟩)
    exact hZmin ⟨closure (Set.range y₁), isClosed_closure⟩ hinf_cl hlt
  obtain ⟨φ, hφ, hgenZ⟩ := hgen (Z : Set X) Z.isClosed' hZ_irr y₁ hι_mem hy₁_cl
  exact ⟨(Z : Set X), y₁ ∘ φ, Z.isClosed', hZ_irr, fun k ↦ hy₀U (ι (φ k)), hgenZ,
    hy₀h.comp (hι_strict.comp hφ).tendsto_atTop⟩

end UnboundedHeight

/-- Bundled state for the inductive step in `exists_isGenericSequence_tendsto_atTop`. -/
private structure HeightChainState (X : Type*) [TopologicalSpace X] (U : Set X) (h : X → ℝ)
    (k : ℕ) where
  openSet : Set X
  closedSet : Set X
  seq : ℕ → X
  chain : LTSeries (IrreducibleCloseds X)
  isOpen_openSet : IsOpen openSet
  nonempty_openSet : openSet.Nonempty
  openSet_subset : openSet ⊆ U
  isClosed_closedSet : IsClosed closedSet
  isIrreducible_closedSet : IsIrreducible closedSet
  closedSet_ne_univ : closedSet ≠ Set.univ
  seq_mem : ∀ n, seq n ∈ openSet
  isGeneric : IsGenericSequenceIn closedSet seq
  tendsto_h : Tendsto (h ∘ seq) atTop atTop
  chain_length : chain.length = k
  chain_last : (chain.last : Set X) = closedSet

section UnboundedHeightStep

variable {X : Type*} [TopologicalSpace X]

/-- Shift a sequence tending to `+∞` under `h` to a strictly increasing subsequence satisfying
`h (y n) ≥ i + n`. -/
private lemma shift_generic_ge {Z : Set X} {U : Set X} {h : X → ℝ} {y₀ : ℕ → X}
    (hy₀U : ∀ n, y₀ n ∈ U) (hy₀g : IsGenericSequenceIn Z y₀) (hy₀h : Tendsto (h ∘ y₀) atTop atTop)
    (i : ℕ) :
    ∃ y : ℕ → X, (∀ n, y n ∈ U) ∧ IsGenericSequenceIn Z y ∧
      ∀ n, ((i + n : ℕ) : ℝ) ≤ h (y n) := by
  classical
  have hpick (n m : ℕ) : ∃ r : ℕ, m < r ∧ ((i + n : ℕ) : ℝ) ≤ h (y₀ r) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hy₀h ((i + n : ℕ) : ℝ))
    exact ⟨max (m + 1) N, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _),
      hN _ (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hpick 0 0))
    (fun n prev ↦ Classical.choose (hpick (n + 1) prev))
  have hφ_lt (n : ℕ) : φ n < φ (n + 1) := (Classical.choose_spec (hpick (n + 1) (φ n))).1
  have hφ_h (n : ℕ) : ((i + n : ℕ) : ℝ) ≤ h (y₀ (φ n)) := by
    cases n with
    | zero => exact (Classical.choose_spec (hpick 0 0)).2
    | succ n => exact (Classical.choose_spec (hpick (n + 1) (φ n))).2
  exact ⟨y₀ ∘ φ, fun n ↦ hy₀U (φ n), hy₀g.comp_strictMono (strictMono_nat_of_lt_succ hφ_lt), hφ_h⟩

/-- Inductive step for `exists_isGenericSequence_tendsto_atTop`: given that every nonempty open set
yields a length-`k` chain (or `Set.univ`), produce a length-`(k + 1)` chain (or `Set.univ`) inside
any nonempty open `U`. -/
private lemma heightChain_succ [NoetherianSpace X] [IrreducibleSpace X]
    (hgen : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∀ y : ℕ → X,
      (∀ n, y n ∈ Z) → closure (Set.range y) = Z →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequenceIn Z (y ∘ φ))
    {h : X → ℝ} {k : ℕ}
    (ih : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ (Z : Set X) (y : ℕ → X), IsClosed Z ∧ IsIrreducible Z ∧ (∀ n, y n ∈ U) ∧
        IsGenericSequenceIn Z y ∧ Tendsto (h ∘ y) atTop atTop ∧
        (Z = Set.univ ∨ ∃ c : LTSeries (IrreducibleCloseds X),
          c.length = k ∧ (c.last : Set X) = Z))
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ (Z : Set X) (y : ℕ → X), IsClosed Z ∧ IsIrreducible Z ∧ (∀ n, y n ∈ U) ∧
      IsGenericSequenceIn Z y ∧ Tendsto (h ∘ y) atTop atTop ∧
      (Z = Set.univ ∨ ∃ c : LTSeries (IrreducibleCloseds X),
        c.length = k + 1 ∧ (c.last : Set X) = Z) := by
  classical
  have hpre : IsPreirreducible (Set.univ : Set X) :=
    (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
  by_cases hex : ∃ (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ (y : ℕ → X), (∀ n, y n ∈ V) ∧ IsGenericSequence y ∧ Tendsto (h ∘ y) atTop atTop
  · obtain ⟨V, -, -, hVU, y, hyV, hyg, hyh⟩ := hex
    exact ⟨Set.univ, y, isClosed_univ, IrreducibleSpace.isIrreducible_univ X,
      fun n ↦ hVU (hyV n), isGenericSequence_iff_isGenericSequenceIn_univ.1 hyg, hyh, Or.inl rfl⟩
  · have hstep : ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ U →
        ∃ s : HeightChainState X U h k, s.openSet = V := by
      intro V hV hVne hVU
      obtain ⟨Z, y, hZc, hZi, hyV, hyg, hyh, hcase⟩ := ih V hV hVne
      rcases hcase with rfl | ⟨c, hclen, hclast⟩
      · exact False.elim (hex ⟨V, hV, hVne, hVU, y, hyV,
          isGenericSequence_iff_isGenericSequenceIn_univ.2 hyg, hyh⟩)
      · have hZne : Z ≠ Set.univ := fun hZu ↦ hex ⟨V, hV, hVne, hVU, y, hyV,
          isGenericSequence_iff_isGenericSequenceIn_univ.2 (hZu ▸ hyg), hyh⟩
        exact ⟨⟨V, Z, y, c, hV, hVne, hVU, hZc, hZi, hZne, hyV, hyg, hyh, hclen, hclast⟩, rfl⟩
    have hinit_ex : Nonempty (HeightChainState X U h k) := by
      obtain ⟨s, -⟩ := hstep U hU hUne Subset.rfl; exact ⟨s⟩
    have hnext_ex (s : HeightChainState X U h k) :
        ∃ s' : HeightChainState X U h k, s'.openSet = s.openSet ∩ s.closedSetᶜ := by
      have hZc_ne : s.closedSetᶜ.Nonempty := Set.nonempty_compl.2 s.closedSet_ne_univ
      obtain ⟨z, -, hz1, hz2⟩ := hpre s.openSet s.closedSetᶜ s.isOpen_openSet
        s.isClosed_closedSet.isOpen_compl (by simpa using s.nonempty_openSet)
        (by simpa using hZc_ne)
      exact hstep _ (s.isOpen_openSet.inter s.isClosed_closedSet.isOpen_compl) ⟨z, hz1, hz2⟩
        (Set.inter_subset_left.trans s.openSet_subset)
    let st : ℕ → HeightChainState X U h k :=
      Nat.rec (Classical.choice hinit_ex) (fun _ s ↦ Classical.choose (hnext_ex s))
    have hst_V (i : ℕ) : (st (i + 1)).openSet = (st i).openSet ∩ (st i).closedSetᶜ :=
      Classical.choose_spec (hnext_ex (st i))
    have hV_anti : Antitone (fun i ↦ (st i).openSet) :=
      antitone_nat_of_succ_le fun i ↦ by rw [hst_V]; exact Set.inter_subset_left
    let Z : ℕ → Set X := fun i ↦ (st i).closedSet
    choose y hyV hyg hyh using fun i ↦
      shift_generic_ge (st i).seq_mem (st i).isGeneric (st i).tendsto_h i
    have hZ_ne_of_lt {i j : ℕ} (hlt : i < j) (hij : Z i = Z j) : False := by
      have hmemV : y j 0 ∈ (st (i + 1)).openSet := hV_anti (Nat.succ_le_of_lt hlt) (hyV j 0)
      rw [hst_V] at hmemV
      have hmemZi : y j 0 ∈ Z i := hij.symm ▸ (hyg j).1 0
      exact hmemV.2 hmemZi
    have hZ_inj : Function.Injective Z := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (hZ_ne_of_lt hlt hij)
      · exact heq
      · exact False.elim (hZ_ne_of_lt hgt hij.symm)
    obtain ⟨W, hWD, hWmin, hW_irr⟩ :=
      exists_min_closed_infinite_subset (s := Z) (fun i ↦ (st i).isIrreducible_closedSet)
    obtain ⟨i₀, hi₀⟩ := hWD.nonempty
    obtain ⟨i₁, hi₁, hne₀₁⟩ := (hWD.sdiff (Set.finite_singleton i₀)).nonempty
    have hex_lt : ∃ i : ℕ, (⟨Z i, (st i).isIrreducible_closedSet, (st i).isClosed_closedSet⟩ :
        IrreducibleCloseds X) < ⟨W, hW_irr, W.isClosed'⟩ := by
      by_cases heq0 : Z i₀ = (W : Set X)
      · exact ⟨i₁, lt_of_le_of_ne hi₁ fun heq1 ↦
          hne₀₁ (hZ_inj ((congrArg SetLike.coe heq1).trans heq0.symm))⟩
      · exact ⟨i₀, lt_of_le_of_ne hi₀ fun heq ↦ heq0 (congrArg SetLike.coe heq)⟩
    obtain ⟨iStar, hiStar⟩ := hex_lt
    let cW : LTSeries (IrreducibleCloseds X) :=
      (st iStar).chain.snoc ⟨W, hW_irr, W.isClosed'⟩ (by
        have hlast_eq : (st iStar).chain.last =
            ⟨Z iStar, (st iStar).isIrreducible_closedSet, (st iStar).isClosed_closedSet⟩ :=
          IrreducibleCloseds.ext (st iStar).chain_last
        rwa [hlast_eq])
    let idx : ℕ → ℕ := Nat.nth (fun i ↦ Z i ⊆ (W : Set X))
    have hidx_strict : StrictMono idx := Nat.nth_strictMono hWD
    have hidx_mem (a : ℕ) : Z (idx a) ⊆ (W : Set X) := Nat.nth_mem_of_infinite hWD a
    have hidx_range : Set.range idx = {i : ℕ | Z i ⊆ (W : Set X)} :=
      Nat.range_nth_of_infinite hWD
    let diag : ℕ → X := fun m ↦ let p := Nat.pairEquiv.symm m; y (idx p.1) p.2
    have hdiag_W (m : ℕ) : diag m ∈ (W : Set X) := hidx_mem _ ((hyg _).1 _)
    have hdiag_cl : closure (Set.range diag) = (W : Set X) := by
      refine subset_antisymm
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact hdiag_W m) W.isClosed') ?_
      by_contra hnot
      have hlt : closure (Set.range diag) ⊂ (W : Set X) :=
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact hdiag_W m) W.isClosed').ssubset_of_ne fun
            heq ↦
          hnot (heq ▸ Subset.rfl)
      have hinf_cl : Set.Infinite {i : ℕ | Z i ⊆ closure (Set.range diag)} := by
        refine hWD.mono fun i hi ↦ ?_
        obtain ⟨a, rfl⟩ : i ∈ Set.range idx := hidx_range.symm ▸ hi
        have hsub_rng : Set.range (y (idx a)) ⊆ Set.range diag := by
          rintro _ ⟨b, rfl⟩; exact ⟨Nat.pairEquiv (a, b), by simp [diag]⟩
        have hcl_y : closure (Set.range (y (idx a))) = Z (idx a) :=
          (isGenericSequenceIn_iff_forall_strictMono_closure_eq
            (st (idx a)).isClosed_closedSet (hyg (idx a)).1).1 (hyg (idx a)) id strictMono_id
        change Z (idx a) ⊆ closure (Set.range diag)
        rw [← hcl_y]
        exact closure_mono hsub_rng
      exact hWmin ⟨closure (Set.range diag), isClosed_closure⟩ hinf_cl hlt
    have hdiag_h : Tendsto (h ∘ diag) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro r
      obtain ⟨N, hN⟩ := exists_nat_ge r
      let badPairs : Finset (ℕ × ℕ) := (Finset.range N) ×ˢ (Finset.range N)
      let bad : Finset ℕ := badPairs.image Nat.pairEquiv
      refine Filter.eventually_atTop.2 ⟨bad.sup id + 1, fun m hm ↦ ?_⟩
      have hm_not : m ∉ bad := fun hmem ↦ by
        have hle : m ≤ bad.sup id := Finset.le_sup (f := id) hmem; omega
      set p := Nat.pairEquiv.symm m with hp_def
      have hp_not : p ∉ badPairs := fun hp_mem ↦
        hm_not (Finset.mem_image.2 ⟨p, hp_mem, Nat.pairEquiv.apply_symm_apply m⟩)
      have hge : N ≤ p.1 ∨ N ≤ p.2 := by
        simp only [badPairs, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp_not
        exact hp_not
      have hidx_ge : p.1 ≤ idx p.1 := hidx_strict.id_le p.1
      have hsum_ge : N ≤ idx p.1 + p.2 := by omega
      exact hN.trans ((Nat.cast_le.2 hsum_ge).trans (hyh (idx p.1) p.2))
    obtain ⟨φ, hφ, hgenW⟩ := hgen (W : Set X) W.isClosed' hW_irr diag hdiag_W hdiag_cl
    exact ⟨(W : Set X), diag ∘ φ, W.isClosed', hW_irr,
      fun n ↦ (st (idx (Nat.pairEquiv.symm (φ n)).1)).openSet_subset (hyV _ _),
      hgenW, hdiag_h.comp hφ.tendsto_atTop,
      Or.inr ⟨cW, by simp [cW, (st iStar).chain_length], by simp [cW]⟩⟩

/-- Existence of a generic sequence along which a real-valued function tends to `+∞`: in a
Noetherian irreducible space `X` of finite topological Krull dimension satisfying hereditary
generic subsequence extraction, if `h : X → ℝ` is unbounded above on every nonempty open set, then
there exists a generic sequence `x : ℕ → X` with `Tendsto (h ∘ x) atTop atTop`. -/
theorem exists_isGenericSequence_tendsto_atTop [NoetherianSpace X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X < ⊤)
    (hgen : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∀ y : ℕ → X,
      (∀ n, y n ∈ Z) → closure (Set.range y) = Z →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequenceIn Z (y ∘ φ))
    {h : X → ℝ} (hunb : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ BddAbove (h '' U)) :
    ∃ x : ℕ → X, IsGenericSequence x ∧ Tendsto (h ∘ x) atTop atTop := by
  classical
  have hchain : ∀ k : ℕ, ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ (Z : Set X) (y : ℕ → X), IsClosed Z ∧ IsIrreducible Z ∧ (∀ n, y n ∈ U) ∧
        IsGenericSequenceIn Z y ∧ Tendsto (h ∘ y) atTop atTop ∧
        (Z = Set.univ ∨ ∃ c : LTSeries (IrreducibleCloseds X),
          c.length = k ∧ (c.last : Set X) = Z) := by
    intro k
    induction k with
    | zero =>
      intro U hU hUne
      have hpick (n : ℕ) : ∃ u ∈ U, (n : ℝ) < h u := by
        by_contra hnot
        push Not at hnot
        exact hunb U hU hUne ⟨(n : ℝ), by rintro _ ⟨u, hu, rfl⟩; exact hnot u hu⟩
      choose y₀ hy₀U hy₀h using hpick
      have htend : Tendsto (h ∘ y₀) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro r
        obtain ⟨N, hN⟩ := exists_nat_ge r
        exact Filter.eventually_atTop.2
          ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.2 hn).trans (hy₀h n).le)⟩
      obtain ⟨Z, z, hZc, hZi, hzU, hzg, hzh⟩ :=
        exists_closed_irreducible_generic_of_tendsto hgen hy₀U htend
      exact ⟨Z, z, hZc, hZi, hzU, hzg, hzh,
        Or.inr ⟨RelSeries.singleton _ ⟨Z, hZi, hZc⟩, rfl, rfl⟩⟩
    | succ k ih => exact fun U hU hUne ↦ heightChain_succ hgen ih hU hUne
  obtain ⟨d, hd⟩ := topologicalKrullDim_lt_top_iff_exists_bound_length.1 hdim
  obtain ⟨Z, y, -, -, -, hyg, hyh, hcase⟩ := hchain (d + 1) Set.univ isOpen_univ Set.univ_nonempty
  rcases hcase with rfl | ⟨c, hclen, -⟩
  · exact ⟨y, isGenericSequence_iff_isGenericSequenceIn_univ.2 hyg, hyh⟩
  · exfalso
    have hle := hd c
    omega

end UnboundedHeightStep

end Topology

/-! ### Classical affine variety specialization and non-vacuity witnesses -/

namespace AlgebraicGeometry

section AffineUnboundedHeight

variable {K σ : Type*} [Field K]

/-- Specialization of `Topology.exists_isGenericSequence_tendsto_atTop` to an irreducible
Zariski-closed subset `V ⊆ σ → K` over any field `K` and finite coordinate type `σ`: if
`h : (σ → K) → ℝ` is unbounded above on `V ∩ U` for every Zariski-open subset `U` meeting `V`,
then there exists a sequence `x : ℕ → (σ → K)` generic in `V` with `Tendsto (h ∘ x) atTop atTop`. -/
theorem exists_isGenericSequenceIn_affineZariski_tendsto_atTop [Finite σ]
    {V : Set (σ → K)}
    (hVclosed : @IsClosed (σ → K) (affineZariskiTopology K σ) V)
    (hVirr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) V)
    {h : (σ → K) → ℝ}
    (hunb : ∀ U : Set (σ → K), @IsOpen (σ → K) (affineZariskiTopology K σ) U →
      (V ∩ U).Nonempty → ¬ BddAbove (h '' (V ∩ U))) :
    ∃ x : ℕ → σ → K,
      @IsGenericSequenceIn (σ → K) (affineZariskiTopology K σ) V x ∧
        Tendsto (h ∘ x) atTop atTop := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have : NoetherianSpace (σ → K) := noetherianSpace_affineZariski
  have : IrreducibleSpace V := Subtype.irreducibleSpace hVirr
  have hdimV : topologicalKrullDim V < ⊤ :=
    lt_of_le_of_lt (topologicalKrullDim_subspace_le (σ → K) V)
      topologicalKrullDim_affineZariski_lt_top
  have hgenV : ∀ Z : Set V, IsClosed Z → IsIrreducible Z → ∀ y : ℕ → V,
      (∀ n, y n ∈ Z) → closure (Set.range y) = Z →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGenericSequenceIn Z (y ∘ φ) := by
    intro Z hZc hZi y hyZ hclZ
    let Z' : Set (σ → K) := Subtype.val '' Z
    have hZ'closed : IsClosed Z' := hVclosed.isClosedMap_subtypeVal Z hZc
    have hZ'irr : IsIrreducible Z' := hZi.image Subtype.val continuous_subtypeVal.continuousOn
    let y' : ℕ → σ → K := Subtype.val ∘ y
    have hy'Z' (n : ℕ) : y' n ∈ Z' := ⟨y n, hyZ n, rfl⟩
    have hclZ' : closure (Set.range y') = Z' := by
      have h1 : closure (Set.range y') = Subtype.val '' closure (Set.range y) := by
        rw [Set.range_comp]
        exact hVclosed.isClosedEmbedding_subtypeVal.closure_image_eq (Set.range y)
      rw [h1, hclZ]
    obtain ⟨φ, hφ, hgenZ'⟩ :=
      exists_strictMono_isGenericSequenceIn_affineZariski hZ'closed hZ'irr hy'Z' hclZ'
    refine ⟨φ, hφ, fun n ↦ hyZ (φ n), fun F hFc hZF ↦ ?_⟩
    obtain ⟨F', hF'c, rfl⟩ := isClosed_induced_iff.1 hFc
    have hZ'F' : ¬ Z' ⊆ F' := fun hsub ↦ hZF fun z hz ↦ hsub ⟨z, hz, rfl⟩
    exact hgenZ'.2 F' hF'c hZ'F'
  have hunbV : ∀ U : Set V, IsOpen U → U.Nonempty → ¬ BddAbove ((h ∘ Subtype.val) '' U) := by
    intro U hUo hUne
    obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.1 hUo
    have hVU'ne : (V ∩ U').Nonempty := by
      obtain ⟨⟨z, hzV⟩, hzU'⟩ := hUne
      exact ⟨z, hzV, hzU'⟩
    have himg : (h ∘ Subtype.val) '' (((↑) : V → σ → K) ⁻¹' U') = h '' (V ∩ U') := by
      ext r
      constructor
      · rintro ⟨⟨z, hzV⟩, hzU', rfl⟩
        exact ⟨z, ⟨hzV, hzU'⟩, rfl⟩
      · rintro ⟨z, ⟨hzV, hzU'⟩, rfl⟩
        exact ⟨⟨z, hzV⟩, hzU', rfl⟩
    rw [himg]
    exact hunb U' hU'o hVU'ne
  obtain ⟨xV, hgen, htend⟩ :=
    exists_isGenericSequence_tendsto_atTop (X := V) hdimV hgenV hunbV
  refine ⟨Subtype.val ∘ xV, ?_, htend⟩
  exact (isGenericSequenceIn_iff_subtype (fun n ↦ (xV n).property)).2 hgen

end AffineUnboundedHeight

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: the sequence `n ↦ (fun _ => (n : ℝ))` is generic in
`affineZariskiTopology ℝ (Fin 1)`. -/
theorem isGenericSequence_natCast_finOne :
    @IsGenericSequence (Fin 1 → ℝ) (affineZariskiTopology ℝ (Fin 1))
      (fun n _ ↦ (n : ℝ)) := by
  intro Z hZ hZu
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
  have hIne : I ≠ ⊥ := fun hbot ↦ hZu (by
    rw [hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ])
  obtain ⟨p, hpI, hp0⟩ : ∃ p ∈ I, p ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hIne (eq_bot_iff.2 fun p hp ↦ Ideal.mem_bot.2 (hnot p hp))
  let q : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) p
  have hq0 : q ≠ 0 := by
    intro hq
    have hq_eval :
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) q = p := by
      have hcomp := congrArg (· p) (MvPolynomial.comp_aeval (R := ℝ)
        (fun _ : Fin 1 ↦ Polynomial.X (R := ℝ))
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)))
      simp only [AlgHom.comp_apply] at hcomp
      change Polynomial.aeval (MvPolynomial.X 0)
        ((MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)) p) = p
      rw [hcomp]
      have harg : (fun _ : Fin 1 ↦
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
            (Polynomial.X : Polynomial ℝ)) = MvPolynomial.X := by
        funext i
        rw [Fin.eq_zero i]
        simp
      rw [harg]
      simp [MvPolynomial.aeval_def]
    rw [hq, map_zero] at hq_eval
    exact hp0 hq_eval.symm
  have hq_eval_pt (t : ℝ) : q.eval t = MvPolynomial.aeval (fun _ : Fin 1 ↦ t) p := by
    have hcomp := congrArg (· p) (MvPolynomial.comp_aeval (R := ℝ)
      (fun _ : Fin 1 ↦ Polynomial.X (R := ℝ))
      (Polynomial.aeval t))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at hcomp
    change Polynomial.eval t ((MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)) p) = _
    rw [hcomp]
    congr 2
    funext i
    simp
  have hroots : ({n : ℕ | (fun _ : Fin 1 ↦ (n : ℝ)) ∈ MvPolynomial.zeroLocus ℝ I}) ⊆
      (fun n : ℕ ↦ (n : ℝ)) ⁻¹' {t : ℝ | q.IsRoot t} := by
    intro n hn
    change q.eval (n : ℝ) = 0
    rw [hq_eval_pt]
    exact hn p hpI
  have hfin_roots : {t : ℝ | q.IsRoot t}.Finite := by
    have : {t : ℝ | q.IsRoot t} ⊆ (q.roots.toFinset : Set ℝ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0]
      exact ht
    exact (q.roots.toFinset.finite_toSet).subset this
  exact (hfin_roots.preimage Nat.cast_injective.injOn).subset hroots

/-- Negative witness: a constant sequence `n ↦ 0` is not generic in
`affineZariskiTopology ℝ (Fin 1)`. -/
theorem not_isGenericSequence_const_finOne :
    ¬ @IsGenericSequence (Fin 1 → ℝ) (affineZariskiTopology ℝ (Fin 1))
      (fun _ _ ↦ (0 : ℝ)) := by
  intro hgen
  have hcl : @IsClosed (Fin 1 → ℝ) (affineZariskiTopology ℝ (Fin 1)) {(0 : Fin 1 → ℝ)} :=
    @isClosed_singleton _ (affineZariskiTopology ℝ (Fin 1)) t1Space_affineZariski _
  have hne : ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) ≠ Set.univ := fun heq ↦ by
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) :=
      heq ▸ Set.mem_univ _
    have h10 := congrFun (Set.mem_singleton_iff.1 hmem) 0
    norm_num at h10
  have hfin := hgen {(0 : Fin 1 → ℝ)} hcl hne
  have huniv : {n : ℕ | (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))} =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end Witnesses

end AlgebraicGeometry

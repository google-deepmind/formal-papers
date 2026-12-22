module

public import PaperLib.RingTheory.Ideal.Annihilating
public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Module.Torsion.Basic

import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Ideal Classification, Annihilating Ideals, and Idempotents in Trivial Square-Zero Extensions

For a commutative ring `D` and a symmetric `D`-bimodule `M`, this module develops the complete
parametrization of all ideals of the trivial square-zero extension `TrivSqZeroExt D M` (`D ⋉ M`),
the characterization of nonzero proper ideals with nonzero annihilator when `D` is a domain and
`M` is torsion-free, the resulting cardinality comparison criterion, and the classification of
idempotents when `D` has only trivial idempotents.

Specifically:
- Every ideal `J` of `D ⋉ M` is uniquely determined by its projection `I = projIdeal J ≤ D`, its
  kernel submodule `N = kerSubmodule J ≤ M` (which satisfies `d • m ∈ N` for all `d ∈ I` and
  `m ∈ M`), and a `D`-linear map `φ : I →ₗ[D] (M ⧸ N)` via
  `J = {x | x.fst ∈ I ∧ (x.snd : M ⧸ N) = φ x.fst}`. Conversely, every such triple `(I, N, φ)`
  defines an ideal `graphIdeal I N hIN φ` with projection `I` and kernel submodule `N`, yielding a
  canonical bijection `PaperLib.TrivSqZeroExt.idealTripleEquiv`.
- When `D` is an integral domain and `M` is a torsion-free `D`-module, any ideal `J` with
  `projIdeal J ≠ ⊥` has `J.annihilator = ⊥`, so the nonzero proper ideals with nonzero annihilator
  are precisely `{graphIdeal ⊥ N _ 0 | N ≠ ⊥}`. If some nonzero proper ideal `I` of `D` and
  submodule `N` of `M` satisfy `I • M ≤ N` and
  `#{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))`, then
  `#(CommRing.annihilatingNonzeroProperIdeals (D ⋉ M)) < #(CommRing.nonzeroProperIdeals (D ⋉ M))`.
- If every idempotent of `D` is `0` or `1`, then every idempotent of `D ⋉ M` is `0` or `1`, so
  `D ⋉ M` admits no nontrivial direct product decomposition.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TrivSqZeroExt.projIdeal`: projection ideal `π(J) ≤ D` of an ideal `J` of
  `TrivSqZeroExt D M`.
- `PaperLib.TrivSqZeroExt.kerSubmodule`: kernel submodule `{m : inr m ∈ J} ≤ M` of an ideal `J` of
  `TrivSqZeroExt D M`.
- `PaperLib.TrivSqZeroExt.idealGraphHom`: canonical `D`-linear map
  `projIdeal J →ₗ[D] (M ⧸ kerSubmodule J)` encoding the coset graph of `J`.
- `PaperLib.TrivSqZeroExt.graphIdeal`: ideal of `TrivSqZeroExt D M` determined by an admissible
  triple `(I, N, φ)`.
- `PaperLib.TrivSqZeroExt.idealTripleEquiv`: canonical bijection between ideals of
  `TrivSqZeroExt D M` and triples `(I, N, φ)`.
- `PaperLib.TrivSqZeroExt.nonzeroSubmoduleEquivAnnihilatingIdeals`: bijection between nonzero
  `D`-submodules of `M` and `CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)` over a
  domain `D` and torsion-free `M`.

## Main results

- `PaperLib.TrivSqZeroExt.smul_mem_kerSubmodule`,
  `PaperLib.TrivSqZeroExt.mem_ideal_iff_idealGraphHom`,
  `PaperLib.TrivSqZeroExt.eq_idealGraphHom_of_forall_mem_iff`: compatibility `projIdeal J • M ≤
  kerSubmodule J` and unique graph characterization of ideals of `TrivSqZeroExt D M`.
- `PaperLib.TrivSqZeroExt.projIdeal_graphIdeal`, `PaperLib.TrivSqZeroExt.kerSubmodule_graphIdeal`,
  `PaperLib.TrivSqZeroExt.graphIdeal_eq_iff`, `PaperLib.TrivSqZeroExt.graphIdeal_zero_eq_prodIdeal`:
  projection and kernel recovery, fiber injectivity, and identification of `φ = 0` with
  `PaperLib.TrivSqZeroExt.prodIdeal`.
- `PaperLib.TrivSqZeroExt.annihilator_eq_bot_of_projIdeal_ne_bot`,
  `PaperLib.TrivSqZeroExt.annihilatingNonzeroProperIdeals_eq`,
  `PaperLib.TrivSqZeroExt.card_annihilatingNonzeroProperIdeals`,
  `PaperLib.TrivSqZeroExt.card_annihilating_lt_card_nonzeroProperIdeals`: annihilator vanishing for
  non-kernel ideals, classification of
  `CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)`, and general cardinality
  separation criterion.
- `PaperLib.TrivSqZeroExt.card_ideal_le_of_forall_le`: cardinality upper bound on
  `Ideal (TrivSqZeroExt D M)` from bounds on admissible pairs and homomorphism fibers.
- `PaperLib.TrivSqZeroExt.eq_zero_or_one_of_isIdempotentElem`,
  `PaperLib.TrivSqZeroExt.not_ringEquiv_prod`: idempotent rigidity and direct-product
  indecomposability of `TrivSqZeroExt D M`.

## References

- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  ISBN 978-0-521-36764-6, doi:10.1017/cbo9781139171762.
- D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics 150, Springer, New York, 1995,
  ISBN 978-0-387-94269-8, doi:10.1007/978-1-4612-5350-1.
- D. D. Anderson and M. Winders, *Idealization of a Module*, J. Commut. Algebra **1** (2009),
  no. 1, 3–56, doi:10.1216/jca-2009-1-1-3.
* Reza Nikandish, *Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals*,
  arXiv:2609.25157 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

open Cardinal

namespace PaperLib

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section IdealTripleClassification

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- The projection ideal `π(J) ≤ D` of an ideal `J` of `TrivSqZeroExt D M` along `fstHom D D M`. -/
@[expose] def projIdeal (J : Ideal (TrivSqZeroExt D M)) : Ideal D :=
  J.map (fstHom D D M).toRingHom

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.projIdeal`. -/
theorem projIdeal_def (J : Ideal (TrivSqZeroExt D M)) :
    projIdeal J = J.map (fstHom D D M).toRingHom :=
  rfl

/-- An element `d : D` lies in `projIdeal J` if and only if `(d, m) ∈ J` for some `m : M`. -/
@[grind =]
theorem mem_projIdeal_iff {J : Ideal (TrivSqZeroExt D M)} {d : D} :
    d ∈ projIdeal J ↔ ∃ m : M, inl d + inr m ∈ J := by
  rw [projIdeal_def, Ideal.mem_map_iff_of_surjective _ (fun x : D ↦ ⟨inl x, by simp⟩)]
  constructor
  · rintro ⟨x, hxJ, rfl⟩
    exact ⟨x.snd, (inl_fst_add_inr_snd_eq x).symm ▸ hxJ⟩
  · rintro ⟨m, hmJ⟩
    exact ⟨inl d + inr m, hmJ, by simp⟩

/-- The kernel submodule `{m : M | inr m ∈ J} ≤ M` of an ideal `J` of `TrivSqZeroExt D M`. -/
@[expose] def kerSubmodule (J : Ideal (TrivSqZeroExt D M)) : Submodule D M :=
  (J.restrictScalars D).comap (inrHom D M)

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.kerSubmodule`. -/
theorem kerSubmodule_def (J : Ideal (TrivSqZeroExt D M)) :
    kerSubmodule J = (J.restrictScalars D).comap (inrHom D M) :=
  rfl

/-- An element `m : M` lies in `kerSubmodule J` if and only if `inr m ∈ J`. -/
@[simp, grind =]
theorem mem_kerSubmodule_iff {J : Ideal (TrivSqZeroExt D M)} {m : M} :
    m ∈ kerSubmodule J ↔ inr m ∈ J :=
  Iff.rfl

/-- Compatibility condition `projIdeal J • M ≤ kerSubmodule J` for any ideal `J` of
`TrivSqZeroExt D M`. -/
theorem smul_mem_kerSubmodule (J : Ideal (TrivSqZeroExt D M)) {d : D}
    (hd : d ∈ projIdeal J) (m : M) : d • m ∈ kerSubmodule J := by
  obtain ⟨m₀, hm₀⟩ := mem_projIdeal_iff.mp hd
  rw [mem_kerSubmodule_iff]
  have hprod : (inr m : TrivSqZeroExt D M) * (inl d + inr m₀) = inr (d • m) := by
    ext <;> simp [op_smul_eq_smul]
  rw [← hprod]
  exact J.mul_mem_left (inr m) hm₀

/-- The canonical `D`-linear map `projIdeal J →ₗ[D] (M ⧸ kerSubmodule J)` associated to an ideal
`J` of `TrivSqZeroExt D M`, sending `d ∈ projIdeal J` to `m + kerSubmodule J` whenever
`inl d + inr m ∈ J`. -/
@[expose] noncomputable def idealGraphHom (J : Ideal (TrivSqZeroExt D M)) :
    projIdeal J →ₗ[D] (M ⧸ kerSubmodule J) where
  toFun d := Submodule.Quotient.mk (Classical.choose (mem_projIdeal_iff.mp d.property))
  map_add' d₁ d₂ := by
    have h1 := Classical.choose_spec (mem_projIdeal_iff.mp d₁.property)
    have h2 := Classical.choose_spec (mem_projIdeal_iff.mp d₂.property)
    have h12 := Classical.choose_spec (mem_projIdeal_iff.mp (d₁ + d₂).property)
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, mem_kerSubmodule_iff]
    have hsub : (inr (Classical.choose (mem_projIdeal_iff.mp (d₁ + d₂).property) -
        (Classical.choose (mem_projIdeal_iff.mp d₁.property) +
          Classical.choose (mem_projIdeal_iff.mp d₂.property))) : TrivSqZeroExt D M) =
        (inl (d₁ + d₂).val + inr (Classical.choose (mem_projIdeal_iff.mp (d₁ + d₂).property))) -
          ((inl d₁.val + inr (Classical.choose (mem_projIdeal_iff.mp d₁.property))) +
            (inl d₂.val + inr (Classical.choose (mem_projIdeal_iff.mp d₂.property)))) := by
      ext <;> simp
    rw [hsub]
    exact J.sub_mem h12 (J.add_mem h1 h2)
  map_smul' a d := by
    have h1 := Classical.choose_spec (mem_projIdeal_iff.mp d.property)
    have had := Classical.choose_spec (mem_projIdeal_iff.mp (a • d).property)
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      mem_kerSubmodule_iff]
    have hmul : (inl a : TrivSqZeroExt D M) *
        (inl d.val + inr (Classical.choose (mem_projIdeal_iff.mp d.property))) =
        inl (a * d.val) + inr (a • Classical.choose (mem_projIdeal_iff.mp d.property)) := by
      ext <;> simp
    have hsub : (inr (Classical.choose (mem_projIdeal_iff.mp (a • d).property) -
        a • Classical.choose (mem_projIdeal_iff.mp d.property)) : TrivSqZeroExt D M) =
        (inl (a • d).val + inr (Classical.choose (mem_projIdeal_iff.mp (a • d).property))) -
          (inl a * (inl d.val + inr (Classical.choose (mem_projIdeal_iff.mp d.property)))) := by
      rw [hmul]
      ext <;> simp
    rw [hsub]
    exact J.sub_mem had (J.mul_mem_left (inl a) h1)

/-- Evaluating `idealGraphHom J` on `d ∈ projIdeal J` via any witness `inl d + inr m ∈ J`. -/
theorem idealGraphHom_apply_of_mem {J : Ideal (TrivSqZeroExt D M)} {d : D}
    (hd : d ∈ projIdeal J) {m : M} (hm : inl d + inr m ∈ J) :
    idealGraphHom J ⟨d, hd⟩ = Submodule.Quotient.mk m := by
  change Submodule.Quotient.mk (Classical.choose (mem_projIdeal_iff.mp hd)) =
    Submodule.Quotient.mk m
  rw [Submodule.Quotient.eq, mem_kerSubmodule_iff]
  have hsub : (inr (Classical.choose (mem_projIdeal_iff.mp hd) - m) : TrivSqZeroExt D M) =
      (inl d + inr (Classical.choose (mem_projIdeal_iff.mp hd))) - (inl d + inr m) := by
    ext <;> simp
  rw [hsub]
  exact J.sub_mem (Classical.choose_spec (mem_projIdeal_iff.mp hd)) hm

/-- Membership characterization of an ideal `J` of `TrivSqZeroExt D M` in terms of `projIdeal J`,
`kerSubmodule J`, and `idealGraphHom J`. -/
theorem mem_ideal_iff_idealGraphHom (J : Ideal (TrivSqZeroExt D M)) (x : TrivSqZeroExt D M) :
    x ∈ J ↔
      ∃ hx : x.fst ∈ projIdeal J, Submodule.Quotient.mk x.snd = idealGraphHom J ⟨x.fst, hx⟩ := by
  constructor
  · intro hxJ
    have hx : x.fst ∈ projIdeal J :=
      mem_projIdeal_iff.mpr ⟨x.snd, (inl_fst_add_inr_snd_eq x).symm ▸ hxJ⟩
    refine ⟨hx, ?_⟩
    rw [idealGraphHom_apply_of_mem hx ((inl_fst_add_inr_snd_eq x).symm ▸ hxJ)]
  · rintro ⟨hx, hq⟩
    obtain ⟨m₀, hm₀⟩ := mem_projIdeal_iff.mp hx
    rw [idealGraphHom_apply_of_mem hx hm₀, Submodule.Quotient.eq, mem_kerSubmodule_iff] at hq
    have hx_eq : x = (inl x.fst + inr m₀) + inr (x.snd - m₀) := by
      ext <;> simp
    rw [hx_eq]
    exact J.add_mem hm₀ hq

/-- Uniqueness of the `D`-linear map `φ : projIdeal J →ₗ[D] (M ⧸ kerSubmodule J)` representing an
ideal `J` of `TrivSqZeroExt D M`. -/
theorem eq_idealGraphHom_of_forall_mem_iff (J : Ideal (TrivSqZeroExt D M))
    (φ : projIdeal J →ₗ[D] (M ⧸ kerSubmodule J))
    (hφ : ∀ x : TrivSqZeroExt D M,
      x ∈ J ↔ ∃ hx : x.fst ∈ projIdeal J, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩) :
    φ = idealGraphHom J := by
  ext ⟨d, hd⟩
  obtain ⟨m, hm⟩ := mem_projIdeal_iff.mp hd
  obtain ⟨hx, hq⟩ := (hφ (inl d + inr m)).mp hm
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at hq
  rw [← hq, idealGraphHom_apply_of_mem hd hm]

/-- The ideal `graphIdeal I N hIN φ` of `TrivSqZeroExt D M` attached to an ideal `I ≤ D`, a
submodule `N ≤ M` satisfying `∀ d ∈ I, ∀ m : M, d • m ∈ N`, and a `D`-linear map
`φ : I →ₗ[D] (M ⧸ N)`, consisting of all `(d, m)` with `d ∈ I` and `m + N = φ d`. -/
@[expose] def graphIdeal (I : Ideal D) (N : Submodule D M) (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (φ : I →ₗ[D] (M ⧸ N)) : Ideal (TrivSqZeroExt D M) where
  carrier := {x | ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩}
  zero_mem' := ⟨I.zero_mem, by
    have h0 : (⟨(0 : TrivSqZeroExt D M).fst, I.zero_mem⟩ : I) = 0 := Subtype.ext rfl
    rw [h0, map_zero, snd_zero, Submodule.Quotient.mk_zero]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨I.add_mem ha1 hb1, ?_⟩
    rw [snd_add, Submodule.Quotient.mk_add, ha2, hb2]
    exact (map_add φ ⟨a.fst, ha1⟩ ⟨b.fst, hb1⟩).symm
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨I.mul_mem_left c.fst hx1, ?_⟩
    change Submodule.Quotient.mk (c.fst • x.snd + MulOpposite.op x.fst • c.snd) =
      φ ⟨c.fst * x.fst, I.mul_mem_left c.fst hx1⟩
    rw [op_smul_eq_smul, Submodule.Quotient.mk_add]
    have hzero : (Submodule.Quotient.mk (x.fst • c.snd) : M ⧸ N) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr (hIN x.fst hx1 c.snd)
    rw [hzero, add_zero, Submodule.Quotient.mk_smul, hx2, ← map_smul]
    rfl

/-- Definitional carrier characterization of `PaperLib.TrivSqZeroExt.graphIdeal`. -/
theorem graphIdeal_def (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) (φ : I →ₗ[D] (M ⧸ N)) :
    (graphIdeal I N hIN φ : Set (TrivSqZeroExt D M)) =
      {x | ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩} :=
  rfl

/-- Membership characterization of `PaperLib.TrivSqZeroExt.graphIdeal`. -/
@[grind =]
theorem mem_graphIdeal_iff {I : Ideal D} {N : Submodule D M}
    {hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N} {φ : I →ₗ[D] (M ⧸ N)} {x : TrivSqZeroExt D M} :
    x ∈ graphIdeal I N hIN φ ↔ ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩ :=
  Iff.rfl

/-- The projection ideal `projIdeal (graphIdeal I N hIN φ)` equals `I`. -/
@[simp]
theorem projIdeal_graphIdeal (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) (φ : I →ₗ[D] (M ⧸ N)) :
    projIdeal (graphIdeal I N hIN φ) = I := by
  ext d
  rw [mem_projIdeal_iff]
  constructor
  · rintro ⟨m, hx, _⟩
    simpa using hx
  · intro hd
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective N (φ ⟨d, hd⟩)
    exact ⟨m, by simpa using hd, by simpa using hm⟩

/-- The kernel submodule `kerSubmodule (graphIdeal I N hIN φ)` equals `N`. -/
@[simp]
theorem kerSubmodule_graphIdeal (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) (φ : I →ₗ[D] (M ⧸ N)) :
    kerSubmodule (graphIdeal I N hIN φ) = N := by
  ext m
  rw [mem_kerSubmodule_iff, mem_graphIdeal_iff]
  constructor
  · rintro ⟨hx, hq⟩
    have hzero : (⟨(inr m : TrivSqZeroExt D M).fst, hx⟩ : I) = 0 := Subtype.ext rfl
    rw [hzero, map_zero, snd_inr, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  · intro hm
    refine ⟨by simp, ?_⟩
    have hzero : (⟨(inr m : TrivSqZeroExt D M).fst, by simp⟩ : I) = 0 := Subtype.ext rfl
    rw [hzero, map_zero, snd_inr, Submodule.Quotient.mk_eq_zero]
    exact hm

/-- Reconstructing an ideal `J` of `TrivSqZeroExt D M` from `(projIdeal J, kerSubmodule J,
idealGraphHom J)` recovers `J`. -/
theorem graphIdeal_projIdeal_kerSubmodule_idealGraphHom (J : Ideal (TrivSqZeroExt D M)) :
    graphIdeal (projIdeal J) (kerSubmodule J)
      (fun _ hd m ↦ smul_mem_kerSubmodule J hd m) (idealGraphHom J) = J := by
  ext x
  rw [mem_graphIdeal_iff, ← mem_ideal_iff_idealGraphHom]

/-- For fixed `I` and `N`, `graphIdeal I N hIN φ = graphIdeal I N hIN ψ` if and only if `φ = ψ`. -/
theorem graphIdeal_eq_iff {I : Ideal D} {N : Submodule D M}
    {hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N} {φ ψ : I →ₗ[D] (M ⧸ N)} :
    graphIdeal I N hIN φ = graphIdeal I N hIN ψ ↔ φ = ψ := by
  constructor
  · intro h
    ext ⟨d, hd⟩
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective N (φ ⟨d, hd⟩)
    have hmem : inl d + inr m ∈ graphIdeal I N hIN φ :=
      ⟨by simpa using hd, by simpa using hm⟩
    rw [h, mem_graphIdeal_iff] at hmem
    obtain ⟨hx, hq⟩ := hmem
    have hsub : (⟨(inl d + inr m).fst, hx⟩ : I) = ⟨d, hd⟩ := Subtype.ext (by simp)
    rw [hsub, snd_add, snd_inl, snd_inr, zero_add] at hq
    exact hm.symm.trans hq
  · rintro rfl
    rfl

/-- Injectivity of `φ ↦ graphIdeal I N hIN φ` for fixed `I` and `N`. -/
theorem graphIdeal_inj {I : Ideal D} {N : Submodule D M}
    {hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N} {φ ψ : I →ₗ[D] (M ⧸ N)}
    (h : graphIdeal I N hIN φ = graphIdeal I N hIN ψ) : φ = ψ :=
  graphIdeal_eq_iff.mp h

omit [Module Dᵐᵒᵖ M] [IsCentralScalar D M] in
private lemma sigma_triple_ext
    {p₁ p₂ : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2}}
    (hp₁ : p₁.val.1 = p₂.val.1) (hp₂ : p₁.val.2 = p₂.val.2)
    {φ₁ : p₁.val.1 →ₗ[D] (M ⧸ p₁.val.2)} {φ₂ : p₂.val.1 →ₗ[D] (M ⧸ p₂.val.2)}
    (hφ : ∀ (d : D) (h₁ : d ∈ p₁.val.1) (h₂ : d ∈ p₂.val.1) (m : M),
      Submodule.Quotient.mk m = φ₂ ⟨d, h₂⟩ → Submodule.Quotient.mk m = φ₁ ⟨d, h₁⟩) :
    (⟨p₁, φ₁⟩ : Σ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
      (↥p.val.1 →ₗ[D] (M ⧸ p.val.2))) = ⟨p₂, φ₂⟩ := by
  have hp : p₁ = p₂ := Subtype.ext (Prod.ext hp₁ hp₂)
  subst hp
  congr 1
  ext ⟨d, hd⟩
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective p₁.val.2 (φ₂ ⟨d, hd⟩)
  exact (hφ d hd hd m hm).symm.trans hm

/-- The complete bijection between ideals of `TrivSqZeroExt D M` and triples `(I, N, φ)` with
`I : Ideal D`, `N : Submodule D M`, `∀ d ∈ I, ∀ m : M, d • m ∈ N`, and
`φ : I →ₗ[D] (M ⧸ N)`. -/
@[expose] noncomputable def idealTripleEquiv :
    Ideal (TrivSqZeroExt D M) ≃
      Σ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
        (↥p.val.1 →ₗ[D] (M ⧸ p.val.2)) where
  toFun J := ⟨⟨(projIdeal J, kerSubmodule J), fun _ hd m ↦ smul_mem_kerSubmodule J hd m⟩,
    idealGraphHom J⟩
  invFun t := graphIdeal t.1.val.1 t.1.val.2 t.1.property t.2
  left_inv J := graphIdeal_projIdeal_kerSubmodule_idealGraphHom J
  right_inv t := by
    rcases t with ⟨⟨⟨I, N⟩, hIN⟩, φ⟩
    let J := graphIdeal I N hIN φ
    refine sigma_triple_ext (projIdeal_graphIdeal I N hIN φ)
      (kerSubmodule_graphIdeal I N hIN φ) fun d hd₁ hd₂ m hm ↦ ?_
    have hmem : inl d + inr m ∈ J := ⟨by simpa using hd₂, by simpa using hm⟩
    exact (idealGraphHom_apply_of_mem hd₁ hmem).symm

/-- When `φ = 0`, `graphIdeal I N hIN 0` coincides with the split (homogeneous) ideal
`prodIdeal I N hIN`. -/
theorem graphIdeal_zero_eq_prodIdeal (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) :
    graphIdeal I N hIN 0 = prodIdeal I N hIN := by
  ext x
  simp [mem_graphIdeal_iff, Submodule.Quotient.mk_eq_zero]

end IdealTripleClassification

section AnnihilatingIdeals

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- Over an integral domain `D` and a torsion-free `D`-module `M`, any ideal `J` of
`TrivSqZeroExt D M` whose projection `projIdeal J` onto `D` is nonzero has trivial annihilator
`J.annihilator = ⊥`. -/
theorem annihilator_eq_bot_of_projIdeal_ne_bot [IsDomain D] [Module.IsTorsionFree D M]
    {J : Ideal (TrivSqZeroExt D M)} (hJ : projIdeal J ≠ ⊥) :
    J.annihilator = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨m, hm⟩ := mem_projIdeal_iff.mp hd
  have hmul : y * (inl d + inr m) = 0 := by
    rw [← smul_eq_mul]
    exact Submodule.mem_annihilator.mp hy (inl d + inr m) hm
  have hfst : y.fst * d = 0 := by
    simpa using congrArg fst hmul
  have hyfst : y.fst = 0 := (mul_eq_zero.mp hfst).resolve_right hd0
  have hsnd : d • y.snd = 0 := by
    have h0 := congrArg snd hmul
    simp only [snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
      op_smul_eq_smul, hyfst, zero_smul, snd_zero] at h0
    exact h0
  have hysnd : y.snd = 0 := (smul_eq_zero.mp hsnd).resolve_left hd0
  rw [Ideal.mem_bot]
  exact ext hyfst hysnd

omit [Module Dᵐᵒᵖ M] [IsCentralScalar D M] in
/-- Compatibility condition `(⊥ : Ideal D) • M ≤ N` for any `D`-submodule `N` of `M`. -/
theorem bot_smul_mem (N : Submodule D M) :
    ∀ d ∈ (⊥ : Ideal D), ∀ m : M, d • m ∈ N := by
  intro d hd m
  rw [Ideal.mem_bot.mp hd, zero_smul]
  exact N.zero_mem

/-- Every element `inr m` annihilates `graphIdeal ⊥ N (bot_smul_mem N) 0`. -/
theorem inr_mem_annihilator_graphIdeal_bot (N : Submodule D M) (m : M) :
    (inr m : TrivSqZeroExt D M) ∈ (graphIdeal ⊥ N (bot_smul_mem N) 0).annihilator := by
  rw [Submodule.mem_annihilator]
  intro x hx
  obtain ⟨hx0, _⟩ := mem_graphIdeal_iff.mp hx
  rw [Ideal.mem_bot] at hx0
  rw [smul_eq_mul]
  ext <;> simp [hx0]

/-- Over a domain `D`, for any nonzero `D`-submodule `N` of `M`, the ideal
`graphIdeal ⊥ N (bot_smul_mem N) 0` belongs to
`CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)`. -/
theorem graphIdeal_bot_mem_annihilatingNonzeroProperIdeals [IsDomain D] {N : Submodule D M}
    (hN : N ≠ ⊥) :
    graphIdeal ⊥ N (bot_smul_mem N) 0 ∈
      CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    apply hN
    rw [eq_bot_iff]
    intro n hn
    have hmem : (inr n : TrivSqZeroExt D M) ∈ graphIdeal ⊥ N (bot_smul_mem N) 0 :=
      ⟨by simp, by simp [(Submodule.Quotient.mk_eq_zero N).mpr hn]⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact (Submodule.mem_bot D).mpr (by simpa using congrArg (snd : TrivSqZeroExt D M → M) hmem)
  · intro htop
    have h1 : (1 : TrivSqZeroExt D M) ∈ graphIdeal ⊥ N (bot_smul_mem N) 0 :=
      htop ▸ Submodule.mem_top
    obtain ⟨h10, _⟩ := mem_graphIdeal_iff.mp h1
    rw [fst_one, Ideal.mem_bot] at h10
    exact one_ne_zero h10
  · obtain ⟨n, -, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    intro hann
    have hmem := inr_mem_annihilator_graphIdeal_bot N n
    rw [hann, Ideal.mem_bot] at hmem
    exact hn0 (by simpa using congrArg (snd : TrivSqZeroExt D M → M) hmem)

/-- Over an integral domain `D` and a torsion-free `D`-module `M`, the nonzero proper ideals of
`TrivSqZeroExt D M` with nonzero annihilator are precisely
`{graphIdeal ⊥ N (bot_smul_mem N) 0 | N ≠ ⊥}`. -/
theorem annihilatingNonzeroProperIdeals_eq [IsDomain D] [Module.IsTorsionFree D M] :
    CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M) =
      {J | ∃ N : Submodule D M, N ≠ ⊥ ∧ J = graphIdeal ⊥ N (bot_smul_mem N) 0} := by
  ext J
  constructor
  · rintro ⟨hJbot, _, hJann⟩
    have hproj : projIdeal J = ⊥ :=
      by_contra fun hne ↦ hJann (annihilator_eq_bot_of_projIdeal_ne_bot hne)
    refine ⟨kerSubmodule J, ?_, ?_⟩
    · intro hNbot
      apply hJbot
      rw [eq_bot_iff]
      intro x hx
      have hmem : (inl x.fst + inr x.snd : TrivSqZeroExt D M) ∈ J :=
        (inl_fst_add_inr_snd_eq x).symm ▸ hx
      have hfst : x.fst = 0 :=
        Ideal.mem_bot.mp (hproj ▸ mem_projIdeal_iff.mpr ⟨x.snd, hmem⟩)
      have hsnd : x.snd = 0 := by
        have hmem_ker : x.snd ∈ kerSubmodule J := by
          rw [mem_kerSubmodule_iff]
          have hxr : inr x.snd = x := by ext <;> simp [hfst]
          exact hxr ▸ hx
        rwa [hNbot, Submodule.mem_bot] at hmem_ker
      rw [Ideal.mem_bot]
      exact ext hfst hsnd
    · ext x
      rw [mem_graphIdeal_iff]
      constructor
      · intro hx
        have hmem : (inl x.fst + inr x.snd : TrivSqZeroExt D M) ∈ J :=
          (inl_fst_add_inr_snd_eq x).symm ▸ hx
        have hfst : x.fst = 0 :=
          Ideal.mem_bot.mp (hproj ▸ mem_projIdeal_iff.mpr ⟨x.snd, hmem⟩)
        refine ⟨by simpa using hfst, ?_⟩
        simp only [LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, mem_kerSubmodule_iff]
        have hxr : inr x.snd = x := by ext <;> simp [hfst]
        exact hxr ▸ hx
      · rintro ⟨hx0, hq⟩
        have hfst : x.fst = 0 := Ideal.mem_bot.mp hx0
        simp only [LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, mem_kerSubmodule_iff] at hq
        have hxr : inr x.snd = x := by ext <;> simp [hfst]
        exact hxr ▸ hq
  · rintro ⟨N, hN, rfl⟩
    exact graphIdeal_bot_mem_annihilatingNonzeroProperIdeals hN

/-- Explicit bijection between nonzero `D`-submodules of `M` and
`CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)` when `D` is a domain and `M` is
torsion-free. -/
@[expose] noncomputable def nonzeroSubmoduleEquivAnnihilatingIdeals
    [IsDomain D] [Module.IsTorsionFree D M] :
    {N : Submodule D M // N ≠ ⊥} ≃
      CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M) where
  toFun N := ⟨graphIdeal ⊥ N.val (bot_smul_mem N.val) 0,
    graphIdeal_bot_mem_annihilatingNonzeroProperIdeals N.property⟩
  invFun J := ⟨kerSubmodule J.val, by
    obtain ⟨N, hN, hJN⟩ := (annihilatingNonzeroProperIdeals_eq (D := D) (M := M)).subset J.property
    have hker : kerSubmodule J.val = N := by rw [hJN, kerSubmodule_graphIdeal]
    exact hker ▸ hN⟩
  left_inv N := Subtype.ext (kerSubmodule_graphIdeal ⊥ N.val (bot_smul_mem N.val) 0)
  right_inv J := by
    obtain ⟨N, _, hJN⟩ := (annihilatingNonzeroProperIdeals_eq (D := D) (M := M)).subset J.property
    have hker : kerSubmodule J.val = N := by rw [hJN, kerSubmodule_graphIdeal]
    ext1
    dsimp only
    nth_rw 2 [hJN]
    rw [← hker]

/-- Cardinality of `CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)` over a domain
`D` and torsion-free `D`-module `M`. -/
theorem card_annihilatingNonzeroProperIdeals [IsDomain D] [Module.IsTorsionFree D M] :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) =
      Cardinal.lift.{u} #{N : Submodule D M // N ≠ ⊥} := by
  have h := (Cardinal.lift_mk_eq'.mpr
    ⟨nonzeroSubmoduleEquivAnnihilatingIdeals (D := D) (M := M)⟩).symm
  rw [← Cardinal.lift_umax.{max u v, v}, Cardinal.lift_id] at h
  exact h.trans (congrFun Cardinal.lift_umax.{v, u} _)

/-- When `I : Ideal D` is nonzero and proper (`I ≠ ⊥` and `I ≠ ⊤`), every `graphIdeal I N hIN φ`
is a nonzero proper ideal of `TrivSqZeroExt D M`. -/
theorem graphIdeal_mem_nonzeroProperIdeals {I : Ideal D} {N : Submodule D M}
    (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (φ : I →ₗ[D] (M ⧸ N)) :
    graphIdeal I N hIN φ ∈ CommRing.nonzeroProperIdeals (TrivSqZeroExt D M) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    apply hI_bot
    rw [← projIdeal_graphIdeal I N hIN φ, hbot]
    simp [projIdeal]
  · intro htop
    apply hI_top
    rw [← projIdeal_graphIdeal I N hIN φ, htop, projIdeal, Ideal.map_top]

/-- General cardinality comparison criterion for `TrivSqZeroExt D M`: if `D` is a domain, `M` is
torsion-free, `I` is a nonzero proper ideal of `D`, `N` is a submodule of `M` with
`∀ d ∈ I, ∀ m : M, d • m ∈ N`, and
`Cardinal.lift.{u} #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))`, then
`#(CommRing.annihilatingNonzeroProperIdeals (D ⋉ M)) < #(CommRing.nonzeroProperIdeals (D ⋉ M))`.
-/
theorem card_annihilating_lt_card_nonzeroProperIdeals [IsDomain D] [Module.IsTorsionFree D M]
    (I : Ideal D) (N : Submodule D M) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (hcard : Cardinal.lift.{u} #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) <
      #(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M)) := by
  rw [card_annihilatingNonzeroProperIdeals]
  refine hcard.trans_le ?_
  have hinj : Function.Injective (fun φ : I →ₗ[D] (M ⧸ N) ↦
      (⟨graphIdeal I N hIN φ, graphIdeal_mem_nonzeroProperIdeals hI_bot hI_top hIN φ⟩ :
        CommRing.nonzeroProperIdeals (TrivSqZeroExt D M))) := by
    intro φ ψ h
    exact graphIdeal_inj (hIN := hIN) (Subtype.ext_iff.mp h)
  exact Cardinal.mk_le_of_injective hinj

end AnnihilatingIdeals

section SameUniverse

variable {D M : Type u} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- Same-universe cardinality of `CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)`
over a domain `D` and torsion-free `D`-module `M`. -/
theorem card_annihilatingNonzeroProperIdeals' [IsDomain D] [Module.IsTorsionFree D M] :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) =
      #{N : Submodule D M // N ≠ ⊥} :=
  Cardinal.mk_congr (nonzeroSubmoduleEquivAnnihilatingIdeals (D := D) (M := M)).symm

/-- Same-universe cardinality comparison criterion for `TrivSqZeroExt D M`. -/
theorem card_annihilating_lt_card_nonzeroProperIdeals' [IsDomain D] [Module.IsTorsionFree D M]
    (I : Ideal D) (N : Submodule D M) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (hcard : #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) <
      #(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M)) :=
  card_annihilating_lt_card_nonzeroProperIdeals I N hI_bot hI_top hIN (by simpa using hcard)

/-- Cardinality upper bound on `Ideal (TrivSqZeroExt D M)` from bounds on the admissible pair
index set and each linear-homomorphism fiber. -/
theorem card_ideal_le_of_forall_le {a b : Cardinal.{u}}
    (hp : #{p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2} ≤ a)
    (hf : ∀ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
      #(↥p.val.1 →ₗ[D] (M ⧸ p.val.2)) ≤ b) :
    #(Ideal (TrivSqZeroExt D M)) ≤ a * b := by
  rw [Cardinal.mk_congr (idealTripleEquiv (D := D) (M := M)), Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ ↦ b) hf).trans ?_
  rw [Cardinal.sum_const']
  exact mul_le_mul' hp le_rfl

end SameUniverse

section Idempotents

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- If every idempotent of `D` is `0` or `1`, then every idempotent of `TrivSqZeroExt D M` is `0` or
`1`. -/
theorem eq_zero_or_one_of_isIdempotentElem
    (hid : ∀ a : D, IsIdempotentElem a → a = 0 ∨ a = 1)
    (e : TrivSqZeroExt D M) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have hfst : IsIdempotentElem e.fst := by
    simpa [IsIdempotentElem] using congrArg fst he
  have hsnd : e.fst • e.snd + e.fst • e.snd = e.snd := by
    have h0 := congrArg snd he
    simpa [IsIdempotentElem, op_smul_eq_smul] using h0
  rcases hid e.fst hfst with ha0 | ha1
  · left
    have hm : e.snd = 0 := by
      simpa [ha0, zero_smul, add_zero] using hsnd.symm
    exact ext ha0 hm
  · right
    have hm : e.snd = 0 := by
      rw [ha1, one_smul] at hsnd
      exact (add_left_cancel (a := e.snd) (by simpa using hsnd)).symm
    exact ext ha1 hm

/-- If every idempotent of `D` is `0` or `1` (for instance when `D` is an integral domain or a
local ring), then `TrivSqZeroExt D M` admits no nontrivial direct product decomposition. -/
theorem not_ringEquiv_prod
    (hid : ∀ a : D, IsIdempotentElem a → a = 0 ∨ a = 1)
    {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (TrivSqZeroExt D M ≃+* A × B) :=
  CommRing.not_ringEquiv_prod_of_isIdempotentElem_eq_zero_or_one
    (eq_zero_or_one_of_isIdempotentElem hid)

end Idempotents

end TrivSqZeroExt

end PaperLib

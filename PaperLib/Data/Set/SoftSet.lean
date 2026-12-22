/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Order

/-!
# Soft Sets and Extended Operations

This module defines Molodtsov's soft sets (`PaperLib.Set.SoftSet U E`) over a universe `U` and
parameter carrier `E` as pairs consisting of a parameter subset `domain : Set E` and an
approximation map `approx : domain → Set U`, together with evaluation (`PaperLib.Set.SoftSet.eval`),
the null soft set (`PaperLib.Set.SoftSet.null`), the absolute soft set
(`PaperLib.Set.SoftSet.absolute`), domain restriction (`PaperLib.Set.SoftSet.restrict`), and the
extended intersection (`PaperLib.Set.SoftSet.extInter`) of Ali–Feng–Liu–Min–Shabir. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Set.SoftSet`: a soft set `(F, A)` over universe `U : Type u` with parameter subset
  `domain : Set E` (`E : Type v`) and mapping `approx : domain → Set U`.
- `PaperLib.Set.SoftSet.eval`: parameterwise evaluation of a soft set.
- `PaperLib.Set.SoftSet.null`, `PaperLib.Set.SoftSet.IsNull`: the null soft set `(∅, A)` assigning
  `∅` to every parameter `e ∈ A`, and its characterizing predicate.
- `PaperLib.Set.SoftSet.absolute`, `PaperLib.Set.SoftSet.IsAbsolute`: the absolute soft set
  `(U, A)` assigning `Set.univ` to every `e ∈ A`, and its characterizing predicate.
- `PaperLib.Set.SoftSet.restrict`: projection/restriction `(F, A)^{\downarrow B}` to a subset
  `B ⊆ A`.
- `PaperLib.Set.SoftSet.extInter`: extended intersection `(F, A) \sqcap_\varepsilon (G, B)` on
  `A ∪ B`.

## Main results

- `PaperLib.Set.SoftSet.ext`, `PaperLib.Set.SoftSet.eq_iff`: extensionality and equality
  characterization for soft sets.
- `PaperLib.Set.SoftSet.isNull_iff`, `PaperLib.Set.SoftSet.isAbsolute_iff`: characterizations of
  null and absolute soft sets.
- `PaperLib.Set.SoftSet.restrict_self`, `PaperLib.Set.SoftSet.restrict_restrict`,
  `PaperLib.Set.SoftSet.restrict_absolute`: functoriality and invariance of restriction.
- `PaperLib.Set.SoftSet.extInter_comm`, `PaperLib.Set.SoftSet.extInter_assoc`,
  `PaperLib.Set.SoftSet.absolute_extInter`, `PaperLib.Set.SoftSet.extInter_absolute`:
  commutativity, associativity, and neutral elements for extended intersection.
- `PaperLib.Set.SoftSet.restrict_extInter`, `PaperLib.Set.SoftSet.restrict_extInter_left`,
  `PaperLib.Set.SoftSet.extInter_restrict`: distributivity and idempotency relating restriction
  and extended intersection.

## References

* D. Molodtsov, *Soft set theory—first results*, Comput. Math. Appl. **37** (1999), no. 4–5,
  19–31.
* P. K. Maji, R. Biswas, and A. R. Roy, *Soft set theory*, Comput. Math. Appl. **45** (2003),
  no. 4–5, 555–562.
* M. I. Ali, F. Feng, X. Liu, W. K. Min, and M. Shabir, *On some new operations in soft set
  theory*, Comput. Math. Appl. **57** (2009), no. 9, 1547–1553.
* Xuechong Guan, Yongming Li, *Information algebra system of soft sets*, arXiv:1201.2980 (2012)
  (source licensed under CC BY 3.0).

## Tags

soft set, extended intersection, domain restriction, null soft set, absolute soft set
-/

public section

universe u v

namespace PaperLib.Set

open _root_.Set

/-- A *soft set* `(F, A)` over universe `U` and parameter set `E` consists of a subset
`domain : Set E` of parameters and a mapping `approx : domain → Set U` assigning to each
parameter `e ∈ domain` its set of approximate elements in `U`. -/
structure SoftSet (U : Type u) (E : Type v) where
  /-- Parameter subset `A ⊆ E`. -/
  domain : Set E
  /-- Parameterized family `F : A → Set U`. -/
  approx : domain → Set U

namespace SoftSet

variable {U : Type u} {E : Type v}

/-- Extensionality for soft sets: two soft sets are equal iff they have the same domain and equal
approximation values on every shared parameter. -/
@[ext]
theorem ext {S T : SoftSet U E} (hdom : S.domain = T.domain)
    (hmap : ∀ (e : E) (heS : e ∈ S.domain) (heT : e ∈ T.domain),
      S.approx ⟨e, heS⟩ = T.approx ⟨e, heT⟩) : S = T := by
  rcases S with ⟨A, F⟩
  rcases T with ⟨B, G⟩
  dsimp at hdom hmap
  subst hdom
  congr 1
  funext ⟨e, he⟩
  exact hmap e he he

/-- Evaluate a soft set `S` at a parameter `e : E` along with proof `he : e ∈ S.domain`. -/
def eval (S : SoftSet U E) (e : E) (he : e ∈ S.domain) : Set U :=
  S.approx ⟨e, he⟩

/-- Unfolding equation for `PaperLib.Set.SoftSet.eval`. -/
theorem eval_def (S : SoftSet U E) (e : E) (he : e ∈ S.domain) :
    S.eval e he = S.approx ⟨e, he⟩ := by rfl

@[simp]
theorem eval_mk (A : Set E) (F : A → Set U) (e : E) (he : e ∈ A) :
    (⟨A, F⟩ : SoftSet U E).eval e he = F ⟨e, he⟩ := by rfl

/-- Characterization of soft set equality via domain equality and pointwise equality on shared
parameters. -/
theorem eq_iff {S T : SoftSet U E} :
    S = T ↔ S.domain = T.domain ∧
      ∀ (e : E) (heS : e ∈ S.domain) (heT : e ∈ T.domain),
        S.approx ⟨e, heS⟩ = T.approx ⟨e, heT⟩ :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ _ ↦ rfl⟩, fun ⟨hd, hm⟩ ↦ ext hd hm⟩

/-- The null soft set `(∅, A)` over `U` with parameter subset `A ⊆ E`, mapping every parameter
in `A` to `∅ : Set U`. -/
def null (U : Type u) {E : Type v} (A : Set E) : SoftSet U E where
  domain := A
  approx _ := ∅

@[simp]
theorem domain_null (A : Set E) : (null U A).domain = A := by rfl

@[simp]
theorem approx_null (A : Set E) (e : E) (he : e ∈ (null U A).domain) :
    (null U A).approx ⟨e, he⟩ = ∅ := by rfl

/-- Predicate characterizing when a soft set `S` is a null soft set (assigning `∅` everywhere on its
domain). -/
def IsNull (S : SoftSet U E) : Prop := ∀ e : S.domain, S.approx e = ∅

/-- Unfolding equation for `PaperLib.Set.SoftSet.IsNull`. -/
theorem isNull_def (S : SoftSet U E) : S.IsNull = (∀ e : S.domain, S.approx e = ∅) := by rfl

@[simp]
theorem isNull_null (A : Set E) : (null U A).IsNull := by
  intro _
  rfl

/-- A soft set is null iff it equals the canonical null soft set on its domain. -/
theorem isNull_iff {S : SoftSet U E} : S.IsNull ↔ S = null U S.domain := by
  refine ⟨fun h ↦ ext rfl fun e heS _ ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
  · rw [approx_null]
    exact h ⟨e, heS⟩
  · have h1 := (eq_iff.mp h).2 e he ((eq_iff.mp h).1 ▸ he)
    rwa [approx_null] at h1

/-- The absolute soft set `Ã` over `U` with parameter subset `A ⊆ E`, mapping every parameter
in `A` to `Set.univ : Set U`. -/
def absolute (U : Type u) {E : Type v} (A : Set E) : SoftSet U E where
  domain := A
  approx _ := Set.univ

@[simp]
theorem domain_absolute (A : Set E) : (absolute U A).domain = A := by rfl

@[simp]
theorem approx_absolute (A : Set E) (e : E) (he : e ∈ (absolute U A).domain) :
    (absolute U A).approx ⟨e, he⟩ = Set.univ := by rfl

/-- Predicate characterizing when a soft set `S` is an absolute soft set (assigning `Set.univ`
everywhere on its domain). -/
def IsAbsolute (S : SoftSet U E) : Prop := ∀ e : S.domain, S.approx e = Set.univ

/-- Unfolding equation for `PaperLib.Set.SoftSet.IsAbsolute`. -/
theorem isAbsolute_def (S : SoftSet U E) :
    S.IsAbsolute = (∀ e : S.domain, S.approx e = Set.univ) := by rfl

@[simp]
theorem isAbsolute_absolute (A : Set E) : (absolute U A).IsAbsolute := by
  intro _
  rfl

/-- A soft set is absolute iff it equals the canonical absolute soft set on its domain. -/
theorem isAbsolute_iff {S : SoftSet U E} : S.IsAbsolute ↔ S = absolute U S.domain := by
  refine ⟨fun h ↦ ext rfl fun e heS _ ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
  · rw [approx_absolute]
    exact h ⟨e, heS⟩
  · have h1 := (eq_iff.mp h).2 e he ((eq_iff.mp h).1 ▸ he)
    rwa [approx_absolute] at h1

/-- Restriction (projection) of a soft set `(F, A)` onto a subdomain `B ⊆ A`. -/
def restrict (S : SoftSet U E) (B : Set E) (hBA : B ⊆ S.domain) : SoftSet U E where
  domain := B
  approx e := S.approx ⟨e.val, hBA e.property⟩

@[simp]
theorem domain_restrict (S : SoftSet U E) (B : Set E) (hBA : B ⊆ S.domain) :
    (S.restrict B hBA).domain = B := by rfl

@[simp]
theorem approx_restrict (S : SoftSet U E) (B : Set E) (hBA : B ⊆ S.domain)
    (e : E) (he : e ∈ (S.restrict B hBA).domain) :
    (S.restrict B hBA).approx ⟨e, he⟩ =
      S.approx ⟨e, hBA (domain_restrict S B hBA ▸ he)⟩ := by rfl

@[simp]
theorem restrict_self (S : SoftSet U E) : S.restrict S.domain Subset.rfl = S := by
  exact ext rfl fun _ _ _ ↦ rfl

@[simp]
theorem restrict_restrict (S : SoftSet U E) {B C : Set E} (hCB : C ⊆ B) (hBA : B ⊆ S.domain) :
    (S.restrict B hBA).restrict C ((domain_restrict S B hBA).symm ▸ hCB) =
      S.restrict C (hCB.trans hBA) := by
  exact ext rfl fun _ _ _ ↦ rfl

@[simp]
theorem restrict_absolute {A B : Set E} (hBA : B ⊆ A) :
    (absolute U A).restrict B ((domain_absolute (U := U) A).symm ▸ hBA) = absolute U B := by
  exact ext rfl fun _ _ _ ↦ rfl

/-- Extended intersection `(F, A) \sqcap_\varepsilon (G, B)` of two soft sets over `U`. -/
noncomputable def extInter (S T : SoftSet U E) : SoftSet U E where
  domain := S.domain ∪ T.domain
  approx e := by
    classical
    exact if hS : e.val ∈ S.domain then
        if hT : e.val ∈ T.domain then S.approx ⟨e.val, hS⟩ ∩ T.approx ⟨e.val, hT⟩
        else S.approx ⟨e.val, hS⟩
      else T.approx ⟨e.val, e.property.resolve_left hS⟩

@[simp]
theorem domain_extInter (S T : SoftSet U E) :
    (extInter S T).domain = S.domain ∪ T.domain := by rfl

/-- Value of extended intersection at a parameter belonging only to the left domain. -/
theorem approx_extInter_of_mem_left {S T : SoftSet U E} {e : E}
    (heS : e ∈ S.domain) (heT : e ∉ T.domain) (heU : e ∈ (extInter S T).domain) :
    (extInter S T).approx ⟨e, heU⟩ = S.approx ⟨e, heS⟩ := by
  classical
  simp only [extInter, heS, ↓reduceDIte, heT]

/-- Value of extended intersection at a parameter belonging only to the right domain. -/
theorem approx_extInter_of_mem_right {S T : SoftSet U E} {e : E}
    (heS : e ∉ S.domain) (heT : e ∈ T.domain) (heU : e ∈ (extInter S T).domain) :
    (extInter S T).approx ⟨e, heU⟩ = T.approx ⟨e, heT⟩ := by
  classical
  simp only [extInter, heS, ↓reduceDIte]

/-- Value of extended intersection at a parameter belonging to both domains. -/
theorem approx_extInter_of_mem_both {S T : SoftSet U E} {e : E}
    (heS : e ∈ S.domain) (heT : e ∈ T.domain) (heU : e ∈ (extInter S T).domain) :
    (extInter S T).approx ⟨e, heU⟩ = S.approx ⟨e, heS⟩ ∩ T.approx ⟨e, heT⟩ := by
  classical
  simp only [extInter, heS, ↓reduceDIte, heT]

/-- Extended intersection is commutative. -/
theorem extInter_comm (S T : SoftSet U E) : extInter S T = extInter T S := by
  classical
  refine ext (union_comm S.domain T.domain) fun e he1 he2 ↦ ?_
  by_cases hS : e ∈ S.domain <;> by_cases hT : e ∈ T.domain
  · rw [approx_extInter_of_mem_both hS hT he1, approx_extInter_of_mem_both hT hS he2, inter_comm]
  · rw [approx_extInter_of_mem_left hS hT he1, approx_extInter_of_mem_right hT hS he2]
  · rw [approx_extInter_of_mem_right hS hT he1, approx_extInter_of_mem_left hT hS he2]
  · exact (he1.elim hS hT).elim

/-- Extended intersection is associative. -/
theorem extInter_assoc (S T R : SoftSet U E) :
    extInter (extInter S T) R = extInter S (extInter T R) := by
  classical
  refine ext (union_assoc S.domain T.domain R.domain) fun e he1 he2 ↦ ?_
  by_cases hS : e ∈ S.domain <;> by_cases hT : e ∈ T.domain <;> by_cases hR : e ∈ R.domain
  · have hST : e ∈ (extInter S T).domain := Or.inl hS
    have hTR : e ∈ (extInter T R).domain := Or.inl hT
    rw [approx_extInter_of_mem_both hST hR he1, approx_extInter_of_mem_both hS hT hST,
      approx_extInter_of_mem_both hS hTR he2, approx_extInter_of_mem_both hT hR hTR, inter_assoc]
  · have hST : e ∈ (extInter S T).domain := Or.inl hS
    have hTR : e ∈ (extInter T R).domain := Or.inl hT
    rw [approx_extInter_of_mem_left hST hR he1, approx_extInter_of_mem_both hS hT hST,
      approx_extInter_of_mem_both hS hTR he2, approx_extInter_of_mem_left hT hR hTR]
  · have hST : e ∈ (extInter S T).domain := Or.inl hS
    have hTR : e ∈ (extInter T R).domain := Or.inr hR
    rw [approx_extInter_of_mem_both hST hR he1, approx_extInter_of_mem_left hS hT hST,
      approx_extInter_of_mem_both hS hTR he2, approx_extInter_of_mem_right hT hR hTR]
  · have hST : e ∈ (extInter S T).domain := Or.inl hS
    have hTR : e ∉ (extInter T R).domain := fun h ↦ h.elim hT hR
    rw [approx_extInter_of_mem_left hST hR he1, approx_extInter_of_mem_left hS hT hST,
      approx_extInter_of_mem_left hS hTR he2]
  · have hST : e ∈ (extInter S T).domain := Or.inr hT
    have hTR : e ∈ (extInter T R).domain := Or.inl hT
    rw [approx_extInter_of_mem_both hST hR he1, approx_extInter_of_mem_right hS hT hST,
      approx_extInter_of_mem_right hS hTR he2, approx_extInter_of_mem_both hT hR hTR]
  · have hST : e ∈ (extInter S T).domain := Or.inr hT
    have hTR : e ∈ (extInter T R).domain := Or.inl hT
    rw [approx_extInter_of_mem_left hST hR he1, approx_extInter_of_mem_right hS hT hST,
      approx_extInter_of_mem_right hS hTR he2, approx_extInter_of_mem_left hT hR hTR]
  · have hST : e ∉ (extInter S T).domain := fun h ↦ h.elim hS hT
    have hTR : e ∈ (extInter T R).domain := Or.inr hR
    rw [approx_extInter_of_mem_right hST hR he1,
      approx_extInter_of_mem_right hS hTR he2, approx_extInter_of_mem_right hT hR hTR]
  · exact (he1.elim (fun hST ↦ hST.elim hS hT) hR).elim

/-- The absolute soft set `Ã` is a left neutral element for extended intersection on domain `A`. -/
@[simp]
theorem absolute_extInter {S : SoftSet U E} {A : Set E} (h : S.domain = A) :
    extInter (absolute U A) S = S := by
  classical
  subst h
  refine ext (union_self S.domain) fun e he1 he2 ↦ ?_
  have heA : e ∈ (absolute U S.domain).domain := he2
  rw [approx_extInter_of_mem_both heA he2 he1, approx_absolute, univ_inter]

/-- The absolute soft set `Ã` is a right neutral element for extended intersection on domain `A`. -/
@[simp]
theorem extInter_absolute {S : SoftSet U E} {A : Set E} (h : S.domain = A) :
    extInter S (absolute U A) = S := by
  rw [extInter_comm, absolute_extInter h]

/-- General distributivity of restriction over extended intersection: for any intermediate domain
`S.domain ⊆ B ⊆ S.domain ∪ T.domain`,
`(S \sqcap_\varepsilon T)^{\downarrow B} = S \sqcap_\varepsilon T^{\downarrow (B ∩ T.domain)}`. -/
theorem restrict_extInter (S T : SoftSet U E) (B : Set E)
    (hSB : S.domain ⊆ B) (hBST : B ⊆ S.domain ∪ T.domain) :
    (extInter S T).restrict B ((domain_extInter S T).symm ▸ hBST) =
      extInter S (T.restrict (B ∩ T.domain) inter_subset_right) := by
  classical
  have hdom : B = S.domain ∪ (B ∩ T.domain) := by
    ext e
    exact ⟨fun heB ↦ (hBST heB).imp_right fun heT ↦ ⟨heB, heT⟩,
      fun h ↦ h.elim (fun heS ↦ hSB heS) fun heBT ↦ heBT.1⟩
  refine ext hdom fun e he1 he2 ↦ ?_
  have heB : e ∈ B := he1
  rw [approx_restrict]
  by_cases heS : e ∈ S.domain <;> by_cases heT : e ∈ T.domain
  · have heBT : e ∈ (T.restrict (B ∩ T.domain) inter_subset_right).domain := ⟨heB, heT⟩
    rw [approx_extInter_of_mem_both heS heT,
      approx_extInter_of_mem_both heS heBT, approx_restrict]
  · have heBT : e ∉ (T.restrict (B ∩ T.domain) inter_subset_right).domain :=
      fun h ↦ heT h.2
    rw [approx_extInter_of_mem_left heS heT, approx_extInter_of_mem_left heS heBT]
  · have heBT : e ∈ (T.restrict (B ∩ T.domain) inter_subset_right).domain := ⟨heB, heT⟩
    rw [approx_extInter_of_mem_right heS heT,
      approx_extInter_of_mem_right heS heBT, approx_restrict]
  · exact ((hBST heB).elim heS heT).elim

/-- Distributivity of restriction over extended intersection onto the left domain. -/
theorem restrict_extInter_left (S T : SoftSet U E) :
    (extInter S T).restrict S.domain ((domain_extInter S T).symm ▸ subset_union_left) =
      extInter S (T.restrict (S.domain ∩ T.domain) inter_subset_right) :=
  restrict_extInter S T S.domain Subset.rfl subset_union_left

/-- Idempotency of combination with restriction: `S \sqcap_\varepsilon S^{\downarrow B} = S`
for `B ⊆ S.domain`. -/
@[simp]
theorem extInter_restrict (S : SoftSet U E) (B : Set E) (hBA : B ⊆ S.domain) :
    extInter S (S.restrict B hBA) = S := by
  classical
  refine ext (union_eq_left.mpr hBA) fun e he1 he2 ↦ ?_
  by_cases heB : e ∈ B
  · have hRB : e ∈ (S.restrict B hBA).domain := heB
    rw [approx_extInter_of_mem_both he2 hRB he1, approx_restrict, inter_self]
  · have hRB : e ∉ (S.restrict B hBA).domain := heB
    rw [approx_extInter_of_mem_left he2 hRB he1]

omit U E in
example :
    let S := absolute ℕ ({0} : Set ℕ)
    let T := null ℕ ({1} : Set ℕ)
    (extInter S T).approx ⟨0, domain_extInter S T ▸ Or.inl rfl⟩ = Set.univ ∧
      (extInter S T).approx ⟨1, domain_extInter S T ▸ Or.inr rfl⟩ = ∅ := by
  intro S T
  have hS0 : (0 : ℕ) ∈ S.domain := rfl
  have hT0 : (0 : ℕ) ∉ T.domain := Nat.zero_ne_one
  have hS1 : (1 : ℕ) ∉ S.domain := Nat.one_ne_zero
  have hT1 : (1 : ℕ) ∈ T.domain := rfl
  refine ⟨?_, ?_⟩
  · rw [approx_extInter_of_mem_left hS0 hT0]
    exact approx_absolute ({0} : Set ℕ) 0 hS0
  · rw [approx_extInter_of_mem_right hS1 hT1]
    exact approx_null ({1} : Set ℕ) 1 hT1

end SoftSet

end PaperLib.Set

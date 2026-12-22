module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Order.SuccPred.PNat

/-!
# Adequate Partial Semigroups and Canonical Constructions

This module develops partial semigroups, adequacy, and canonical algebraic and combinatorial
constructions:

1. **Core partial semigroups (`PaperLib.PartialSemigroup`)**: partial associative multiplication
   `pmul`, definedness predicate `IsDefined`, right-domains `phi`, common right-domains `sigma`,
   partial left-translation preimages `leftPreimage`, and the adequacy mixin
   `PaperLib.PartialSemigroup.IsAdequate`.
2. **Canonical examples and constructions**: scoped `PaperLib.BetaSemigroup` embedding of total
   semigroups (`PaperLib.PartialSemigroup.instOfSemigroup`), unitization `WithOne S` (always
   adequate), rectangular matrices `PaperLib.PartialSemigroup.RectMatrix R` (never adequate),
   ordered nonempty finite subsets `PaperLib.PartialSemigroup.NonemptyFinset α` (adequate for
   nonempty linear orders without a maximum element), and distinct finite products
   `PaperLib.PartialSemigroup.orderedFinsetProd` on
   `Set.range (PaperLib.PartialSemigroup.orderedFinsetProd x)`.

## Main definitions

- `PaperLib.PartialSemigroup`, `PaperLib.PartialSemigroup.IsDefined`,
  `PaperLib.PartialSemigroup.phi`, `PaperLib.PartialSemigroup.pmulOfMemPhi`,
  `PaperLib.PartialSemigroup.sigma`, `PaperLib.PartialSemigroup.leftPreimage`,
  `PaperLib.PartialSemigroup.IsAdequate`.
- `PaperLib.PartialSemigroup.instOfSemigroup`, `PaperLib.PartialSemigroup.instWithOne`,
  `PaperLib.PartialSemigroup.RectMatrix`, `PaperLib.PartialSemigroup.NonemptyFinset`,
  `PaperLib.PartialSemigroup.NonemptyFinset.min'`, `PaperLib.PartialSemigroup.NonemptyFinset.max'`,
  `PaperLib.PartialSemigroup.orderedFinsetProd`, `PaperLib.PartialSemigroup.ofEquiv`,
  `PaperLib.PartialSemigroup.orderedFinsetProdRangePartialSemigroup`.

## Main results

- `PaperLib.PartialSemigroup.isAdequate_iff`, `PaperLib.PartialSemigroup.IsAdequate.nonempty`,
  `PaperLib.PartialSemigroup.IsAdequate.phi_nonempty`,
  `PaperLib.PartialSemigroup.leftPreimage_pmul`, `PaperLib.PartialSemigroup.phi_pmul_eq`.
- `PaperLib.PartialSemigroup.instIsAdequateOfSemigroup`,
  `PaperLib.PartialSemigroup.instIsAdequateWithOne`,
  `PaperLib.PartialSemigroup.sigma_rectMatrix_nonempty_iff`,
  `PaperLib.PartialSemigroup.not_isAdequate_rectMatrix`,
  `PaperLib.PartialSemigroup.orderedFinsetProd_union`,
  `PaperLib.PartialSemigroup.orderedFinsetProdRange_isAdequate`.

## References

- N. Hindman and D. Strauss, *Algebra in the Stone-Čech Compactification*, 2nd ed., De Gruyter,
  2011, DOI: `10.1515/9783110258356`.
- V. Bergelson, A. Blass, and N. Hindman, *Partition Theorems for Spaces of Variable Words*,
  Proc. London Math. Soc. (3) 68 (1994), 449–476, DOI: `10.1112/plms/s3-68.3.449`.
- N. Hindman and R. McCutcheon, *VIP systems in partial semigroups*, Discrete Math. 240 (2001),
  45–70, DOI: `10.1016/s0012-365x(00)00385-x`.
* Pintu Debnath, Sayan Goswami, Sourav Kanti Patra, *Dynamical characterization of central sets
  in adequate partial semigroups*, arXiv:2406.16918 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib

namespace BetaSemigroup
end BetaSemigroup

/-! ### 1. Core `PartialSemigroup` and `PartialSemigroup.IsAdequate` API -/

/-- A *partial semigroup* is a type `S` equipped with a partial binary operation
`pmul : S → S → Option S` satisfying Kleene associativity: `(a · b) · c` is defined iff
`a · (b · c)` is defined, and when defined they coincide. -/
class PartialSemigroup (S : Type*) where
  /-- Partial binary multiplication `pmul a b`. -/
  pmul : S → S → Option S
  /-- Kleene associativity of `pmul`: `(a · b) · c` and `a · (b · c)` are simultaneously defined
  and equal. -/
  pmul_assoc : ∀ a b c : S,
    (pmul a b).bind (fun ab ↦ pmul ab c) = (pmul b c).bind (fun bc ↦ pmul a bc)

namespace PartialSemigroup

section Core

variable {S : Type*} [PartialSemigroup S]

/-- Predicate expressing that the partial product `pmul a b` is defined. -/
@[expose]
def IsDefined (a b : S) : Prop := (pmul a b).isSome

/-- Definitional unfolding of `PartialSemigroup.IsDefined`. -/
theorem isDefined_def (a b : S) : IsDefined a b = (pmul a b).isSome := rfl

/-- Equivalence characterization of `PartialSemigroup.IsDefined`. -/
@[simp, grind =]
theorem isDefined_iff {a b : S} : IsDefined a b ↔ (pmul a b).isSome := Iff.rfl

/-- Existential characterization of `PartialSemigroup.IsDefined`. -/
theorem isDefined_iff_exists {a b : S} : IsDefined a b ↔ ∃ c : S, pmul a b = some c :=
  Option.isSome_iff_exists

/-- The right-domain `phi s = {t : S | IsDefined s t}` of an element `s : S`. -/
@[expose]
def phi (s : S) : Set S := {t : S | IsDefined s t}

/-- Definitional unfolding of `PartialSemigroup.phi`. -/
theorem phi_def (s : S) : phi s = {t : S | IsDefined s t} := rfl

/-- Membership characterization for `PartialSemigroup.phi`. -/
@[simp, grind =]
theorem mem_phi_iff {s t : S} : t ∈ phi s ↔ IsDefined s t := Iff.rfl

/-- Existential membership characterization for `PartialSemigroup.phi`. -/
theorem mem_phi_iff_exists {s t : S} : t ∈ phi s ↔ ∃ c : S, pmul s t = some c :=
  isDefined_iff_exists

/-- The defined partial product `s · t` extracted from a proof `h : t ∈ phi s`. -/
@[expose]
def pmulOfMemPhi {s t : S} (h : t ∈ phi s) : S := (pmul s t).get h

/-- Definitional unfolding of `PartialSemigroup.pmulOfMemPhi`. -/
theorem pmulOfMemPhi_def {s t : S} (h : t ∈ phi s) : pmulOfMemPhi h = (pmul s t).get h := rfl

/-- Evaluating `pmul s t` when `h : t ∈ phi s` produces `some (pmulOfMemPhi h)`. -/
@[simp, grind =]
theorem pmul_eq_some_pmulOfMemPhi {s t : S} (h : t ∈ phi s) :
    pmul s t = some (pmulOfMemPhi h) :=
  (Option.some_get h).symm

/-- Characterization of `pmulOfMemPhi h = c` as `pmul s t = some c`. -/
theorem pmulOfMemPhi_eq_iff {s t c : S} (h : t ∈ phi s) :
    pmulOfMemPhi h = c ↔ pmul s t = some c := by
  rw [pmul_eq_some_pmulOfMemPhi h, Option.some.injEq]

/-- Domain transfer under left multiplication: for `t ∈ phi s`, `u ∈ phi (s · t)` iff
`u ∈ phi t` and `(t · u) ∈ phi s`. -/
theorem mem_phi_pmulOfMemPhi_iff {s t u : S} (ht : t ∈ phi s) :
    u ∈ phi (pmulOfMemPhi ht) ↔ ∃ hu : u ∈ phi t, pmulOfMemPhi hu ∈ phi s := by
  have hassoc := pmul_assoc s t u
  rw [pmul_eq_some_pmulOfMemPhi ht, Option.bind_some] at hassoc
  constructor
  · intro hu
    have hsome : (pmul t u).bind (fun bc ↦ pmul s bc) = some (pmulOfMemPhi hu) := by
      rw [← hassoc, pmul_eq_some_pmulOfMemPhi hu]
    rcases Option.bind_eq_some_iff.mp hsome with ⟨tu, htu, hstu⟩
    have hut : u ∈ phi t := mem_phi_iff_exists.mpr ⟨tu, htu⟩
    refine ⟨hut, mem_phi_iff_exists.mpr ⟨pmulOfMemPhi hu, ?_⟩⟩
    exact (pmulOfMemPhi_eq_iff hut).mpr htu ▸ hstu
  · rintro ⟨hu, htu⟩
    rw [pmul_eq_some_pmulOfMemPhi hu, Option.bind_some, pmul_eq_some_pmulOfMemPhi htu] at hassoc
    exact mem_phi_iff_exists.mpr ⟨_, hassoc⟩

/-- Associativity of `pmulOfMemPhi`: `(s · t) · u = s · (t · u)` whenever both sides are
defined. -/
theorem pmulOfMemPhi_assoc {s t u : S} (ht : t ∈ phi s) (hu : u ∈ phi t)
    (htu : pmulOfMemPhi hu ∈ phi s) :
    pmulOfMemPhi ((mem_phi_pmulOfMemPhi_iff ht).mpr ⟨hu, htu⟩) = pmulOfMemPhi htu := by
  have hassoc := pmul_assoc s t u
  rw [pmul_eq_some_pmulOfMemPhi ht, Option.bind_some, pmul_eq_some_pmulOfMemPhi hu,
    Option.bind_some, pmul_eq_some_pmulOfMemPhi htu,
    pmul_eq_some_pmulOfMemPhi ((mem_phi_pmulOfMemPhi_iff ht).mpr ⟨hu, htu⟩)] at hassoc
  exact Option.some.inj hassoc

/-- The common right-domain `sigma H = ⋂ s ∈ H, phi s` of a finite subset `H : Finset S`. -/
@[expose]
def sigma (H : Finset S) : Set S := ⋂ s ∈ H, phi s

/-- Definitional unfolding of `PartialSemigroup.sigma`. -/
theorem sigma_def (H : Finset S) : sigma H = ⋂ s ∈ H, phi s := rfl

/-- Membership characterization for `PartialSemigroup.sigma`. -/
@[grind =]
theorem mem_sigma_iff {H : Finset S} {t : S} : t ∈ sigma H ↔ ∀ s ∈ H, t ∈ phi s := by
  simp only [sigma, Set.mem_iInter]

/-- The common right-domain of the empty finset is `Set.univ`. -/
@[simp]
theorem sigma_empty : sigma (∅ : Finset S) = Set.univ := by ext t; simp [mem_sigma_iff]

/-- The common right-domain of a singleton `{s}` is `phi s`. -/
@[simp]
theorem sigma_singleton (s : S) : sigma ({s} : Finset S) = phi s := by ext t; simp [mem_sigma_iff]

/-- The common right-domain of `insert s H` is `phi s ∩ sigma H`. -/
@[simp]
theorem sigma_insert [DecidableEq S] (s : S) (H : Finset S) :
    sigma (insert s H) = phi s ∩ sigma H := by ext t; simp [mem_sigma_iff]

/-- The common right-domain of `H₁ ∪ H₂` is `sigma H₁ ∩ sigma H₂`. -/
@[simp]
theorem sigma_union [DecidableEq S] (H₁ H₂ : Finset S) :
    sigma (H₁ ∪ H₂) = sigma H₁ ∩ sigma H₂ := by ext t; simp [mem_sigma_iff, or_imp, forall_and]

/-- Antitonicity of `PartialSemigroup.sigma`. -/
theorem sigma_antitone : Antitone (sigma : Finset S → Set S) := fun _ _ hsub _ ht ↦
  mem_sigma_iff.mpr fun s hs ↦ mem_sigma_iff.mp ht s (hsub hs)

/-- Partial left-translation preimage `x⁻¹ A = {y ∈ phi x | x · y ∈ A}`. -/
@[expose]
def leftPreimage (x : S) (A : Set S) : Set S := {y : S | ∃ h : y ∈ phi x, pmulOfMemPhi h ∈ A}

/-- Definitional unfolding of `PartialSemigroup.leftPreimage`. -/
theorem leftPreimage_def (x : S) (A : Set S) :
    leftPreimage x A = {y : S | ∃ h : y ∈ phi x, pmulOfMemPhi h ∈ A} := rfl

/-- Membership characterization for `PartialSemigroup.leftPreimage`. -/
@[grind =]
theorem mem_leftPreimage_iff {x y : S} {A : Set S} :
    y ∈ leftPreimage x A ↔ ∃ h : y ∈ phi x, pmulOfMemPhi h ∈ A := Iff.rfl

/-- Existential membership characterization for `PartialSemigroup.leftPreimage`. -/
theorem mem_leftPreimage_iff_exists {x y : S} {A : Set S} :
    y ∈ leftPreimage x A ↔ ∃ z ∈ A, pmul x y = some z := by
  refine ⟨fun ⟨h, hz⟩ ↦ ⟨pmulOfMemPhi h, hz, pmul_eq_some_pmulOfMemPhi h⟩, fun ⟨z, hzA, hz⟩ ↦ ?_⟩
  have h : y ∈ phi x := mem_phi_iff_exists.mpr ⟨z, hz⟩
  exact ⟨h, (pmulOfMemPhi_eq_iff h).mpr hz ▸ hzA⟩

/-- Every partial left-translation preimage `leftPreimage x A` lies inside `phi x`. -/
theorem leftPreimage_subset_phi (x : S) (A : Set S) : leftPreimage x A ⊆ phi x := fun _ h ↦ h.1

/-- Monotonicity of `PartialSemigroup.leftPreimage` in the target set. -/
theorem leftPreimage_mono (x : S) {A B : Set S} (hAB : A ⊆ B) :
    leftPreimage x A ⊆ leftPreimage x B := fun _ ⟨h, hA⟩ ↦ ⟨h, hAB hA⟩

/-- The partial left-translation preimage of `∅` is `∅`. -/
@[simp]
theorem leftPreimage_empty (x : S) : leftPreimage x ∅ = ∅ := by ext y; simp [mem_leftPreimage_iff]

/-- The partial left-translation preimage of `Set.univ` is `phi x`. -/
@[simp]
theorem leftPreimage_univ (x : S) : leftPreimage x Set.univ = phi x := by
  ext y; simp [mem_leftPreimage_iff]

/-- `PartialSemigroup.leftPreimage` distributes over binary intersections. -/
@[simp]
theorem leftPreimage_inter (x : S) (A B : Set S) :
    leftPreimage x (A ∩ B) = leftPreimage x A ∩ leftPreimage x B := by
  ext y
  simp only [mem_leftPreimage_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨h, hA, hB⟩ ↦ ⟨⟨h, hA⟩, ⟨h, hB⟩⟩, fun ⟨⟨h, hA⟩, ⟨_, hB⟩⟩ ↦ ⟨h, hA, hB⟩⟩

/-- `PartialSemigroup.leftPreimage` distributes over binary unions. -/
@[simp]
theorem leftPreimage_union (x : S) (A B : Set S) :
    leftPreimage x (A ∪ B) = leftPreimage x A ∪ leftPreimage x B := by
  ext y
  simp only [mem_leftPreimage_iff, Set.mem_union]
  exact ⟨fun ⟨h, hAB⟩ ↦ hAB.elim (fun hA ↦ Or.inl ⟨h, hA⟩) (fun hB ↦ Or.inr ⟨h, hB⟩),
    fun h ↦ h.elim (fun ⟨h, hA⟩ ↦ ⟨h, Or.inl hA⟩) (fun ⟨h, hB⟩ ↦ ⟨h, Or.inr hB⟩)⟩

/-- Relative complement identity: `leftPreimage x Aᶜ = phi x \ leftPreimage x A`. -/
theorem leftPreimage_compl (x : S) (A : Set S) :
    leftPreimage x Aᶜ = phi x \ leftPreimage x A := by
  ext y
  simp only [mem_leftPreimage_iff, Set.mem_sdiff, Set.mem_compl_iff]
  exact ⟨fun ⟨h, hA⟩ ↦ ⟨h, fun ⟨_, hA'⟩ ↦ hA hA'⟩,
    fun ⟨h, hnot⟩ ↦ ⟨h, fun hA ↦ hnot ⟨h, hA⟩⟩⟩

/-- For `x ∈ phi s`, `leftPreimage x (phi s) = phi (s · x)`. -/
theorem leftPreimage_phi {s x : S} (hx : x ∈ phi s) :
    leftPreimage x (phi s) = phi (pmulOfMemPhi hx) := by
  ext y; rw [mem_leftPreimage_iff, mem_phi_pmulOfMemPhi_iff hx]

/-- Iteration law for partial left-translation preimages when `y ∈ phi x`. -/
theorem leftPreimage_leftPreimage {x y : S} (h : y ∈ phi x) (A : Set S) :
    leftPreimage y (leftPreimage x A) = leftPreimage (pmulOfMemPhi h) A := by
  ext z
  simp only [mem_leftPreimage_iff]
  constructor
  · rintro ⟨hz, hxy, hA⟩
    exact ⟨(mem_phi_pmulOfMemPhi_iff h).mpr ⟨hz, hxy⟩, (pmulOfMemPhi_assoc h hz hxy).symm ▸ hA⟩
  · rintro ⟨hxy, hA⟩
    obtain ⟨hz, hyz⟩ := (mem_phi_pmulOfMemPhi_iff h).mp hxy
    exact ⟨hz, hyz, (pmulOfMemPhi_assoc h hz hyz) ▸ hA⟩

/-- Left-translation preimage law along a defined partial product `pmul a b = some ab`:
`leftPreimage ab A = leftPreimage b (leftPreimage a A)`. -/
theorem leftPreimage_pmul {a b ab : S} (hab : pmul a b = some ab) (A : Set S) :
    leftPreimage ab A = leftPreimage b (leftPreimage a A) := by
  have h : b ∈ phi a := mem_phi_iff_exists.mpr ⟨ab, hab⟩
  have heq : pmulOfMemPhi h = ab := (pmulOfMemPhi_eq_iff h).mpr hab
  rw [← heq, leftPreimage_leftPreimage h]

/-- Right-domain of a defined partial product `pmul a b = some ab`:
`phi ab = leftPreimage b (phi a)`. -/
theorem phi_pmul_eq {a b ab : S} (hab : pmul a b = some ab) :
    phi ab = leftPreimage b (phi a) := by
  rw [← leftPreimage_univ ab, leftPreimage_pmul hab, leftPreimage_univ]

/-- Right-domain inclusion for a defined partial product `pmul a b = some ab`:
`phi ab ⊆ phi b`. -/
theorem phi_pmul_subset {a b ab : S} (hab : pmul a b = some ab) :
    phi ab ⊆ phi b := by
  rw [phi_pmul_eq hab]
  exact leftPreimage_subset_phi b (phi a)

/-- If `leftPreimage y (leftPreimage x A)` is nonempty, Kleene associativity forces `y ∈ phi x`. -/
theorem mem_phi_of_nonempty_leftPreimage_leftPreimage {x y : S} {A : Set S}
    (h : (leftPreimage y (leftPreimage x A)).Nonempty) : y ∈ phi x := by
  obtain ⟨z, hz, hyz, _⟩ := h
  have hassoc := pmul_assoc x y z
  rw [pmul_eq_some_pmulOfMemPhi hz, Option.bind_some, pmul_eq_some_pmulOfMemPhi hyz] at hassoc
  rcases Option.bind_eq_some_iff.mp hassoc with ⟨xy, hxy, _⟩
  exact mem_phi_iff_exists.mpr ⟨xy, hxy⟩

end Core

variable (S : Type*) in
/-- A partial semigroup `S` is *adequate* if every finite subset `H : Finset S` has a nonempty
common right-domain `sigma H`. -/
class IsAdequate [PartialSemigroup S] : Prop where
  /-- Every finite subset `H : Finset S` has nonempty common right-domain `sigma H`. -/
  sigma_nonempty : ∀ H : Finset S, (sigma H).Nonempty

/-- Characterization of adequacy in terms of `Nonempty S` and nonempty finite subsets `H`. -/
theorem isAdequate_iff {S : Type*} [PartialSemigroup S] :
    IsAdequate S ↔ Nonempty S ∧ ∀ H : Finset S, H.Nonempty → (sigma H).Nonempty := by
  refine ⟨fun h ↦ ⟨⟨(sigma_empty (S := S) ▸ h.sigma_nonempty ∅).some⟩, fun H _ ↦
      h.sigma_nonempty H⟩, fun ⟨⟨s₀⟩, h⟩ ↦ ⟨fun H ↦ ?_⟩⟩
  rcases H.eq_empty_or_nonempty with rfl | hH
  · exact ⟨s₀, by simp⟩
  · exact h H hH

/-- Every adequate partial semigroup has nonempty underlying carrier. -/
theorem IsAdequate.nonempty (S : Type*) [PartialSemigroup S] [IsAdequate S] : Nonempty S :=
  (isAdequate_iff.mp inferInstance).1

/-- In an adequate partial semigroup, every element `s : S` has nonempty right-domain `phi s`. -/
theorem IsAdequate.phi_nonempty {S : Type*} [PartialSemigroup S] [IsAdequate S] (s : S) :
    (phi s).Nonempty := by
  simpa only [sigma_singleton] using IsAdequate.sigma_nonempty ({s} : Finset S)

/-! ### 2. Total Semigroups, Unitization, Rectangular Matrices, and Finite Products -/

section TotalSemigroupBridge

/-- Scoped embedding of any semigroup `(S, *)` into `PartialSemigroup S` via
`pmul a b := some (a * b)`. -/
@[expose, to_additive (attr := instance_reducible)
  /-- Embedding of any additive semigroup `(S, +)` into `PartialSemigroup S` via
  `pmul a b := some (a + b)`. -/]
def instOfSemigroup (S : Type*) [Semigroup S] : PartialSemigroup S where
  pmul a b := some (a * b)
  pmul_assoc a b c := by simp [mul_assoc]

/-- Scoped adequacy instance for any nonempty semigroup under `instOfSemigroup`. -/
theorem instIsAdequateOfSemigroup (S : Type*) [Semigroup S] [Nonempty S] :
    @IsAdequate S (instOfSemigroup S) :=
  let _ := instOfSemigroup S
  ⟨fun _ ↦ ⟨Classical.arbitrary S, mem_sigma_iff.mpr fun _ _ ↦ rfl⟩⟩

/-- A total semigroup `(S, *)` viewed as a partial semigroup is adequate iff `S` is nonempty. -/
theorem isAdequate_instOfSemigroup_iff (S : Type*) [Semigroup S] :
    @IsAdequate S (instOfSemigroup S) ↔ Nonempty S :=
  ⟨fun h ↦ @IsAdequate.nonempty S (instOfSemigroup S) h,
    fun _ ↦ instIsAdequateOfSemigroup S⟩

scoped[PaperLib.BetaSemigroup] attribute [instance]
  PaperLib.PartialSemigroup.instOfSemigroup PaperLib.PartialSemigroup.instIsAdequateOfSemigroup

section ScopedBridge

open scoped PaperLib.BetaSemigroup

/-- In a total semigroup viewed as a partial semigroup, every right-domain `phi s` is `Set.univ`.
-/
@[simp]
theorem phi_eq_univ {S : Type*} [Semigroup S] (s : S) : phi s = Set.univ := by
  ext t; exact iff_of_true rfl trivial

/-- In a total semigroup viewed as a partial semigroup, every `sigma H` is `Set.univ`. -/
@[simp]
theorem sigma_eq_univ {S : Type*} [Semigroup S] (H : Finset S) : sigma H = Set.univ := by
  ext t; simp [mem_sigma_iff]

/-- In a total semigroup viewed as a partial semigroup, `PartialSemigroup.leftPreimage`
coincides with `Set.leftPreimageSet`. -/
@[simp]
theorem leftPreimage_eq_leftPreimageSet {S : Type*} [Semigroup S] (x : S) (A : Set S) :
    leftPreimage x A = Set.leftPreimageSet x A := by
  ext y
  simp only [mem_leftPreimage_iff, phi_eq_univ, Set.mem_univ, Set.mem_leftPreimageSet_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivial, h⟩⟩

end ScopedBridge

end TotalSemigroupBridge

section WithOneUnitization

/-- Unitization `WithOne S` of any partial semigroup `S`, adjoining a two-sided identity `1`. -/
instance instWithOne {S : Type*} [PartialSemigroup S] : PartialSemigroup (WithOne S) where
  pmul a b := WithOne.recOneCoe (some b)
    (fun s ↦ WithOne.recOneCoe (some (s : WithOne S)) (fun t ↦ (pmul s t).map WithOne.coe) b) a
  pmul_assoc a b c := by
    cases a using WithOne.recOneCoe with
    | one =>
      cases b using WithOne.recOneCoe with
      | one => rfl
      | coe t =>
        cases c using WithOne.recOneCoe with
        | one => rfl
        | coe u =>
          simp only [WithOne.recOneCoe_one, WithOne.recOneCoe_coe, Option.bind_some,
            Option.bind_map, Function.comp_def]
          rcases htu : pmul t u with _ | tu <;> rfl
    | coe s =>
      cases b using WithOne.recOneCoe with
      | one =>
        cases c using WithOne.recOneCoe <;> rfl
      | coe t =>
        cases c using WithOne.recOneCoe with
        | one => rcases h : pmul s t with _ | st <;> simp [h]
        | coe u =>
          have hassoc := pmul_assoc s t u
          simp only [WithOne.recOneCoe_coe, Option.bind_map, Function.comp_def]
          rcases hst : pmul s t with _ | st <;> rcases htu : pmul t u with _ | tu
          · rfl
          · simp only [hst, htu, Option.bind_none, Option.bind_some] at hassoc ⊢
            rw [← hassoc]; rfl
          · simp only [hst, htu, Option.bind_none, Option.bind_some] at hassoc ⊢
            rw [hassoc]; rfl
          · simp only [hst, htu, Option.bind_some] at hassoc ⊢
            exact congrArg (Option.map WithOne.coe) hassoc

/-- `pmul (1 : WithOne S) b = some b`. -/
@[simp]
theorem pmul_one_left {S : Type*} [PartialSemigroup S] (b : WithOne S) :
    pmul (1 : WithOne S) b = some b := rfl

/-- `pmul a (1 : WithOne S) = some a`. -/
@[simp]
theorem pmul_one_right {S : Type*} [PartialSemigroup S] (a : WithOne S) :
    pmul a (1 : WithOne S) = some a := by
  cases a using WithOne.recOneCoe <;> rfl

/-- `pmul (s : WithOne S) (t : WithOne S) = (pmul s t).map WithOne.coe`. -/
@[simp]
theorem pmul_coe_coe {S : Type*} [PartialSemigroup S] (s t : S) :
    pmul (s : WithOne S) (t : WithOne S) = (pmul s t).map WithOne.coe := rfl

/-- The adjoined identity `1` belongs to `phi a` for every `a : WithOne S`. -/
theorem one_mem_phi {S : Type*} [PartialSemigroup S] (a : WithOne S) :
    (1 : WithOne S) ∈ phi a := by
  simp

/-- The right-domain `phi (1 : WithOne S)` is `Set.univ`. -/
@[simp]
theorem phi_one {S : Type*} [PartialSemigroup S] : phi (1 : WithOne S) = Set.univ := by
  ext b; simp

/-- Membership of `(t : WithOne S)` in `phi (s : WithOne S)` reduces to `t ∈ phi s`. -/
theorem coe_mem_phi_coe_iff {S : Type*} [PartialSemigroup S] {s t : S} :
    (t : WithOne S) ∈ phi (s : WithOne S) ↔ t ∈ phi s := by
  simp

/-- Left multiplication by `1 : WithOne S` via `pmulOfMemPhi` is the identity. -/
@[simp]
theorem pmulOfMemPhi_one_left {S : Type*} [PartialSemigroup S] {b : WithOne S}
    (h : b ∈ phi (1 : WithOne S)) : pmulOfMemPhi h = b :=
  (pmulOfMemPhi_eq_iff h).mpr (pmul_one_left b)

/-- Right multiplication by `1 : WithOne S` via `pmulOfMemPhi` is the identity. -/
@[simp]
theorem pmulOfMemPhi_one_right {S : Type*} [PartialSemigroup S] {a : WithOne S}
    (h : (1 : WithOne S) ∈ phi a) : pmulOfMemPhi h = a :=
  (pmulOfMemPhi_eq_iff h).mpr (pmul_one_right a)

/-- `pmulOfMemPhi` on coerced elements of `WithOne S` coincides with coercion of `pmulOfMemPhi`
in `S`. -/
@[simp]
theorem pmulOfMemPhi_coe_coe {S : Type*} [PartialSemigroup S] {s t : S}
    (h : (t : WithOne S) ∈ phi (s : WithOne S)) :
    pmulOfMemPhi h = (pmulOfMemPhi (S := S) ((coe_mem_phi_coe_iff (s := s) (t := t)).mp h) :
      WithOne S) := by
  have ht : t ∈ phi s := (coe_mem_phi_coe_iff (s := s) (t := t)).mp h
  rw [pmulOfMemPhi_eq_iff h, pmul_coe_coe, pmul_eq_some_pmulOfMemPhi ht, Option.map_some]

/-- Every unitization `WithOne S` of a partial semigroup is adequate (since `1 ∈ sigma H`). -/
instance instIsAdequateWithOne {S : Type*} [PartialSemigroup S] : IsAdequate (WithOne S) where
  sigma_nonempty _H := ⟨1, mem_sigma_iff.mpr fun a _ ↦ one_mem_phi a⟩

end WithOneUnitization

section RectangularMatrices

/-- An `m × n` matrix (`m, n : ℕ+`) with entries in a type `R`. -/
structure RectMatrix (R : Type*) where
  /-- Number of rows (`ℕ+`). -/
  rows : ℕ+
  /-- Number of columns (`ℕ+`). -/
  cols : ℕ+
  /-- Matrix entries `Fin rows → Fin cols → R`. -/
  entries : Matrix (Fin rows) (Fin cols) R

/-- Partial semigroup of rectangular matrices over a semiring `R`, where `M · N` is defined iff
`M.cols = N.rows`. -/
instance {R : Type*} [Semiring R] : PartialSemigroup (RectMatrix R) where
  pmul M N :=
    if h : M.cols = N.rows then
      some (⟨M.rows, N.cols, M.entries * (h ▸ N.entries)⟩ : RectMatrix R)
    else none
  pmul_assoc a b c := by
    rcases a with ⟨r₁, c₁, A⟩
    rcases b with ⟨r₂, c₂, B⟩
    rcases c with ⟨r₃, c₃, C⟩
    by_cases hab : c₁ = r₂ <;> by_cases hbc : c₂ = r₃
    · subst hab; subst hbc
      simp [Matrix.mul_assoc]
    · simp [hab, hbc]
    · simp [hab, hbc]
    · simp [hab, hbc]

private theorem pmul_rectMatrix_eq {R : Type*} [Semiring R] (M N : RectMatrix R) :
    PartialSemigroup.pmul M N =
      if h : M.cols = N.rows then
        some (⟨M.rows, N.cols, M.entries * (h ▸ N.entries)⟩ : RectMatrix R)
      else none := rfl

/-- Domain characterization for `RectMatrix R`: `N ∈ phi M` iff `M.cols = N.rows`. -/
theorem RectMatrix.mem_phi_iff {R : Type*} [Semiring R] {M N : RectMatrix R} :
    N ∈ PartialSemigroup.phi M ↔ M.cols = N.rows := by
  rw [PartialSemigroup.mem_phi_iff, PartialSemigroup.isDefined_iff, pmul_rectMatrix_eq]
  split_ifs with h <;> simp [h]

/-- Every finite family `H : Finset (RectMatrix R)` has nonempty common right-domain iff all
matrices in `H` have the same column count. -/
theorem sigma_rectMatrix_nonempty_iff {R : Type*} [Semiring R] (H : Finset (RectMatrix R)) :
    (PartialSemigroup.sigma H).Nonempty ↔ ∃ r : ℕ+, ∀ A ∈ H, A.cols = r := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.rows, fun A hAH ↦ ?_⟩
    have hmem := PartialSemigroup.mem_sigma_iff.mp hB A hAH
    rw [PartialSemigroup.mem_phi_iff, PartialSemigroup.isDefined_iff, pmul_rectMatrix_eq] at hmem
    split_ifs at hmem with heq
    · exact heq
    · simp at hmem
  · rintro ⟨r, hr⟩
    refine ⟨⟨r, 1, 0⟩, PartialSemigroup.mem_sigma_iff.mpr fun A hAH ↦ ?_⟩
    rw [PartialSemigroup.mem_phi_iff, PartialSemigroup.isDefined_iff, pmul_rectMatrix_eq]
    have hcol : A.cols = r := hr A hAH
    simp [hcol]

/-- For every semiring `R`, `RectMatrix R` fails to be an adequate partial semigroup (witnessed by
`1 × 1` and `1 × 2` zero matrices). -/
theorem not_isAdequate_rectMatrix (R : Type*) [Semiring R] :
    ¬ PartialSemigroup.IsAdequate (RectMatrix R) := by
  classical
  intro hAd
  let A₁ : RectMatrix R := ⟨1, 1, 0⟩
  let A₂ : RectMatrix R := ⟨1, 2, 0⟩
  have hne := (sigma_rectMatrix_nonempty_iff (R := R) {A₁, A₂}).mp
    (hAd.sigma_nonempty {A₁, A₂})
  rcases hne with ⟨r, hr⟩
  have h1 : (1 : ℕ+) = r := hr A₁ (Finset.mem_insert_self _ _)
  have h2 : (2 : ℕ+) = r := hr A₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact absurd (h1.trans h2.symm) (by decide)

end RectangularMatrices

section NonemptyFinsetsAndProducts

/-- Nonempty finite subsets of a type `α`. -/
@[ext]
structure NonemptyFinset (α : Type*) where
  /-- Underlying `Finset α`. -/
  finset : Finset α
  /-- Proof that `finset` is nonempty. -/
  nonempty : finset.Nonempty

namespace NonemptyFinset

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Minimum element of a nonempty finite subset `F : NonemptyFinset α`. -/
@[expose]
def min' (F : NonemptyFinset α) : α := F.finset.min' F.nonempty

/-- Maximum element of a nonempty finite subset `F : NonemptyFinset α`. -/
@[expose]
def max' (F : NonemptyFinset α) : α := F.finset.max' F.nonempty

private theorem min'_le_max' (F : NonemptyFinset α) : F.min' ≤ F.max' :=
  F.finset.min'_le _ (F.finset.max'_mem F.nonempty)

private theorem max'_union_eq_right {F G : NonemptyFinset α} (h : F.max' < G.min') :
    (F.finset ∪ G.finset).max' (F.nonempty.mono Finset.subset_union_left) = G.max' := by
  rw [Finset.max'_union F.nonempty G.nonempty]
  exact max_eq_right (le_trans h.le G.min'_le_max')

private theorem min'_union_eq_left {F G : NonemptyFinset α} (h : F.max' < G.min') :
    (F.finset ∪ G.finset).min' (F.nonempty.mono Finset.subset_union_left) = F.min' := by
  rw [Finset.min'_union F.nonempty G.nonempty]
  exact min_eq_left (le_trans F.min'_le_max' h.le)

/-- Partial semigroup on `NonemptyFinset α` for a linear order `α`, where `F · G = F ∪ G` is
defined iff `F.max' < G.min'`. -/
instance instPartialSemigroup : PartialSemigroup (NonemptyFinset α) where
  pmul F G :=
    if F.max' < G.min' then
      some ⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩
    else none
  pmul_assoc F G H := by
    by_cases hFG : F.max' < G.min' <;> by_cases hGH : G.max' < H.min'
    · have h1 : (⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩ :
          NonemptyFinset α).max' < H.min' := by
        change (F.finset ∪ G.finset).max' _ < H.min'
        rw [max'_union_eq_right hFG]; exact hGH
      have h2 : F.max' < (⟨G.finset ∪ H.finset, G.nonempty.mono Finset.subset_union_left⟩ :
          NonemptyFinset α).min' := by
        change F.max' < (G.finset ∪ H.finset).min' _
        rw [min'_union_eq_left hGH]; exact hFG
      simp only [hFG, hGH, ↓reduceIte, Option.bind_some, h1, h2]
      exact congrArg some (NonemptyFinset.ext (Finset.union_assoc _ _ _))
    · have h1 : ¬ (⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩ :
          NonemptyFinset α).max' < H.min' := by
        change ¬ (F.finset ∪ G.finset).max' _ < H.min'
        rw [max'_union_eq_right hFG]; exact hGH
      simp [hFG, hGH, h1]
    · have h2 : ¬ F.max' < (⟨G.finset ∪ H.finset, G.nonempty.mono Finset.subset_union_left⟩ :
          NonemptyFinset α).min' := by
        change ¬ F.max' < (G.finset ∪ H.finset).min' _
        rw [min'_union_eq_left hGH]; exact hFG
      simp [hFG, hGH, h2]
    · simp [hFG, hGH]

/-- Evaluation of `pmul` on `NonemptyFinset α`. -/
@[simp]
theorem pmul_eq (F G : NonemptyFinset α) :
    PartialSemigroup.pmul F G =
      if F.max' < G.min' then
        some ⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩
      else none := rfl

/-- Membership in `phi F` on `NonemptyFinset α` holds iff `F.max' < G.min'`. -/
theorem mem_phi_iff {F G : NonemptyFinset α} :
    G ∈ PartialSemigroup.phi F ↔ F.max' < G.min' := by
  rw [PartialSemigroup.mem_phi_iff, PartialSemigroup.isDefined_iff, pmul_eq]
  split_ifs with h <;> simp [h]

/-- Whenever `G ∈ phi F` on `NonemptyFinset α`, `pmulOfMemPhi h` has finset `F.finset ∪ G.finset`.
-/
@[simp]
theorem pmulOfMemPhi_finset {F G : NonemptyFinset α} (h : G ∈ PartialSemigroup.phi F) :
    (PartialSemigroup.pmulOfMemPhi h).finset = F.finset ∪ G.finset := by
  have hsome : PartialSemigroup.pmul F G =
      some ⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩ := by
    rw [pmul_eq, ite_eq_left_iff]
    intro hnot; exact absurd (mem_phi_iff.mp h) hnot
  exact congrArg NonemptyFinset.finset ((PartialSemigroup.pmulOfMemPhi_eq_iff h).mpr hsome)

/-- Element membership in `(PartialSemigroup.pmulOfMemPhi h).finset` avoids `DecidableEq`
diamonds. -/
theorem mem_pmulOfMemPhi_finset {F G : NonemptyFinset α} (h : G ∈ PartialSemigroup.phi F)
    {a : α} : a ∈ (PartialSemigroup.pmulOfMemPhi h).finset ↔ a ∈ F.finset ∨ a ∈ G.finset := by
  rw [pmulOfMemPhi_finset h, Finset.mem_union]

/-- Minimum of a singleton `NonemptyFinset`. -/
@[simp]
theorem min'_singleton (a : α) :
    (⟨{a}, Finset.singleton_nonempty a⟩ : NonemptyFinset α).min' = a :=
  Finset.min'_singleton a

/-- Maximum of a singleton `NonemptyFinset`. -/
@[simp]
theorem max'_singleton (a : α) :
    (⟨{a}, Finset.singleton_nonempty a⟩ : NonemptyFinset α).max' = a :=
  Finset.max'_singleton a

/-- Every element of `F.finset` is at least `F.min'`. -/
theorem min'_le (F : NonemptyFinset α) {a : α} (ha : a ∈ F.finset) : F.min' ≤ a :=
  F.finset.min'_le a ha

/-- Every element of `F.finset` is at most `F.max'`. -/
theorem le_max' (F : NonemptyFinset α) {a : α} (ha : a ∈ F.finset) : a ≤ F.max' :=
  F.finset.le_max' a ha

/-- Whenever `G ∈ phi F`, the underlying finsets `F.finset` and `G.finset` are disjoint. -/
theorem disjoint_of_mem_phi {F G : NonemptyFinset α} (h : G ∈ PartialSemigroup.phi F) :
    Disjoint F.finset G.finset := by
  refine Finset.disjoint_left.mpr fun a haF haG ↦ ?_
  have hlt : F.max' < G.min' := mem_phi_iff.mp h
  exact absurd (lt_of_le_of_lt (F.le_max' haF) (lt_of_lt_of_le hlt (G.min'_le haG))) (lt_irrefl a)

/-- Cardinality of `(PartialSemigroup.pmulOfMemPhi h).finset` is additive when `G ∈ phi F`. -/
theorem card_pmulOfMemPhi {F G : NonemptyFinset α} (h : G ∈ PartialSemigroup.phi F) :
    (PartialSemigroup.pmulOfMemPhi h).finset.card = F.finset.card + G.finset.card := by
  rw [pmulOfMemPhi_finset h, Finset.card_union_of_disjoint (disjoint_of_mem_phi h)]

/-- Whenever `α` is a nonempty linear order without a maximum element, `NonemptyFinset α` is an
adequate partial semigroup. -/
instance instIsAdequate [NoMaxOrder α] [Nonempty α] :
    PartialSemigroup.IsAdequate (NonemptyFinset α) where
  sigma_nonempty H := by
    rcases H.eq_empty_or_nonempty with rfl | hH
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact ⟨⟨{a}, Finset.singleton_nonempty a⟩, by simp⟩
    · obtain ⟨b, hb⟩ := NoMaxOrder.exists_gt (H.sup' hH NonemptyFinset.max')
      refine ⟨⟨{b}, Finset.singleton_nonempty b⟩, PartialSemigroup.mem_sigma_iff.mpr fun F hF ↦ ?_⟩
      rw [mem_phi_iff, min'_singleton]
      exact lt_of_le_of_lt (Finset.le_sup' NonemptyFinset.max' hF) hb

end LinearOrder

end NonemptyFinset

private theorem foldl_mul_mul {S : Type*} [Semigroup S] (l : List S) (x y : S) :
    l.foldl (· * ·) (x * y) = x * l.foldl (· * ·) y := by
  induction l generalizing x y with
  | nil => rfl
  | cons z zs ih => simp only [List.foldl_cons, mul_assoc, ih]

private theorem match_append_mul {S : Type*} [Semigroup S] (d₀ d₁ d₂ : S)
    {l₁ l₂ : List S} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    (match l₁ ++ l₂ with | [] => d₀ | a :: l => l.foldl (· * ·) a) =
      (match l₁ with | [] => d₁ | a :: l => l.foldl (· * ·) a) *
        (match l₂ with | [] => d₂ | a :: l => l.foldl (· * ·) a) := by
  rcases l₁ with _ | ⟨a, r₁⟩
  · exact absurd rfl h₁
  · rcases l₂ with _ | ⟨b, r₂⟩
    · exact absurd rfl h₂
    · simp only [List.cons_append, List.foldl_append, List.foldl_cons]
      exact foldl_mul_mul r₂ _ b

/-- Ordered finite product `∏_{n ∈ F} x n` in a semigroup `S` over `F : NonemptyFinset ℕ+` in
strictly increasing index order. -/
@[expose]
def orderedFinsetProd {S : Type*} [Semigroup S] (x : ℕ+ → S) (F : NonemptyFinset ℕ+) : S :=
  match (F.finset.sort (· ≤ ·)).map x with
  | [] => x F.min'
  | a :: l => l.foldl (· * ·) a

/-- Ordered finite product over a singleton `{n}` evaluates to `x n`. -/
@[simp]
theorem orderedFinsetProd_singleton {S : Type*} [Semigroup S] (x : ℕ+ → S) (n : ℕ+) :
    orderedFinsetProd x ⟨{n}, Finset.singleton_nonempty n⟩ = x n := by
  simp [orderedFinsetProd]

private theorem sort_union_eq_append {F G : NonemptyFinset ℕ+} (h : F.max' < G.min') :
    (F.finset ∪ G.finset).sort (· ≤ ·) =
      F.finset.sort (· ≤ ·) ++ G.finset.sort (· ≤ ·) := by
  have h1 : ((F.finset ∪ G.finset).sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort _
  have h2 : (F.finset.sort (· ≤ ·) ++ G.finset.sort (· ≤ ·)).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    refine List.pairwise_append.mpr ⟨(Finset.sortedLT_sort F.finset).pairwise,
      (Finset.sortedLT_sort G.finset).pairwise, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_sort] at ha hb
    exact lt_of_le_of_lt (F.finset.le_max' a ha) (lt_of_lt_of_le h (G.finset.min'_le b hb))
  refine h1.eq_of_mem_iff h2 fun a ↦ ?_
  simp only [Finset.mem_sort, Finset.mem_union, List.mem_append]

private theorem map_sort_ne_nil {S : Type*} (x : ℕ+ → S) (F : NonemptyFinset ℕ+) :
    ((F.finset.sort (· ≤ ·)).map x) ≠ [] := by
  intro hemp
  have hcard := congrArg List.length hemp
  simp only [List.length_map, Finset.length_sort, List.length_nil] at hcard
  exact F.nonempty.ne_empty (Finset.card_eq_zero.mp hcard)

/-- Splitting identity for ordered finite products when `F.max' < G.min'`:
`orderedFinsetProd x ⟨F ∪ G, _⟩ = orderedFinsetProd x F * orderedFinsetProd x G`. -/
theorem orderedFinsetProd_union {S : Type*} [Semigroup S] (x : ℕ+ → S)
    {F G : NonemptyFinset ℕ+} (h : F.max' < G.min')
    (hFG : (F.finset ∪ G.finset).Nonempty := F.nonempty.mono Finset.subset_union_left) :
    orderedFinsetProd x ⟨F.finset ∪ G.finset, hFG⟩ =
      orderedFinsetProd x F * orderedFinsetProd x G := by
  unfold orderedFinsetProd
  rw [sort_union_eq_append h, List.map_append]
  exact match_append_mul _ _ _ (map_sort_ne_nil x F) (map_sort_ne_nil x G)

/-- Transport of a `PartialSemigroup` structure along a bijection `e : β ≃ α`. -/
@[expose, instance_reducible]
def ofEquiv {α β : Type*} [PartialSemigroup α] (e : β ≃ α) : PartialSemigroup β where
  pmul b₁ b₂ := (pmul (e b₁) (e b₂)).map e.symm
  pmul_assoc a b c := by
    simp only [Option.bind_map, Function.comp_def, e.apply_symm_apply]
    have hassoc := pmul_assoc (e a) (e b) (e c)
    rcases hab : pmul (e a) (e b) with _ | ab <;> rcases hbc : pmul (e b) (e c) with _ | bc
    · rfl
    · rw [hab, hbc, Option.bind_none, Option.bind_some] at hassoc
      simp [← hassoc]
    · rw [hab, hbc, Option.bind_some, Option.bind_none] at hassoc
      simp [hassoc]
    · rw [hab, hbc, Option.bind_some, Option.bind_some] at hassoc
      simp only [Option.bind_some]
      exact congrArg (Option.map e.symm) hassoc

/-- Adequacy transfers along a bijection `e : β ≃ α`. -/
theorem isAdequate_ofEquiv {α β : Type*} [PartialSemigroup α] [IsAdequate α] (e : β ≃ α) :
    @IsAdequate β (ofEquiv e) := by
  let _ := ofEquiv e
  refine ⟨fun H ↦ ?_⟩
  classical
  obtain ⟨y, hy⟩ := IsAdequate.sigma_nonempty (H.image e)
  refine ⟨e.symm y, mem_sigma_iff.mpr fun b hbH ↦ ?_⟩
  have hmem := mem_sigma_iff.mp hy (e b) (Finset.mem_image_of_mem e hbH)
  rw [mem_phi_iff, isDefined_iff] at hmem ⊢
  change ((pmul (e b) (e (e.symm y))).map e.symm).isSome = true
  rw [e.apply_symm_apply, Option.isSome_map]
  exact hmem

/-- Induced partial semigroup structure on `Set.range (orderedFinsetProd x)` when
`orderedFinsetProd x` is injective. -/
@[expose, instance_reducible]
noncomputable def orderedFinsetProdRangePartialSemigroup {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hx : Function.Injective (orderedFinsetProd x)) :
    PartialSemigroup (Set.range (orderedFinsetProd x)) :=
  ofEquiv (Equiv.ofInjective (orderedFinsetProd x) hx).symm

/-- When `orderedFinsetProd x` is injective, `Set.range (orderedFinsetProd x)` is an adequate
partial semigroup. -/
theorem orderedFinsetProdRange_isAdequate {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hx : Function.Injective (orderedFinsetProd x)) :
    @IsAdequate _ (orderedFinsetProdRangePartialSemigroup x hx) :=
  isAdequate_ofEquiv (Equiv.ofInjective (orderedFinsetProd x) hx).symm

/-- Multiplication on `Set.range (orderedFinsetProd x)` agrees with multiplication in `S`
whenever `F.max' < G.min'`. -/
theorem orderedFinsetProdRange_pmul_of_lt {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hx : Function.Injective (orderedFinsetProd x)) {F G : NonemptyFinset ℕ+}
    (h : F.max' < G.min') :
    @pmul _ (orderedFinsetProdRangePartialSemigroup x hx)
        ⟨orderedFinsetProd x F, F, rfl⟩ ⟨orderedFinsetProd x G, G, rfl⟩ =
      some ⟨orderedFinsetProd x F * orderedFinsetProd x G,
        ⟨F.finset ∪ G.finset, F.nonempty.mono Finset.subset_union_left⟩,
        orderedFinsetProd_union x h⟩ := by
  let e := Equiv.ofInjective (orderedFinsetProd x) hx
  have he1 : e.symm ⟨orderedFinsetProd x F, F, rfl⟩ = F := e.symm_apply_apply F
  have he2 : e.symm ⟨orderedFinsetProd x G, G, rfl⟩ = G := e.symm_apply_apply G
  change (pmul (e.symm ⟨orderedFinsetProd x F, F, rfl⟩)
    (e.symm ⟨orderedFinsetProd x G, G, rfl⟩)).map e = _
  rw [he1, he2, NonemptyFinset.pmul_eq]
  simp only [h, ↓reduceIte, Option.map_some, Option.some.injEq]
  ext
  dsimp only [e]
  rw [Equiv.ofInjective_apply, ← orderedFinsetProd_union x h]
  congr! 2
  ext a
  simp only [Finset.mem_union]

end NonemptyFinsetsAndProducts

end PartialSemigroup

end PaperLib

end


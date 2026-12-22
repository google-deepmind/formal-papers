module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.FreeProbability.Variables

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.LinearCombination

/-!
# Conditionally Free Independence of Subalgebras and Elements

Let `A` be a unital algebra over a commutative semiring `R` equipped with a pair of linear
functionals `(φ, ψ)` (`φ, ψ : A →ₗ[R] R`). Following Bożejko, Leinert, and Speicher (1996), a
family of unital subalgebras `B : ι → Subalgebra R A` is *conditionally freely independent* (or
*c-free*) with respect to `(φ, ψ)` if:
1. the family `B` is freely independent with respect to the conditioning functional `ψ`
   (`TauCeti.IsFreelyIndependent ψ B`), and
2. for every nonempty alternating word `w = [(i₁, a₁), …, (iₙ, aₙ)]` whose letters satisfy
   `aⱼ ∈ B iⱼ` and are `ψ`-centered (`ψ aⱼ = 0`), the primary functional `φ` factorizes across the
   letters: `φ (a₁ * ⋯ * aₙ) = φ a₁ * ⋯ * φ aₙ`.

When `φ = ψ`, every `ψ`-centered alternating word has vanishing factors `φ aⱼ = 0`, so conditional
freeness collapses directly to Voiculescu free independence (`isConditionallyFree_self_iff`).

Over commutative rings, for normalized functionals (`φ 1 = 1`, `ψ 1 = 1`), centering letters with
respect to `ψ` reduces arbitrary alternating mixed moments under `φ` to lower-order moments,
yielding closed-form mixed-moment identities of orders two, three, and four, uniqueness of `φ` on
the generated subalgebra `⨆ i, B i` from its restrictions `(φ|_{B i}, ψ|_{B i})`, and preservation
of conditional freeness under grouping subalgebras along the fibers of any map `g : ι → κ`.
Finally, explicit `4 × 4` rational matrix witnesses separate conditional freeness with respect to
`(φ, ψ)` from ordinary free independence with respect to `φ`, and witness non-tautology.

## Main declarations

* `ProbabilityTheory.IsConditionallyFree`, `ProbabilityTheory.isConditionallyFree_def`,
  `ProbabilityTheory.isConditionallyFree_iff`,
  `ProbabilityTheory.IsConditionallyFree.isFreelyIndependent`,
  `ProbabilityTheory.IsConditionallyFree.apply_prod_eq_prod`,
  `ProbabilityTheory.IsConditionallyFree.apply_prod_eq_prod_of_one`: conditional free independence
  of subalgebras `B : ι → Subalgebra R A` with respect to `(φ, ψ)`.
* `ProbabilityTheory.IsConditionallyFreeElements`,
  `ProbabilityTheory.isConditionallyFreeElements_def`,
  `ProbabilityTheory.isConditionallyFreeElements_iff`,
  `ProbabilityTheory.IsConditionallyFreeElements.isFreelyIndependentElements`,
  `ProbabilityTheory.isConditionallyFreeElements_iff_polynomial`: conditional free independence of
  elements `a : ι → A` and its univariate polynomial characterization.
* `ProbabilityTheory.isConditionallyFree_self_iff`,
  `ProbabilityTheory.isConditionallyFreeElements_self_iff`,
  `ProbabilityTheory.isConditionallyFree_of_subsingleton`,
  `ProbabilityTheory.isConditionallyFreeElements_of_subsingleton`: diagonal specialization to
  `TauCeti.IsFreelyIndependent` and automatic conditional freeness over subsingleton index types.
* `ProbabilityTheory.IsConditionallyFree.mono`, `ProbabilityTheory.IsConditionallyFree.comp`,
  `ProbabilityTheory.IsConditionallyFree.map`, `ProbabilityTheory.IsConditionallyFree.comap`,
  `ProbabilityTheory.isConditionallyFree_domRestrict_iff`,
  `ProbabilityTheory.IsConditionallyFreeElements.comp`,
  `ProbabilityTheory.IsConditionallyFreeElements.map`,
  `ProbabilityTheory.isConditionallyFreeElements_map_iff`,
  `ProbabilityTheory.isConditionallyFreeElements_domRestrict_iff`: functoriality and scalar
  restriction.
* `ProbabilityTheory.IsConditionallyFree.apply_mul_of_ne`,
  `ProbabilityTheory.IsConditionallyFree.apply_mul_mul_of_ne`,
  `ProbabilityTheory.IsConditionallyFree.apply_mul_mul_mul_of_ne`,
  `ProbabilityTheory.IsConditionallyFreeElements.apply_mul_of_ne`,
  `ProbabilityTheory.IsConditionallyFreeElements.apply_mul_mul_of_ne`,
  `ProbabilityTheory.IsConditionallyFreeElements.apply_mul_mul_mul_of_ne`: alternating mixed-moment
  identities of orders two, three, and four.
* `ProbabilityTheory.IsConditionallyFree.eqOn_iSup`,
  `ProbabilityTheory.IsConditionallyFree.eq_of_iSup_eq_top`,
  `ProbabilityTheory.IsConditionallyFree.iSup_fiber`,
  `ProbabilityTheory.IsConditionallyFreeElements.iSup_fiber`,
  `ProbabilityTheory.IsConditionallyFreeElements.adjoin_image_fiber`,
  `ProbabilityTheory.IsConditionallyFreeElements.eqOn_adjoin_range`,
  `ProbabilityTheory.IsConditionallyFreeElements.eq_of_adjoin_range_eq_top`: uniqueness on generated
  subalgebras and associativity under fiber grouping.
* `ProbabilityTheory.exists_isConditionallyFree_and_not`,
  `ProbabilityTheory.exists_isConditionallyFreeElements_and_not_isFreelyIndependentElements`,
  `ProbabilityTheory.exists_not_isConditionallyFreeElements`: domain-authentic `4 × 4` rational
  matrix separation and non-tautology witnesses.
-/
public section

open scoped Pointwise
open TauCeti

namespace ProbabilityTheory

variable {R A A' ι κ : Type*}

section Semiring

variable [CommSemiring R] [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A']

/-- A family of unital subalgebras `B : ι → Subalgebra R A` is *conditionally freely independent*
with respect to a pair of linear functionals `(φ, ψ)` if `B` is freely independent with respect to
`ψ` and `φ (a₁ * ⋯ * aₙ) = φ a₁ * ⋯ * φ aₙ` for every nonempty alternating word
`[(i₁, a₁), …, (iₙ, aₙ)]` whose letters satisfy `aⱼ ∈ B iⱼ` and `ψ aⱼ = 0`. -/
def IsConditionallyFree (φ ψ : A →ₗ[R] R) (B : ι → Subalgebra R A) : Prop :=
  IsFreelyIndependent ψ B ∧
    ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, ψ x.2 = 0) →
        φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod

/-- Definitional unfolding of `ProbabilityTheory.IsConditionallyFree`. -/
theorem isConditionallyFree_def (φ ψ : A →ₗ[R] R) (B : ι → Subalgebra R A) :
    IsConditionallyFree φ ψ B =
      (IsFreelyIndependent ψ B ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, ψ x.2 = 0) →
            φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsConditionallyFree` via `ψ`-freeness and factorization
of `φ` on nonempty `ψ`-centered alternating words. -/
@[simp, grind =]
theorem isConditionallyFree_iff {φ ψ : A →ₗ[R] R} {B : ι → Subalgebra R A} :
    IsConditionallyFree φ ψ B ↔
      IsFreelyIndependent ψ B ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, ψ x.2 = 0) →
            φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod :=
  Iff.rfl

namespace IsConditionallyFree

variable {φ ψ : A →ₗ[R] R} {B C : ι → Subalgebra R A}

/-- Conditional freeness with respect to `(φ, ψ)` includes ordinary freeness with respect to the
conditioning functional `ψ`. -/
theorem isFreelyIndependent (h : IsConditionallyFree φ ψ B) : IsFreelyIndependent ψ B :=
  (isConditionallyFree_iff.mp h).1

/-- Under conditional freeness with respect to `(φ, ψ)`, `φ` factorizes on every nonempty
alternating word whose letters come from `B` and lie in `ker ψ`. -/
theorem apply_prod_eq_prod (h : IsConditionallyFree φ ψ B) {w : List (ι × A)} (hne : w ≠ [])
    (halt : (w.map Prod.fst).IsChain (· ≠ ·)) (hw : ∀ x ∈ w, x.2 ∈ B x.1)
    (hc : ∀ x ∈ w, ψ x.2 = 0) :
    φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod :=
  (isConditionallyFree_iff.mp h).2 w hne halt hw hc

/-- When `φ` is normalized (`φ 1 = 1`), `φ` factorizes on every (possibly empty) `ψ`-centered
alternating word with letters in `B`. -/
theorem apply_prod_eq_prod_of_one (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1)
    {w : List (ι × A)} (halt : (w.map Prod.fst).IsChain (· ≠ ·))
    (hw : ∀ x ∈ w, x.2 ∈ B x.1) (hc : ∀ x ∈ w, ψ x.2 = 0) :
    φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod := by
  rcases eq_or_ne w [] with rfl | hne
  · simpa using hφ
  · exact h.apply_prod_eq_prod hne halt hw hc

end IsConditionallyFree

/-- Conditional freeness with respect to `(ψ, ψ)` coincides with ordinary free independence with
respect to `ψ`. -/
@[simp high]
theorem isConditionallyFree_self_iff (ψ : A →ₗ[R] R) (B : ι → Subalgebra R A) :
    IsConditionallyFree ψ ψ B ↔ IsFreelyIndependent ψ B := by
  rw [isConditionallyFree_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun w hne halt hw hc ↦ ?_⟩⟩
  rw [isFreelyIndependent_iff.mp h w hne halt hw hc]
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w hne
  exact (List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, hc x hx⟩)).symm

/-- Every family of subalgebras indexed by a subsingleton type is conditionally free: any nonempty
alternating word has length one, on which factorization of `φ` is tautological. -/
theorem isConditionallyFree_of_subsingleton [Subsingleton ι] (φ ψ : A →ₗ[R] R)
    (B : ι → Subalgebra R A) : IsConditionallyFree φ ψ B := by
  rw [isConditionallyFree_iff]
  refine ⟨isFreelyIndependent_of_subsingleton ψ B, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, w⟩⟩) hne halt - -
  · exact (hne rfl).elim
  · simp
  · simp only [List.map_cons, List.isChain_cons_cons] at halt
    exact (halt.1 (Subsingleton.elim _ _)).elim

/-- An indexed family of elements `a : ι → A` is *conditionally freely independent* with respect
to `(φ, ψ)` when the unital subalgebras `Algebra.adjoin R {a i}` they generate are conditionally
freely independent. -/
def IsConditionallyFreeElements (φ ψ : A →ₗ[R] R) (a : ι → A) : Prop :=
  IsConditionallyFree φ ψ fun i ↦ Algebra.adjoin R {a i}

/-- Definitional unfolding of `ProbabilityTheory.IsConditionallyFreeElements`. -/
theorem isConditionallyFreeElements_def (φ ψ : A →ₗ[R] R) (a : ι → A) :
    IsConditionallyFreeElements φ ψ a =
      IsConditionallyFree φ ψ (fun i ↦ Algebra.adjoin R {a i}) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsConditionallyFreeElements` via the generated
single-element unital subalgebras. -/
@[simp, grind =]
theorem isConditionallyFreeElements_iff {φ ψ : A →ₗ[R] R} {a : ι → A} :
    IsConditionallyFreeElements φ ψ a ↔
      IsConditionallyFree φ ψ fun i ↦ Algebra.adjoin R {a i} :=
  Iff.rfl

/-- Conditional freeness of elements with respect to `(φ, ψ)` implies ordinary free independence of
the elements with respect to `ψ`. -/
theorem IsConditionallyFreeElements.isFreelyIndependentElements {φ ψ : A →ₗ[R] R} {a : ι → A}
    (h : IsConditionallyFreeElements φ ψ a) : IsFreelyIndependentElements ψ a :=
  isFreelyIndependentElements_iff.mpr (isConditionallyFreeElements_iff.mp h).isFreelyIndependent

/-- Conditional freeness of elements with respect to `(ψ, ψ)` coincides with ordinary free
independence of elements with respect to `ψ`. -/
@[simp high]
theorem isConditionallyFreeElements_self_iff (ψ : A →ₗ[R] R) (a : ι → A) :
    IsConditionallyFreeElements ψ ψ a ↔ IsFreelyIndependentElements ψ a := by
  rw [isConditionallyFreeElements_iff, isConditionallyFree_self_iff,
    isFreelyIndependentElements_iff]

/-- Every family of elements indexed by a subsingleton type is conditionally freely independent. -/
theorem isConditionallyFreeElements_of_subsingleton [Subsingleton ι] (φ ψ : A →ₗ[R] R)
    (a : ι → A) : IsConditionallyFreeElements φ ψ a :=
  isConditionallyFreeElements_iff.mpr (isConditionallyFree_of_subsingleton φ ψ _)

/-- Elements `a i` are conditionally freely independent with respect to `(φ, ψ)` if and only if
they are freely independent with respect to `ψ` and `φ` factorizes on every nonempty alternating
univariate polynomial word whose factors are `ψ`-centered. -/
theorem isConditionallyFreeElements_iff_polynomial {φ ψ : A →ₗ[R] R} {a : ι → A} :
    IsConditionallyFreeElements φ ψ a ↔
      IsFreelyIndependentElements ψ a ∧
        ∀ w : List (ι × Polynomial R), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, ψ (Polynomial.aeval (R := R) (a x.1) x.2) = 0) →
            φ (w.map fun x ↦ Polynomial.aeval (R := R) (a x.1) x.2).prod =
              (w.map fun x ↦ φ (Polynomial.aeval (R := R) (a x.1) x.2)).prod := by
  rw [isConditionallyFreeElements_iff, isConditionallyFree_iff, isFreelyIndependentElements_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hne halt hc ↦ ?_, fun h w hne halt hw hc ↦ ?_⟩
  · let w' : List (ι × A) := w.map fun x ↦ (x.1, Polynomial.aeval (R := R) (a x.1) x.2)
    have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w', List.map_map]
    have hsnd : w'.map Prod.snd = w.map fun x ↦ Polynomial.aeval (R := R) (a x.1) x.2 := by
      simp [w', List.map_map]
    have hphi : (w'.map fun x ↦ φ x.2) =
        w.map fun x ↦ φ (Polynomial.aeval (R := R) (a x.1) x.2) := by
      simp [w', List.map_map]
    rw [← hsnd, ← hphi]
    refine h w' (by simpa [w'] using hne) (hfst ▸ halt) ?_ ?_
    · simp only [w', List.mem_map]
      rintro _ ⟨x, -, rfl⟩
      exact Polynomial.aeval_mem_adjoin_singleton R (a x.1)
    · simp only [w', List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hc x hx
  · classical
    let p (x : ι × A) : Polynomial R :=
      if hx : x ∈ w then
        Classical.choose (Algebra.adjoin_mem_exists_aeval (R := R) (x := a x.1) (hw x hx))
      else 0
    have hp (x : ι × A) (hx : x ∈ w) :
        Polynomial.aeval (R := R) (a x.1) (p x) = x.2 := by
      simp only [p, dite_eq_left hx]
      exact Classical.choose_spec
        (Algebra.adjoin_mem_exists_aeval (R := R) (x := a x.1) (hw x hx))
    let w' : List (ι × Polynomial R) := w.map fun x ↦ (x.1, p x)
    have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w']
    have heval : (w'.map fun x ↦ Polynomial.aeval (R := R) (a x.1) x.2) = w.map Prod.snd := by
      simp only [w', List.map_map]
      exact List.map_congr_left fun x hx ↦ hp x hx
    have hphi : (w'.map fun x ↦ φ (Polynomial.aeval (R := R) (a x.1) x.2)) =
        w.map fun x ↦ φ x.2 := by
      simp only [w', List.map_map]
      exact List.map_congr_left fun x hx ↦ congrArg φ (hp x hx)
    rw [← heval, ← hphi]
    refine h w' (by simpa [w'] using hne) (hfst ▸ halt) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    simpa only [hp x hx] using hc x hx

/-! ### Functoriality and scalar restriction -/

namespace IsConditionallyFree

variable {φ ψ : A →ₗ[R] R} {B C : ι → Subalgebra R A}

/-- Conditional freeness passes to smaller unital subalgebras. -/
theorem mono (h : IsConditionallyFree φ ψ B) (hCB : ∀ i, C i ≤ B i) :
    IsConditionallyFree φ ψ C := by
  rw [isConditionallyFree_iff]
  exact ⟨h.isFreelyIndependent.mono hCB,
    fun w hne halt hw hc ↦ h.apply_prod_eq_prod hne halt (fun x hx ↦ hCB x.1 (hw x hx)) hc⟩

/-- Conditional freeness passes to subfamilies along an injective reindexing `e : κ → ι`. -/
theorem comp (h : IsConditionallyFree φ ψ B) {e : κ → ι} (he : Function.Injective e) :
    IsConditionallyFree φ ψ (B ∘ e) := by
  rw [isConditionallyFree_iff]
  refine ⟨h.isFreelyIndependent.comp he, fun w hne halt hw hc ↦ ?_⟩
  simpa [List.map_map, Function.comp_def] using
    h.apply_prod_eq_prod (w := w.map (Prod.map e id)) (by simpa using hne)
      (by simpa [List.map_map, List.isChain_map, he.ne_iff] using halt)
      (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hw y hy)
      (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hc y hy)

/-- Conditional freeness is transported along an algebra homomorphism `f : A →ₐ[R] A'`
intertwining both functionals (`φ'.comp f.toLinearMap = φ` and `ψ'.comp f.toLinearMap = ψ`). -/
theorem map (h : IsConditionallyFree φ ψ B) (f : A →ₐ[R] A') {φ' ψ' : A' →ₗ[R] R}
    (hφ : φ'.comp f.toLinearMap = φ) (hψ : ψ'.comp f.toLinearMap = ψ) :
    IsConditionallyFree φ' ψ' fun i ↦ (B i).map f := by
  rw [isConditionallyFree_iff]
  refine ⟨h.isFreelyIndependent.map f hψ, fun w hne halt hw hc ↦ ?_⟩
  choose g hgB hgf using fun x (hx : x ∈ w) ↦ Subalgebra.mem_map.mp (hw x hx)
  have hφ_app (a : A) : φ' (f a) = φ a := by simpa using LinearMap.congr_fun hφ a
  have hψ_app (a : A) : ψ' (f a) = ψ a := by simpa using LinearMap.congr_fun hψ a
  let w' : List (ι × A) := w.pmap (fun x hx ↦ (x.1, g x hx)) fun _ hx ↦ hx
  have hsnd : (w'.map Prod.snd).map f = w.map Prod.snd := by simp [w', List.map_pmap, hgf]
  have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w', List.map_pmap]
  have hphi : (w'.map fun x ↦ φ x.2) = w.map fun x ↦ φ' x.2 := by
    simp [w', List.map_pmap, ← hφ_app, hgf]
  rw [← hsnd, ← map_list_prod, hφ_app, ← hphi]
  refine h.apply_prod_eq_prod (by simpa [w'] using hne) (hfst ▸ halt) (fun y hy ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hy
    exact hgB x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hy
    rw [← hψ_app, hgf]
    exact hc x hx

/-- Pulling back a conditionally free family and both functionals along an algebra homomorphism
`f : A →ₐ[R] A'` preserves conditional freeness without requiring injectivity of `f`. -/
theorem comap {φ' ψ' : A' →ₗ[R] R} {B' : ι → Subalgebra R A'}
    (h : IsConditionallyFree φ' ψ' B') (f : A →ₐ[R] A') :
    IsConditionallyFree (φ'.comp f.toLinearMap) (ψ'.comp f.toLinearMap)
      fun i ↦ (B' i).comap f := by
  rw [isConditionallyFree_iff]
  refine ⟨h.isFreelyIndependent.comap f, fun w hne halt hw hc ↦ ?_⟩
  have hz := h.apply_prod_eq_prod (w := w.map (Prod.map id f)) (by simpa using hne)
    (by simpa [List.map_map, Function.comp_def] using halt)
    (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hw x hx)
    (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hc x hx)
  simpa [List.map_map, Function.comp_def, map_list_prod] using hz

end IsConditionallyFree

/-- For a normalized conditioning functional (`ψ 1 = 1`), subalgebras equal to the scalars `⊥`
outside a set `s` may be added to or removed from a conditionally free family without affecting
conditional freeness. -/
theorem isConditionallyFree_domRestrict_iff {φ ψ : A →ₗ[R] R} (hψ : ψ 1 = 1)
    {B : ι → Subalgebra R A} {s : Set ι} (hs : ∀ i ∉ s, B i = ⊥) :
    IsConditionallyFree φ ψ (s.domRestrict B) ↔ IsConditionallyFree φ ψ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp Subtype.val_injective⟩
  rw [isConditionallyFree_iff]
  refine ⟨(isFreelyIndependent_domRestrict_iff hψ hs).mp h.isFreelyIndependent,
    fun w hne halt hw hc ↦ ?_⟩
  by_cases hsw : ∀ x ∈ w, x.1 ∈ s
  · let w' : List (s × A) := w.pmap (fun x hx ↦ (⟨x.1, hx⟩, x.2)) hsw
    have hsnd : w'.map Prod.snd = w.map Prod.snd := by simp [w', List.map_pmap]
    have hphi : (w'.map fun x ↦ φ x.2) = w.map fun x ↦ φ x.2 := by simp [w', List.map_pmap]
    have hfst : (w'.map Prod.fst).map Subtype.val = w.map Prod.fst := by simp [w', List.map_pmap]
    rw [← hfst, List.isChain_map] at halt
    rw [← hsnd, ← hphi]
    refine h.apply_prod_eq_prod (by simpa [w'] using hne)
      (halt.imp fun _ _ hab heq ↦ hab (congrArg Subtype.val heq)) (fun y hy ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hy
      exact hw x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hy
      exact hc x hx
  · push Not at hsw
    obtain ⟨x, hx, hxs⟩ := hsw
    obtain ⟨c, hcx⟩ := Algebra.mem_bot.mp (hs x.1 hxs ▸ hw x hx)
    have hx0 : x.2 = 0 := by
      have hcx0 := hc x hx
      rw [← hcx, Algebra.algebraMap_eq_smul_one, map_smul, hψ, smul_eq_mul, mul_one] at hcx0
      rw [← hcx, hcx0, map_zero]
    have hφx0 : φ x.2 = 0 := by rw [hx0, map_zero]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, hx0⟩), map_zero,
      List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, hφx0⟩)]

namespace IsConditionallyFreeElements

variable {φ ψ : A →ₗ[R] R} {a : ι → A}

/-- A subfamily of a conditionally freely independent family of elements selected by an injective
reindexing `e : κ → ι` is conditionally freely independent. -/
theorem comp (h : IsConditionallyFreeElements φ ψ a) {e : κ → ι} (he : Function.Injective e) :
    IsConditionallyFreeElements φ ψ (a ∘ e) :=
  isConditionallyFreeElements_iff.mpr ((isConditionallyFreeElements_iff.mp h).comp he)

/-- An algebra homomorphism intertwining both functionals sends conditionally freely independent
elements to conditionally freely independent elements. -/
theorem map (h : IsConditionallyFreeElements φ ψ a) (f : A →ₐ[R] A') {φ' ψ' : A' →ₗ[R] R}
    (hφ : φ'.comp f.toLinearMap = φ) (hψ : ψ'.comp f.toLinearMap = ψ) :
    IsConditionallyFreeElements φ' ψ' (f ∘ a) := by
  rw [isConditionallyFreeElements_iff]
  simpa only [Function.comp_apply, AlgHom.map_adjoin_singleton] using
    (isConditionallyFreeElements_iff.mp h).map f hφ hψ

end IsConditionallyFreeElements

/-- Conditional free independence of elements can be tested after applying an algebra homomorphism
`f : A →ₐ[R] A'`, provided both functionals are pulled back along `f`. -/
theorem isConditionallyFreeElements_map_iff (φ' ψ' : A' →ₗ[R] R) (f : A →ₐ[R] A') (a : ι → A) :
    IsConditionallyFreeElements φ' ψ' (f ∘ a) ↔
      IsConditionallyFreeElements (φ'.comp f.toLinearMap) (ψ'.comp f.toLinearMap) a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f rfl rfl⟩
  rw [isConditionallyFreeElements_iff]
  apply ((isConditionallyFreeElements_iff.mp h).comap f).mono
  intro i
  rw [Function.comp_apply, ← AlgHom.map_adjoin_singleton]
  exact Subalgebra.map_le.mp le_rfl

/-- For a normalized conditioning functional `ψ 1 = 1`, scalar-valued elements outside `s` can be
added to or removed from an indexed family without changing conditional free independence. -/
theorem isConditionallyFreeElements_domRestrict_iff {φ ψ : A →ₗ[R] R} (hψ : ψ 1 = 1)
    {a : ι → A} {s : Set ι} (hs : ∀ i ∉ s, ∃ r : R, a i = algebraMap R A r) :
    IsConditionallyFreeElements φ ψ (s.domRestrict a) ↔ IsConditionallyFreeElements φ ψ a := by
  rw [isConditionallyFreeElements_iff, isConditionallyFreeElements_iff]
  have hfamily : (fun i : s ↦ Algebra.adjoin R {s.domRestrict a i}) =
      s.domRestrict (fun i ↦ Algebra.adjoin R {a i}) := by
    funext i
    rw [Set.domRestrict_apply, Set.domRestrict_apply]
  rw [hfamily]
  apply isConditionallyFree_domRestrict_iff hψ
  intro i hi
  obtain ⟨r, hr⟩ := hs i hi
  simpa only [hr] using Algebra.adjoin_singleton_algebraMap A r

end Semiring

section Ring

variable [CommRing R] [Ring A] [Algebra R A]

/-! ### Alternating mixed moments, uniqueness, and fiber grouping -/

namespace IsConditionallyFree

variable {φ ψ : A →ₗ[R] R} {B : ι → Subalgebra R A}

/-- The first alternating mixed moment of a conditionally free family factorizes under `φ`:
for normalized functionals (`φ 1 = 1` and `ψ 1 = 1`) and letters `a ∈ B i`, `b ∈ B j` with
`i ≠ j`, `φ (a * b) = φ a * φ b`. -/
theorem apply_mul_of_ne (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {i j : ι} (hij : i ≠ j) {a b : A} (ha : a ∈ B i) (hb : b ∈ B j) :
    φ (a * b) = φ a * φ b := by
  have h₀ := h.apply_prod_eq_prod
    (w := [(i, a - algebraMap R A (ψ a)), (j, b - algebraMap R A (ψ b))])
    (by simp) (by simpa using hij) (by simp [sub_mem, ha, hb])
    (by simp [Algebra.algebraMap_eq_smul_one, hψ])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, map_sub, map_smul, smul_eq_mul, hφ] at h₀
  linear_combination h₀

/-- The alternating mixed moment of order three of a conditionally free family: for normalized
functionals (`φ 1 = 1` and `ψ 1 = 1`), `i ≠ j`, `a, a' ∈ B i`, and `b ∈ B j`,
`φ (a * b * a') = ψ b * φ (a * a') + (φ b - ψ b) * φ a * φ a'`. -/
theorem apply_mul_mul_of_ne (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {i j : ι} (hij : i ≠ j) {a b a' : A} (ha : a ∈ B i) (hb : b ∈ B j) (ha' : a' ∈ B i) :
    φ (a * b * a') = ψ b * φ (a * a') + (φ b - ψ b) * φ a * φ a' := by
  have h₀ := h.apply_prod_eq_prod
    (w := [(i, a - algebraMap R A (ψ a)), (j, b - algebraMap R A (ψ b)),
      (i, a' - algebraMap R A (ψ a'))])
    (by simp) (by simp [hij, hij.symm]) (by simp [sub_mem, ha, hb, ha'])
    (by simp [Algebra.algebraMap_eq_smul_one, hψ])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, map_sub, map_smul, smul_eq_mul, hφ] at h₀
  have h₁ := h.apply_mul_of_ne hφ hψ hij ha hb
  have h₂ := h.apply_mul_of_ne hφ hψ hij.symm hb ha'
  rw [mul_assoc]
  linear_combination h₀ + ψ a' * h₁ + ψ a * h₂

/-- The alternating mixed moment of order four of a conditionally free family: for normalized
functionals (`φ 1 = 1` and `ψ 1 = 1`), `i ≠ j`, `a, a' ∈ B i`, and `b, b' ∈ B j`,
`φ (a * b * a' * b') =
  ψ b * (φ (a * a') - φ a * φ a') * φ b' + ψ a' * φ a * (φ (b * b') - φ b * φ b') +
    φ a * φ b * φ a' * φ b'`.
When `φ = ψ`, this specializes to Voiculescu's fourth-order free moment identity. -/
theorem apply_mul_mul_mul_of_ne (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {i j : ι} (hij : i ≠ j) {a b a' b' : A} (ha : a ∈ B i) (hb : b ∈ B j) (ha' : a' ∈ B i)
    (hb' : b' ∈ B j) :
    φ (a * b * a' * b') =
      ψ b * (φ (a * a') - φ a * φ a') * φ b' +
        ψ a' * φ a * (φ (b * b') - φ b * φ b') +
        φ a * φ b * φ a' * φ b' := by
  have h₀ := h.apply_prod_eq_prod
    (w := [(i, a - algebraMap R A (ψ a)), (j, b - algebraMap R A (ψ b)),
      (i, a' - algebraMap R A (ψ a')), (j, b' - algebraMap R A (ψ b'))])
    (by simp) (by simp [hij, hij.symm]) (by simp [sub_mem, ha, hb, ha', hb'])
    (by simp [Algebra.algebraMap_eq_smul_one, hψ])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, map_sub, map_smul, smul_eq_mul, hφ] at h₀
  have h₁ := h.apply_mul_mul_of_ne hφ hψ hij ha hb ha'
  have h₂ := h.apply_mul_mul_of_ne hφ hψ hij.symm hb ha' hb'
  have h₃ := h.apply_mul_of_ne hφ hψ hij ha (mul_mem hb hb')
  have h₄ := h.apply_mul_of_ne hφ hψ hij (mul_mem ha ha') hb'
  have h₅ := h.apply_mul_of_ne hφ hψ hij ha hb
  have h₆ := h.apply_mul_of_ne hφ hψ hij ha hb'
  have h₇ := h.apply_mul_of_ne hφ hψ hij.symm hb ha'
  have h₈ := h.apply_mul_of_ne hφ hψ hij ha' hb'
  simp only [mul_assoc] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linear_combination h₀ + ψ b' * h₁ + ψ a * h₂ + ψ a' * h₃ + ψ b * h₄ -
    ψ a' * ψ b' * h₅ - ψ b * ψ a' * h₆ - ψ a * ψ b' * h₇ - ψ a * ψ b * h₈

/-- Conditional freeness determines both functionals on the generated subalgebra `⨆ i, B i` from
their restrictions to the individual members `B i`. -/
theorem eqOn_iSup {φ₁ φ₂ ψ₁ ψ₂ : A →ₗ[R] R}
    (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1) (hψ₁ : ψ₁ 1 = 1)
    (hc₁ : IsConditionallyFree φ₁ ψ₁ B) (hc₂ : IsConditionallyFree φ₂ ψ₂ B)
    (hφ : ∀ i, Set.EqOn φ₁ φ₂ (B i)) (hψ : ∀ i, Set.EqOn ψ₁ ψ₂ (B i)) :
    Set.EqOn φ₁ φ₂ (⨆ i, B i : Subalgebra R A) := by
  intro x hx
  have hspan := toSubmodule_iSup_eq_span_insert_one_centeredAlternatingProds hψ₁ B
  have hx' : x ∈ Submodule.span R (insert 1 (centeredAlternatingProds ψ₁ B)) :=
    hspan ▸ (Subalgebra.mem_toSubmodule _).mpr hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem p hp =>
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hφ₁.trans hφ₂.symm
    · obtain ⟨w, hne, halt, hw, hc, rfl⟩ := mem_centeredAlternatingProds.mp hp
      have hc' : ∀ y ∈ w, ψ₂ y.2 = 0 :=
        fun y hy ↦ (hψ y.1 (hw y hy)).symm.trans (hc y hy)
      rw [hc₁.apply_prod_eq_prod hne halt hw hc, hc₂.apply_prod_eq_prod hne halt hw hc']
      exact congrArg List.prod (List.map_congr_left fun y hy ↦ hφ y.1 (hw y hy))
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, map_smul, hy]

/-- If a generating family `B` (`⨆ i, B i = ⊤`) is conditionally free with respect to two pairs of
normalized functionals `(φ₁, ψ₁)` and `(φ₂, ψ₂)` that agree on every `B i`, then `φ₁ = φ₂`. -/
theorem eq_of_iSup_eq_top {φ₁ φ₂ ψ₁ ψ₂ : A →ₗ[R] R}
    (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1) (hψ₁ : ψ₁ 1 = 1)
    (hc₁ : IsConditionallyFree φ₁ ψ₁ B) (hc₂ : IsConditionallyFree φ₂ ψ₂ B)
    (hφ : ∀ i, Set.EqOn φ₁ φ₂ (B i)) (hψ : ∀ i, Set.EqOn ψ₁ ψ₂ (B i))
    (htop : ⨆ i, B i = ⊤) : φ₁ = φ₂ :=
  LinearMap.ext fun x ↦
    eqOn_iSup hφ₁ hφ₂ hψ₁ hc₁ hc₂ hφ hψ (show x ∈ (⨆ i, B i : Subalgebra R A) by
      rw [htop]; exact Algebra.mem_top)

/-- Juxtaposing a nonempty `ψ`-centered alternating word over the fiber `g ⁻¹' {k}` with a
(possibly empty) `ψ`-centered alternating word not starting in `g ⁻¹' {k}` yields a `ψ`-centered
alternating word starting in `g ⁻¹' {k}` on which `φ` factorizes across the two factors. -/
private theorem mul_mem_span_and_apply_mul_of_fiber
    (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1) (g : ι → κ) {k : κ}
    {p : A} (hp : p ∈ centeredAlternatingProds ψ fun i : {i // g i = k} ↦ B i)
    {q : A}
    (hq : q ∈ {p' : A | ∃ w : List (ι × A), (w.map Prod.fst).IsChain (· ≠ ·) ∧
      (∀ x ∈ w, x.2 ∈ B x.1) ∧ (∀ x ∈ w, ψ x.2 = 0) ∧ (∀ y ∈ w.head?, g y.1 ≠ k) ∧
      (w.map Prod.snd).prod = p'}) :
    (∀ k', k' ≠ k → p * q ∈ {p' : A | ∃ w : List (ι × A), (w.map Prod.fst).IsChain (· ≠ ·) ∧
      (∀ x ∈ w, x.2 ∈ B x.1) ∧ (∀ x ∈ w, ψ x.2 = 0) ∧ (∀ y ∈ w.head?, g y.1 ≠ k') ∧
      (w.map Prod.snd).prod = p'}) ∧
      φ (p * q) = φ p * φ q := by
  obtain ⟨w₁, hne₁, halt₁, hw₁, hc₁, rfl⟩ := mem_centeredAlternatingProds.mp hp
  obtain ⟨w₂, halt₂, hw₂, hc₂, hg₂, rfl⟩ := hq
  obtain ⟨z, w₁', rfl⟩ := List.exists_cons_of_ne_nil hne₁
  let f : {i // g i = k} × A → ι × A := Prod.map Subtype.val id
  let u : List (ι × A) := (z :: w₁').map f
  have hu_ne : u ≠ [] := by simp [u]
  have hfst : u.map Prod.fst = ((z :: w₁').map Prod.fst).map Subtype.val := by
    simp [u, f, List.map_map]
  have halt_u : (u.map Prod.fst).IsChain (· ≠ ·) := by
    rw [hfst, List.isChain_map]
    exact halt₁.imp fun _ _ hab heq ↦ hab (Subtype.val_injective heq)
  have halt_app : ((u ++ w₂).map Prod.fst).IsChain (· ≠ ·) := by
    rw [List.map_append, List.isChain_append]
    refine ⟨halt_u, halt₂, fun a ha b hb hab ↦ ?_⟩
    rw [hfst] at ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_getLast? ha)
    rw [List.head?_map, Option.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    exact hg₂ y hy (hab ▸ t.property)
  have hwu : ∀ x ∈ u, x.2 ∈ B x.1 := by
    simp only [u, f, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hw₁ x hx
  have hcu : ∀ x ∈ u, ψ x.2 = 0 := by
    simp only [u, f, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hc₁ x hx
  have hw_app : ∀ x ∈ u ++ w₂, x.2 ∈ B x.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [hwu x hx, hw₂ x hx]
  have hc_app : ∀ x ∈ u ++ w₂, ψ x.2 = 0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [hcu x hx, hc₂ x hx]
  have hsnd_u : (u.map Prod.snd).prod = ((z :: w₁').map Prod.snd).prod := by
    simp [u, f, Function.comp_def]
  have hphi_u : (u.map fun x ↦ φ x.2).prod = ((z :: w₁').map fun x ↦ φ x.2).prod := by
    simp [u, f, Function.comp_def]
  refine ⟨fun k' hk' ↦ ⟨u ++ w₂, halt_app, hw_app, hc_app, ?_, ?_⟩, ?_⟩
  · simp [u, f, z.1.property, hk'.symm]
  · rw [List.map_append, List.prod_append, hsnd_u]
  · calc
      φ (((z :: w₁').map Prod.snd).prod * (w₂.map Prod.snd).prod)
          = φ (((u ++ w₂).map Prod.snd).prod) := by
            rw [List.map_append, List.prod_append, hsnd_u]
      _ = ((u ++ w₂).map fun x ↦ φ x.2).prod :=
        h.apply_prod_eq_prod (by simp [u]) halt_app hw_app hc_app
      _ = (u.map fun x ↦ φ x.2).prod * (w₂.map fun x ↦ φ x.2).prod := by simp
      _ = φ ((z :: w₁').map Prod.snd).prod * φ (w₂.map Prod.snd).prod := by
        rw [← hsnd_u, h.apply_prod_eq_prod hu_ne halt_u hwu hcu,
          h.apply_prod_eq_prod_of_one hφ halt₂ hw₂ hc₂]

/-- **Associativity (fiber grouping) of conditional free independence.** For normalized functionals
(`φ 1 = 1` and `ψ 1 = 1`) and any map `g : ι → κ`, the subalgebras `⨆ (i) (_ : g i = k), B i`
generated over the fibers of `g` are conditionally freely independent with respect to `(φ, ψ)`. -/
theorem iSup_fiber (h : IsConditionallyFree φ ψ B) (hφ : φ 1 = 1) (hψ : ψ 1 = 1) (g : ι → κ) :
    IsConditionallyFree φ ψ fun k ↦ ⨆ (i) (_ : g i = k), B i := by
  rw [isConditionallyFree_iff]
  refine ⟨h.isFreelyIndependent.iSup_fiber hψ g, ?_⟩
  let S (k : κ) : Set A := centeredAlternatingProds ψ fun i : {i // g i = k} ↦ B i
  let T (k : κ) : Set A :=
    {p | ∃ w : List (ι × A), (w.map Prod.fst).IsChain (· ≠ ·) ∧
      (∀ x ∈ w, x.2 ∈ B x.1) ∧ (∀ x ∈ w, ψ x.2 = 0) ∧ (∀ y ∈ w.head?, g y.1 ≠ k) ∧
      (w.map Prod.snd).prod = p}
  have hS {k : κ} {x : A} (hx : x ∈ ⨆ (i) (_ : g i = k), B i) (hx0 : ψ x = 0) :
      x ∈ Submodule.span R (S k) :=
    ((h.isFreelyIndependent.comp Subtype.val_injective).mem_span_centeredAlternatingProds_iff
      hψ).mpr
      ⟨by rwa [Function.comp_def, iSup_subtype], hx0⟩
  have hstep {k : κ} {x : A} (hx : x ∈ Submodule.span R (S k))
      {q : A} (hq : q ∈ Submodule.span R (T k)) :
      (∀ k', k' ≠ k → x * q ∈ Submodule.span R (T k')) ∧ φ (x * q) = φ x * φ q := by
    induction hx using Submodule.span_induction with
    | mem p hp =>
      induction hq using Submodule.span_induction with
      | mem q₀ hq₀ =>
        obtain ⟨hmem, hmul⟩ := h.mul_mem_span_and_apply_mul_of_fiber hφ g hp hq₀
        exact ⟨fun k' hk' ↦ Submodule.subset_span (hmem k' hk'), hmul⟩
      | zero => simp
      | add q₁ q₂ _ _ ih₁ ih₂ =>
        refine ⟨fun k' hk' ↦ ?_, ?_⟩
        · rw [mul_add]
          exact add_mem (ih₁.1 k' hk') (ih₂.1 k' hk')
        · rw [mul_add, map_add, map_add, ih₁.2, ih₂.2, mul_add]
      | smul r q₀ _ ih =>
        refine ⟨fun k' hk' ↦ ?_, ?_⟩
        · rw [mul_smul_comm]
          exact Submodule.smul_mem _ r (ih.1 k' hk')
        · rw [mul_smul_comm, map_smul, map_smul, ih.2, smul_eq_mul, smul_eq_mul, mul_left_comm]
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      refine ⟨fun k' hk' ↦ ?_, ?_⟩
      · rw [add_mul]
        exact add_mem (ih₁.1 k' hk') (ih₂.1 k' hk')
      · rw [add_mul, map_add, map_add, ih₁.2, ih₂.2, add_mul]
    | smul r x₀ _ ih =>
      refine ⟨fun k' hk' ↦ ?_, ?_⟩
      · rw [smul_mul_assoc]
        exact Submodule.smul_mem _ r (ih.1 k' hk')
      · rw [smul_mul_assoc, map_smul, map_smul, ih.2, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h1 (k : κ) : (1 : A) ∈ Submodule.span R (T k) :=
    Submodule.subset_span ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  have hword : ∀ (u : List (κ × A)) (x : κ × A),
      ((x :: u).map Prod.fst).IsChain (· ≠ ·) →
      (∀ y ∈ x :: u, y.2 ∈ (⨆ (i) (_ : g i = y.1), B i) ∧ ψ y.2 = 0) →
      (∀ k', k' ≠ x.1 → ((x :: u).map Prod.snd).prod ∈ Submodule.span R (T k')) ∧
        φ ((x :: u).map Prod.snd).prod = ((x :: u).map fun y ↦ φ y.2).prod := by
    intro u
    induction u with
    | nil =>
      intro x _ hx
      have hx_mem := hx x List.mem_cons_self
      obtain ⟨hmem, _⟩ := hstep (hS hx_mem.1 hx_mem.2) (h1 x.1)
      refine ⟨fun k' hk' ↦ by simpa using hmem k' hk', by simp⟩
    | cons y u ih =>
      intro x halt hxu
      simp only [List.map_cons, List.isChain_cons_cons] at halt
      have hx_mem := hxu x List.mem_cons_self
      obtain ⟨hy_mem, hy_prod⟩ :=
        ih y (by simpa using halt.2) fun z hz ↦ hxu z (List.mem_cons_of_mem _ hz)
      obtain ⟨hmem, hmul⟩ := hstep (hS hx_mem.1 hx_mem.2) (hy_mem x.1 halt.1)
      refine ⟨fun k' hk' ↦ by simpa only [List.map_cons, List.prod_cons] using hmem k' hk', ?_⟩
      rw [List.map_cons (a := x), List.prod_cons, hmul, hy_prod, List.map_cons (a := x),
        List.prod_cons]
  intro w hne halt hw hc
  obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact (hword u x halt fun y hy ↦ ⟨hw y hy, hc y hy⟩).2

end IsConditionallyFree

namespace IsConditionallyFreeElements

variable {φ ψ : A →ₗ[R] R} {a : ι → A}

/-- The first alternating mixed moment of two distinct conditionally freely independent elements
factorizes under `φ`: `φ (a i * a j) = φ (a i) * φ (a j)`. -/
theorem apply_mul_of_ne (h : IsConditionallyFreeElements φ ψ a) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {i j : ι} (hij : i ≠ j) : φ (a i * a j) = φ (a i) * φ (a j) :=
  (isConditionallyFreeElements_iff.mp h).apply_mul_of_ne hφ hψ hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)

/-- The alternating mixed moment of order three of two distinct conditionally freely independent
elements: `φ (a i * a j * a i) = ψ (a j) * φ (a i * a i) + (φ (a j) - ψ (a j)) * φ (a i) ^ 2`. -/
theorem apply_mul_mul_of_ne (h : IsConditionallyFreeElements φ ψ a) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {i j : ι} (hij : i ≠ j) :
    φ (a i * a j * a i) = ψ (a j) * φ (a i * a i) + (φ (a j) - ψ (a j)) * φ (a i) ^ 2 := by
  rw [(isConditionallyFreeElements_iff.mp h).apply_mul_mul_of_ne hφ hψ hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)
    (Algebra.self_mem_adjoin_singleton R _)]
  ring

/-- The alternating mixed moment of order four of two distinct conditionally freely independent
elements:
`φ (a i * a j * a i * a j) =
  ψ (a j) * (φ (a i * a i) - φ (a i) ^ 2) * φ (a j) +
    ψ (a i) * φ (a i) * (φ (a j * a j) - φ (a j) ^ 2) + φ (a i) ^ 2 * φ (a j) ^ 2`. -/
theorem apply_mul_mul_mul_of_ne (h : IsConditionallyFreeElements φ ψ a) (hφ : φ 1 = 1)
    (hψ : ψ 1 = 1) {i j : ι} (hij : i ≠ j) :
    φ (a i * a j * a i * a j) =
      ψ (a j) * (φ (a i * a i) - φ (a i) ^ 2) * φ (a j) +
        ψ (a i) * φ (a i) * (φ (a j * a j) - φ (a j) ^ 2) +
        φ (a i) ^ 2 * φ (a j) ^ 2 := by
  rw [(isConditionallyFreeElements_iff.mp h).apply_mul_mul_mul_of_ne hφ hψ hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)]
  ring

/-- Grouping conditionally freely independent elements along the fibers of `g : ι → κ` yields
conditionally freely independent fiber-supremum subalgebras `⨆ (i) (_ : g i = k), R[a i]`. -/
theorem iSup_fiber (h : IsConditionallyFreeElements φ ψ a) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (g : ι → κ) :
    IsConditionallyFree φ ψ fun k ↦ ⨆ (i) (_ : g i = k), Algebra.adjoin R {a i} :=
  (isConditionallyFreeElements_iff.mp h).iSup_fiber hφ hψ g

/-- Grouping conditionally freely independent elements along the fibers of `g : ι → κ` yields
conditionally freely independent generated subalgebras `Algebra.adjoin R (a '' (g ⁻¹' {k}))`. -/
theorem adjoin_image_fiber (h : IsConditionallyFreeElements φ ψ a) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (g : ι → κ) :
    IsConditionallyFree φ ψ fun k ↦ Algebra.adjoin R (a '' (g ⁻¹' {k})) := by
  have hEq (k : κ) :
      (⨆ (i) (_ : g i = k), Algebra.adjoin R {a i}) =
        Algebra.adjoin R (a '' (g ⁻¹' {k})) := by
    apply le_antisymm
    · refine iSup_le fun i ↦ iSup_le fun hi ↦ Algebra.adjoin_le ?_
      rintro _ (rfl : _ = a i)
      exact Algebra.subset_adjoin ⟨i, by simp [hi]⟩
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨i, hi, rfl⟩
      have hik : g i = k := by simpa using hi
      exact (le_iSup₂ (f := fun i (_ : g i = k) ↦ Algebra.adjoin R {a i}) i hik)
        (Algebra.subset_adjoin (Set.mem_singleton _))
  simpa only [hEq] using h.iSup_fiber hφ hψ g

/-- If two pairs of normalized functionals `(φ₁, ψ₁)` and `(φ₂, ψ₂)` make `a` conditionally free
and share all univariate polynomial moments in each `a i`, then `φ₁` and `φ₂` agree on
`Algebra.adjoin R (Set.range a)`. -/
theorem eqOn_adjoin_range {φ₁ φ₂ ψ₁ ψ₂ : A →ₗ[R] R}
    (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1) (hψ₁ : ψ₁ 1 = 1)
    (hc₁ : IsConditionallyFreeElements φ₁ ψ₁ a) (hc₂ : IsConditionallyFreeElements φ₂ ψ₂ a)
    (hmomφ : ∀ i (p : Polynomial R),
      φ₁ (Polynomial.aeval (R := R) (a i) p) = φ₂ (Polynomial.aeval (R := R) (a i) p))
    (hmomψ : ∀ i (p : Polynomial R),
      ψ₁ (Polynomial.aeval (R := R) (a i) p) = ψ₂ (Polynomial.aeval (R := R) (a i) p)) :
    Set.EqOn φ₁ φ₂ (Algebra.adjoin R (Set.range a)) := by
  have hadjoin : (⨆ i, Algebra.adjoin R {a i}) = Algebra.adjoin R (Set.range a) := by
    rw [← Algebra.adjoin_iUnion]
    congr 1
    ext x
    simp
  rw [← hadjoin]
  refine (isConditionallyFreeElements_iff.mp hc₁).eqOn_iSup hφ₁ hφ₂ hψ₁
    (isConditionallyFreeElements_iff.mp hc₂) (fun i x hx ↦ ?_) fun i x hx ↦ ?_
  · obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval (R := R) (x := a i) hx
    exact hmomφ i p
  · obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval (R := R) (x := a i) hx
    exact hmomψ i p

/-- If conditionally freely independent elements `a i` generate the ambient algebra `A`, their
univariate polynomial moments under `(φ, ψ)` uniquely determine `φ`. -/
theorem eq_of_adjoin_range_eq_top {φ₁ φ₂ ψ₁ ψ₂ : A →ₗ[R] R}
    (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1) (hψ₁ : ψ₁ 1 = 1)
    (hc₁ : IsConditionallyFreeElements φ₁ ψ₁ a) (hc₂ : IsConditionallyFreeElements φ₂ ψ₂ a)
    (hmomφ : ∀ i (p : Polynomial R),
      φ₁ (Polynomial.aeval (R := R) (a i) p) = φ₂ (Polynomial.aeval (R := R) (a i) p))
    (hmomψ : ∀ i (p : Polynomial R),
      ψ₁ (Polynomial.aeval (R := R) (a i) p) = ψ₂ (Polynomial.aeval (R := R) (a i) p))
    (htop : Algebra.adjoin R (Set.range a) = ⊤) : φ₁ = φ₂ := by
  ext x
  exact eqOn_adjoin_range hφ₁ hφ₂ hψ₁ hc₁ hc₂ hmomφ hmomψ (by rw [htop]; exact Algebra.mem_top)

end IsConditionallyFreeElements

end Ring

/-! ### Domain-authentic `4 × 4` rational matrix separation and non-tautology witnesses -/

section MatrixWitness

private def cfreePhi4 : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem cfreePhi4_apply (M : Matrix (Fin 4) (Fin 4) ℚ) : cfreePhi4 M = M 0 0 := rfl

private def cfreePsi4 : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ where
  toFun M := M 3 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cfreeSwap (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.single 0 k 1 + Matrix.single k 0 1

private theorem cfreeSwap_mul_self {k : Fin 4} (hk : k ≠ 0) :
    cfreeSwap k * cfreeSwap k = Matrix.single 0 0 1 + Matrix.single k k 1 := by
  have hk' : (0 : Fin 4) ≠ k := hk.symm
  simp [cfreeSwap, add_mul, mul_add, hk, hk', add_comm]

private abbrev cfreeOffSupport (k : Fin 4) (N : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  (∀ i : Fin 4, i ≠ 0 → i ≠ k → N i i = N 3 3) ∧
    ∀ i j : Fin 4, i ≠ j → ((i ≠ 0 ∧ i ≠ k) ∨ (j ≠ 0 ∧ j ≠ k)) → N i j = 0

private theorem mem_adjoin_cfreeSwap_of_psi_eq_zero {k : Fin 4} (hk3 : k ≠ 3)
    {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : M ∈ Algebra.adjoin ℚ {cfreeSwap k})
    (hψ : cfreePsi4 M = 0) :
    (∀ i j : Fin 4, i ≠ 0 → i ≠ k → M i j = 0) ∧
      (∀ i j : Fin 4, j ≠ 0 → j ≠ k → M i j = 0) := by
  let S : Subalgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) :=
    { carrier := {N | cfreeOffSupport k N}
      mul_mem' := by
        rintro A B ⟨hAd, hAo⟩ ⟨hBd, hBo⟩
        have hmul_row {i : Fin 4} (hi0 : i ≠ 0) (hik : i ≠ k) (j : Fin 4) :
            (A * B) i j = A 3 3 * B i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i, hAd i hi0 hik]
          · intro r _ hri
            rw [hAo i r hri.symm (Or.inl ⟨hi0, hik⟩), zero_mul]
          · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
        have hmul_col {j : Fin 4} (hj0 : j ≠ 0) (hjk : j ≠ k) (i : Fin 4) :
            (A * B) i j = A i j * B 3 3 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j, hBd j hj0 hjk]
          · intro r _ hrj
            rw [hBo r j hrj (Or.inr ⟨hj0, hjk⟩), mul_zero]
          · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
        have h33 : (A * B) 3 3 = A 3 3 * B 3 3 := hmul_row (by decide) hk3.symm 3
        refine ⟨fun i hi0 hik ↦ by rw [hmul_row hi0 hik i, hBd i hi0 hik, h33],
          fun i j hij hor ↦ ?_⟩
        rcases hor with ⟨hi0, hik⟩ | ⟨hj0, hjk⟩
        · rw [hmul_row hi0 hik j, hBo i j hij (Or.inl ⟨hi0, hik⟩), mul_zero]
        · rw [hmul_col hj0 hjk i, hAo i j hij (Or.inr ⟨hj0, hjk⟩), zero_mul]
      one_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ hij _ ↦ Matrix.one_apply_ne hij⟩
      add_mem' := fun hA hB ↦
        ⟨fun i hi0 hik ↦ by simp [hA.1 i hi0 hik, hB.1 i hi0 hik],
          fun i j hij hor ↦ by simp [hA.2 i j hij hor, hB.2 i j hij hor]⟩
      zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
      algebraMap_mem' := fun r ↦
        ⟨fun _ _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one],
          fun _ _ hij _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij]⟩ }
  have hle : Algebra.adjoin ℚ {cfreeSwap k} ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl : _ = cfreeSwap k)
    refine ⟨fun i hi0 hik ↦ ?_, fun i j _ hor ↦ ?_⟩
    · simp [cfreeSwap, hi0.symm, hik.symm, hk3]
    · rcases hor with ⟨hi0, hik⟩ | ⟨hj0, hjk⟩
      · simp [cfreeSwap, hi0.symm, hik.symm]
      · simp [cfreeSwap, hj0.symm, hjk.symm]
  obtain ⟨hMd, hMo⟩ := hle hM
  have hM33 : M 3 3 = 0 := hψ
  refine ⟨fun i j hi0 hik ↦ ?_, fun i j hj0 hjk ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact (hMd i hi0 hik).trans hM33
    · exact hMo i j hij (Or.inl ⟨hi0, hik⟩)
  · by_cases hij : i = j
    · subst hij; exact (hMd i hj0 hjk).trans hM33
    · exact hMo i j hij (Or.inr ⟨hj0, hjk⟩)

private theorem cfreeMatrixPair_isConditionallyFree :
    IsConditionallyFreeElements cfreePhi4 cfreePsi4 ![cfreeSwap 1, cfreeSwap 2] := by
  let a : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ := ![cfreeSwap 1, cfreeSwap 2]
  let idx : Fin 2 → Fin 4 := ![1, 2]
  have hsupp (t : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ}
      (hM : M ∈ Algebra.adjoin ℚ {a t}) (hψ : cfreePsi4 M = 0) :
      (∀ i j : Fin 4, i ≠ 0 → i ≠ idx t → M i j = 0) ∧
        (∀ i j : Fin 4, j ≠ 0 → j ≠ idx t → M i j = 0) := by
    fin_cases t
    · exact mem_adjoin_cfreeSwap_of_psi_eq_zero (by decide) hM hψ
    · exact mem_adjoin_cfreeSwap_of_psi_eq_zero (by decide) hM hψ
  have hword : ∀ (u : List (Fin 2 × Matrix (Fin 4) (Fin 4) ℚ))
      (x : Fin 2 × Matrix (Fin 4) (Fin 4) ℚ),
      ((x :: u).map Prod.fst).IsChain (· ≠ ·) →
      (∀ y ∈ x :: u, y.2 ∈ Algebra.adjoin ℚ {a y.1} ∧ cfreePsi4 y.2 = 0) →
      (∀ r : Fin 4, r ≠ 0 → r ≠ idx x.1 →
        ∀ j : Fin 4, ((x :: u).map Prod.snd).prod r j = 0) ∧
        ((x :: u).map Prod.snd).prod 0 0 = ((x :: u).map fun y ↦ y.2 0 0).prod := by
    intro u
    induction u with
    | nil =>
      intro x _ hx
      obtain ⟨hx_mem, hx_psi⟩ := hx x List.mem_cons_self
      obtain ⟨hrow, -⟩ := hsupp x.1 hx_mem hx_psi
      exact ⟨fun r hr0 hrk j ↦ by simpa using hrow r j hr0 hrk, by simp⟩
    | cons y u ih =>
      intro x halt hxu
      simp only [List.map_cons, List.isChain_cons_cons] at halt
      obtain ⟨hx_mem, hx_psi⟩ := hxu x List.mem_cons_self
      obtain ⟨hrow_x, hcol_x⟩ := hsupp x.1 hx_mem hx_psi
      obtain ⟨hrow_tail, h00_tail⟩ :=
        ih y (by simpa using halt.2) fun z hz ↦ hxu z (List.mem_cons_of_mem _ hz)
      have hidx_ne : idx x.1 ≠ idx y.1 := by
        have h12 : ∀ a b : Fin 2, a ≠ b → idx a ≠ idx b := by decide
        exact h12 x.1 y.1 halt.1
      have hidx0 : idx x.1 ≠ 0 := by
        have h0 : ∀ a : Fin 2, idx a ≠ 0 := by decide
        exact h0 x.1
      have hprod_entry (i j : Fin 4) :
          (x.2 * ((y :: u).map Prod.snd).prod) i j =
            x.2 i 0 * ((y :: u).map Prod.snd).prod 0 j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · intro r _ hr0
          by_cases hrk : r = idx x.1
          · subst hrk
            rw [hrow_tail (idx x.1) hidx0 hidx_ne j, mul_zero]
          · rw [hcol_x i r hr0 hrk, zero_mul]
        · intro h0
          exact (h0 (Finset.mem_univ 0)).elim
      refine ⟨fun r hr0 hrk j ↦ ?_, ?_⟩
      · rw [List.map_cons (a := x), List.prod_cons, hprod_entry, hrow_x r 0 hr0 hrk, zero_mul]
      · rw [List.map_cons (a := x), List.prod_cons, hprod_entry, h00_tail,
          List.map_cons (a := x), List.prod_cons]
  rw [isConditionallyFreeElements_iff, isConditionallyFree_iff]
  refine ⟨isFreelyIndependent_iff.mpr fun w hne halt hw hc ↦ ?_,
    fun w hne halt hw hc ↦ ?_⟩
  · obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h3 : (3 : Fin 4) ≠ idx x.1 := by
      have h3' : ∀ a : Fin 2, (3 : Fin 4) ≠ idx a := by decide
      exact h3' x.1
    exact (hword u x halt fun y hy ↦ ⟨hw y hy, hc y hy⟩).1 3 (by decide) h3 3
  · obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact (hword u x halt fun y hy ↦ ⟨hw y hy, hc y hy⟩).2

private theorem cfreeMatrixPair_not_isFreelyIndependentElements :
    ¬ IsFreelyIndependentElements cfreePhi4 ![cfreeSwap 1, cfreeSwap 2] := by
  intro hfree
  let u := cfreeSwap 1
  let v := cfreeSwap 2
  have hu_mem : u ∈ Algebra.adjoin ℚ {u} := Algebra.self_mem_adjoin_singleton ℚ u
  have hv_mem : v * v - 1 ∈ Algebra.adjoin ℚ {v} :=
    sub_mem (mul_mem (Algebra.self_mem_adjoin_singleton ℚ v)
      (Algebra.self_mem_adjoin_singleton ℚ v)) (one_mem _)
  have hu_phi : cfreePhi4 u = 0 := by simp [u, cfreeSwap]
  have hv_phi : cfreePhi4 (v * v - 1) = 0 := by
    have hv2 : v * v = Matrix.single 0 0 1 + Matrix.single 2 2 1 :=
      cfreeSwap_mul_self (by decide)
    simp [hv2]
  have hw := isFreelyIndependent_iff.mp (isFreelyIndependentElements_iff.mp hfree)
    [(0, u), (1, v * v - 1), (0, u)] (by simp) (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      exacts [hu_mem, hv_mem, hu_mem])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      exacts [hu_phi, hv_phi, hu_phi])
  have hval : cfreePhi4 (u * ((v * v - 1) * u)) = -1 := by
    have hv2 : v * v = Matrix.single 0 0 1 + Matrix.single 2 2 1 :=
      cfreeSwap_mul_self (by decide)
    have hvu : (v * v - 1) * u = -Matrix.single 1 0 1 := by
      rw [hv2, sub_mul, one_mul, add_mul]
      dsimp [u, cfreeSwap]
      simp [mul_add]
    have hprod : u * ((v * v - 1) * u) = -Matrix.single 0 0 1 := by
      rw [hvu, mul_neg]
      dsimp [u, cfreeSwap]
      simp [add_mul]
    rw [hprod]
    simp
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hw
  linarith

/-- **Separation of conditional freeness from Voiculescu freeness.** There exist normalized linear
functionals `φ, ψ` on `Matrix (Fin 4) (Fin 4) ℚ` and a pair of matrices `a : Fin 2 → _ ` that are
conditionally freely independent with respect to `(φ, ψ)` (hence freely independent with respect to
`ψ`), yet **not** freely independent with respect to `φ`. -/
theorem exists_isConditionallyFreeElements_and_not_isFreelyIndependentElements :
    ∃ (φ ψ : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ) (a : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧
        IsConditionallyFreeElements φ ψ a ∧ ¬ IsFreelyIndependentElements φ a :=
  ⟨cfreePhi4, cfreePsi4, ![cfreeSwap 1, cfreeSwap 2], rfl, rfl,
    cfreeMatrixPair_isConditionallyFree, cfreeMatrixPair_not_isFreelyIndependentElements⟩

/-- **Non-tautology witness for conditional free independence.** There exist normalized linear
functionals `φ, ψ` on `Matrix (Fin 4) (Fin 4) ℚ` and a pair of matrices `a : Fin 2 → _` that are
not conditionally freely independent with respect to `(φ, ψ)`. -/
theorem exists_not_isConditionallyFreeElements :
    ∃ (φ ψ : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ) (a : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ¬ IsConditionallyFreeElements φ ψ a := by
  refine ⟨cfreePhi4, cfreePsi4, ![cfreeSwap 1, cfreeSwap 1], rfl, rfl, fun h ↦ ?_⟩
  have hmul := h.apply_mul_of_ne (i := 0) (j := 1) rfl rfl (by decide)
  have hu2 : cfreeSwap 1 * cfreeSwap 1 = Matrix.single 0 0 1 + Matrix.single 1 1 1 :=
    cfreeSwap_mul_self (by decide)
  have h1 : cfreePhi4 (cfreeSwap 1 * cfreeSwap 1) = 1 := by simp [hu2]
  have h0 : cfreePhi4 (cfreeSwap 1) = 0 := by simp [cfreeSwap]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmul
  rw [h1, h0] at hmul
  norm_num at hmul

/-- **Direct subalgebra non-vacuity, separation, and non-tautology witness.** There exist
normalized linear functionals `φ, ψ` on `Matrix (Fin 4) (Fin 4) ℚ` and two families `B₁, B₂` of
nontrivial unital subalgebras such that `B₁` is conditionally freely independent with respect to
`(φ, ψ)` yet not freely independent with respect to `φ`, while `B₂` is not conditionally freely
independent with respect to `(φ, ψ)`. -/
theorem exists_isConditionallyFree_and_not :
    ∃ (φ ψ : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ)
      (B₁ B₂ : Fin 2 → Subalgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ)),
      φ 1 = 1 ∧ ψ 1 = 1 ∧ (∀ i, B₁ i ≠ ⊥) ∧
        IsConditionallyFree φ ψ B₁ ∧ ¬ IsFreelyIndependent φ B₁ ∧
        ¬ IsConditionallyFree φ ψ B₂ := by
  refine ⟨cfreePhi4, cfreePsi4,
    fun i ↦ Algebra.adjoin ℚ {![cfreeSwap 1, cfreeSwap 2] i},
    fun i ↦ Algebra.adjoin ℚ {![cfreeSwap 1, cfreeSwap 1] i},
    rfl, rfl, ?_,
    isConditionallyFreeElements_iff.mp cfreeMatrixPair_isConditionallyFree,
    fun hfree ↦ cfreeMatrixPair_not_isFreelyIndependentElements
      (isFreelyIndependentElements_iff.mpr hfree),
    ?_⟩
  · intro i hbot
    have hmem : ![cfreeSwap 1, cfreeSwap 2] i ∈ (⊥ : Subalgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ)) :=
      hbot ▸ Algebra.self_mem_adjoin_singleton ℚ (![cfreeSwap 1, cfreeSwap 2] i)
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    fin_cases i
    · have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 1) hr
      simp [cfreeSwap, Algebra.algebraMap_eq_smul_one] at h01
    · have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 2) hr
      simp [cfreeSwap, Algebra.algebraMap_eq_smul_one] at h02
  · intro h
    have hmul := h.apply_mul_of_ne (i := 0) (j := 1) rfl rfl (by decide)
      (Algebra.self_mem_adjoin_singleton ℚ (cfreeSwap 1))
      (Algebra.self_mem_adjoin_singleton ℚ (cfreeSwap 1))
    have hu2 : cfreeSwap 1 * cfreeSwap 1 = Matrix.single 0 0 1 + Matrix.single 1 1 1 :=
      cfreeSwap_mul_self (by decide)
    have h1 : cfreePhi4 (cfreeSwap 1 * cfreeSwap 1) = 1 := by simp [hu2]
    have h0 : cfreePhi4 (cfreeSwap 1) = 0 := by simp [cfreeSwap]
    rw [h1, h0] at hmul
    norm_num at hmul

end MatrixWitness

end ProbabilityTheory

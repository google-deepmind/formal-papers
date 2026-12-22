module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.FreeProbability.Variables

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis

/-!
# Boolean Independence of Non-Unital Subalgebras and Elements

This module defines Boolean independence for families of non-unital subalgebras and elements with
respect to a linear functional over a commutative semiring, establishes its functoriality and
low-order mixed-moment factorizations, and constructs $3 \times 3$ rational matrix witnesses showing
non-vacuity, non-tautology, and strict separation from Voiculescu free independence.

## Main declarations

- `ProbabilityTheory.IsBooleanIndependent`: Boolean independence of non-unital subalgebras
  `I : ι → NonUnitalSubalgebra R A` with respect to `φ : A →ₗ[R] R`.
- `ProbabilityTheory.IsBooleanIndependentElements`: Boolean independence of elements `a : ι → A`
  via their generated non-unital subalgebras `NonUnitalAlgebra.adjoin R {a i}`.
- `ProbabilityTheory.IsBooleanIndependent.mono`, `ProbabilityTheory.IsBooleanIndependent.comp`,
  `ProbabilityTheory.IsBooleanIndependent.map`, `ProbabilityTheory.IsBooleanIndependent.comap`:
  functorial stability of Boolean independence under subalgebra shrinking, injective reindexing,
  and non-unital algebra homomorphisms.
- `ProbabilityTheory.IsBooleanIndependent.apply_mul_of_ne` and
  `ProbabilityTheory.IsBooleanIndependent.apply_mul_mul_of_ne`: order-two and alternating
  order-three mixed-moment factorizations.
- `ProbabilityTheory.exists_isBooleanIndependent_and_not`,
  `ProbabilityTheory.exists_isBooleanIndependentElements_and_not_isFreelyIndependentElements`, and
  `ProbabilityTheory.exists_not_isBooleanIndependentElements`: $3 \times 3$ rational matrix
  witnesses for non-vacuity, separation from free independence, and non-tautology.

## References

* Lahcen Oussi, Janusz Wysoczański, *Analogues of Poisson type limit theorems in discrete
  bm-Fock spaces*, arXiv:2210.12559 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Function TauCeti

section Semiring

variable {R A A' ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring A'] [Algebra R A']

/-- A family of non-unital subalgebras `I : ι → NonUnitalSubalgebra R A` is *Boolean independent*
with respect to a linear functional `φ : A →ₗ[R] R` if for every nonempty alternating word
`w : List (ι × A)` with `x.2 ∈ I x.1`, the expectation factorizes as
`φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod`. -/
def IsBooleanIndependent (φ : A →ₗ[R] R) (I : ι → NonUnitalSubalgebra R A) : Prop :=
  ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
    (∀ x ∈ w, x.2 ∈ I x.1) → φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod

/-- Definitional unfolding of `ProbabilityTheory.IsBooleanIndependent`. -/
theorem isBooleanIndependent_def (φ : A →ₗ[R] R) (I : ι → NonUnitalSubalgebra R A) :
    IsBooleanIndependent φ I =
      (∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
        (∀ x ∈ w, x.2 ∈ I x.1) → φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod) := by
  rw [IsBooleanIndependent]

/-- Characterization of `ProbabilityTheory.IsBooleanIndependent` via factorization of `φ` on
nonempty alternating words. -/
@[simp, grind =]
theorem isBooleanIndependent_iff {φ : A →ₗ[R] R} {I : ι → NonUnitalSubalgebra R A} :
    IsBooleanIndependent φ I ↔
      ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
        (∀ x ∈ w, x.2 ∈ I x.1) → φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod :=
  Iff.rfl

/-- Any family of non-unital subalgebras indexed by a subsingleton type is Boolean independent. -/
theorem isBooleanIndependent_of_subsingleton [Subsingleton ι] (φ : A →ₗ[R] R)
    (I : ι → NonUnitalSubalgebra R A) : IsBooleanIndependent φ I := by
  rintro (_ | ⟨x, _ | ⟨y, w⟩⟩) hne halt _
  · exact (hne rfl).elim
  · simp
  · simp only [List.map_cons, List.isChain_cons_cons] at halt
    exact (halt.1 (Subsingleton.elim _ _)).elim

namespace IsBooleanIndependent

variable {φ : A →ₗ[R] R} {I J : ι → NonUnitalSubalgebra R A}

/-- Boolean independence passes to smaller non-unital subalgebras. -/
theorem mono (h : IsBooleanIndependent φ I) (hJI : ∀ i, J i ≤ I i) :
    IsBooleanIndependent φ J :=
  fun w hne halt hw ↦ h w hne halt fun x hx ↦ hJI x.1 (hw x hx)

/-- Boolean independence passes to subfamilies along an injective reindexing. -/
theorem comp (h : IsBooleanIndependent φ I) {e : κ → ι} (he : Injective e) :
    IsBooleanIndependent φ (I ∘ e) := by
  intro w hne halt hw
  have hz := h (w.map (Prod.map e id)) (by simpa using hne)
    (by simpa [List.map_map, List.isChain_map, he.ne_iff] using halt)
    (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hw y hy)
  simpa [List.map_map, Function.comp_def] using hz

private lemma map_list_prod_nonempty (f : A →ₙₐ[R] A') :
    ∀ {l : List A}, l ≠ [] → f l.prod = (l.map f).prod
  | [], h => (h rfl).elim
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    rw [List.prod_cons, map_mul, map_list_prod_nonempty f (List.cons_ne_nil y xs)]
    simp only [List.map_cons, List.prod_cons]

/-- Boolean independence is transported along a non-unital algebra homomorphism intertwining
the functionals. -/
theorem map (h : IsBooleanIndependent φ I) (f : A →ₙₐ[R] A') {φ' : A' →ₗ[R] R}
    (hf : φ'.comp (LinearMap.ofClass f) = φ) :
    IsBooleanIndependent φ' fun i ↦ (I i).map f := by
  intro w hne halt hw
  choose g hgI hgf using fun x (hx : x ∈ w) ↦ NonUnitalSubalgebra.mem_map.1 (hw x hx)
  have hφ (a : A) : φ' (f a) = φ a := by simpa using LinearMap.congr_fun hf a
  let w' : List (ι × A) := w.pmap (fun x hx ↦ (x.1, g x hx)) fun _ hx ↦ hx
  have hsnd : (w'.map Prod.snd).map f = w.map Prod.snd := by simp [w', List.map_pmap, hgf]
  have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w', List.map_pmap]
  have hw'ne : w'.map Prod.snd ≠ [] := by simpa [w'] using hne
  rw [← hsnd, ← map_list_prod_nonempty f hw'ne, hφ]
  rw [h w' (by simpa [w'] using hne) (hfst ▸ halt) fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
    exact hgI x hx]
  have hmap : w'.map (fun x ↦ φ x.2) = w.map (fun x ↦ φ' x.2) :=
    List.ext_getElem (by simp [w']) fun k hk1 hk2 ↦ by
      simp [w', ← hφ, hgf]
  rw [hmap]

/-- Pulling back a Boolean independent family and its functional along a non-unital algebra
homomorphism preserves Boolean independence. -/
theorem comap {φ' : A' →ₗ[R] R} {I' : ι → NonUnitalSubalgebra R A'}
    (h : IsBooleanIndependent φ' I') (f : A →ₙₐ[R] A') :
    IsBooleanIndependent (φ'.comp (LinearMap.ofClass f)) fun i ↦ (I' i).comap f := by
  intro w hne halt hw
  have hwne : w.map Prod.snd ≠ [] := by simpa using hne
  have hz := h (w.map (Prod.map id f)) (by simpa using hne)
    (by simpa [List.map_map, Function.comp_def] using halt)
    (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hw x hx)
  simpa [List.map_map, Function.comp_def, map_list_prod_nonempty f hwne] using hz

/-- First mixed moment factorization for Boolean independent non-unital subalgebras: for `i ≠ j`,
`a ∈ I i`, and `b ∈ I j`, `φ (a * b) = φ a * φ b`. -/
theorem apply_mul_of_ne (h : IsBooleanIndependent φ I) {i j : ι} (hij : i ≠ j)
    {a b : A} (ha : a ∈ I i) (hb : b ∈ I j) : φ (a * b) = φ a * φ b := by
  simpa using h [(i, a), (j, b)] (by simp) (by simpa using hij) (by simp [ha, hb])

/-- Alternating order-three moment factorization for Boolean independent non-unital subalgebras:
for `i ≠ j` and `j ≠ k`, `φ (a * b * c) = φ a * φ b * φ c`. -/
theorem apply_mul_mul_of_ne (h : IsBooleanIndependent φ I) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) {a b c : A} (ha : a ∈ I i) (hb : b ∈ I j) (hc : c ∈ I k) :
    φ (a * b * c) = φ a * φ b * φ c := by
  have hz := h [(i, a), (j, b), (k, c)] (by simp) (by simp [hij, hjk]) (by simp [ha, hb, hc])
  simpa [mul_assoc] using hz

end IsBooleanIndependent

/-- Elements `a : ι → A` are *Boolean independent* with respect to `φ : A →ₗ[R] R` if the
non-unital subalgebras `NonUnitalAlgebra.adjoin R {a i}` they generate are Boolean independent. -/
def IsBooleanIndependentElements (φ : A →ₗ[R] R) (a : ι → A) : Prop :=
  IsBooleanIndependent φ fun i ↦ NonUnitalAlgebra.adjoin R {a i}

/-- Definitional unfolding of `ProbabilityTheory.IsBooleanIndependentElements`. -/
theorem isBooleanIndependentElements_def (φ : A →ₗ[R] R) (a : ι → A) :
    IsBooleanIndependentElements φ a =
      IsBooleanIndependent φ fun i ↦ NonUnitalAlgebra.adjoin R {a i} := by
  rw [IsBooleanIndependentElements]

/-- Characterization of `ProbabilityTheory.IsBooleanIndependentElements` via the generated
single-element non-unital subalgebras. -/
@[simp, grind =]
theorem isBooleanIndependentElements_iff {φ : A →ₗ[R] R} {a : ι → A} :
    IsBooleanIndependentElements φ a ↔
      IsBooleanIndependent φ fun i ↦ NonUnitalAlgebra.adjoin R {a i} :=
  Iff.rfl

/-- Any family of elements indexed by a subsingleton type is Boolean independent. -/
theorem isBooleanIndependentElements_of_subsingleton [Subsingleton ι] (φ : A →ₗ[R] R)
    (a : ι → A) : IsBooleanIndependentElements φ a :=
  isBooleanIndependent_of_subsingleton φ _

namespace IsBooleanIndependentElements

variable {φ : A →ₗ[R] R} {a : ι → A}

/-- Boolean independence of elements passes to subfamilies along an injective reindexing. -/
theorem comp (h : IsBooleanIndependentElements φ a) {e : κ → ι} (he : Injective e) :
    IsBooleanIndependentElements φ (a ∘ e) :=
  IsBooleanIndependent.comp h he

/-- A non-unital algebra homomorphism intertwining the functionals sends Boolean independent
elements to Boolean independent elements. -/
theorem map (h : IsBooleanIndependentElements φ a) (f : A →ₙₐ[R] A') {φ' : A' →ₗ[R] R}
    (hf : φ'.comp (LinearMap.ofClass f) = φ) :
    IsBooleanIndependentElements φ' (f ∘ a) := by
  simpa only [isBooleanIndependentElements_iff, Function.comp_apply,
    NonUnitalAlgHom.map_adjoin_singleton] using IsBooleanIndependent.map h f hf

/-- Two distinct Boolean independent elements satisfy `φ (a i * a j) = φ (a i) * φ (a j)`. -/
theorem apply_mul_of_ne (h : IsBooleanIndependentElements φ a) {i j : ι} (hij : i ≠ j) :
    φ (a i * a j) = φ (a i) * φ (a j) :=
  IsBooleanIndependent.apply_mul_of_ne h hij (NonUnitalAlgebra.self_mem_adjoin_singleton R _)
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)

/-- Three alternating Boolean independent elements satisfy
`φ (a i * a j * a k) = φ (a i) * φ (a j) * φ (a k)`. -/
theorem apply_mul_mul_of_ne (h : IsBooleanIndependentElements φ a) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) :
    φ (a i * a j * a k) = φ (a i) * φ (a j) * φ (a k) :=
  IsBooleanIndependent.apply_mul_mul_of_ne h hij hjk
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)

end IsBooleanIndependentElements

end Semiring

section Witnesses

private abbrev Mat3Q := Matrix (Fin 3) (Fin 3) ℚ

private def stateZeroZero : Mat3Q →ₗ[ℚ] ℚ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma stateZeroZero_apply (M : Mat3Q) : stateZeroZero M = M 0 0 := rfl

private def matU : Mat3Q := Matrix.single 0 1 1 + Matrix.single 1 0 1

private def matV : Mat3Q := Matrix.single 0 2 1 + Matrix.single 2 0 1

private def proj01 : Mat3Q := Matrix.single 0 0 1 + Matrix.single 1 1 1

private def proj02 : Mat3Q := Matrix.single 0 0 1 + Matrix.single 2 2 1

private lemma matU_sq : matU * matU = proj01 := by simp [matU, proj01, add_mul, mul_add, add_comm]

private lemma matV_sq : matV * matV = proj02 := by simp [matV, proj02, add_mul, mul_add, add_comm]

private lemma span_pair_closed {g p : Mat3Q} (hg2 : g * g = p) (hgp : g * p = g)
    (hpg : p * g = g) (hp2 : p * p = p) {x y : Mat3Q}
    (hx : x ∈ Submodule.span ℚ ({g, p} : Set Mat3Q))
    (hy : y ∈ Submodule.span ℚ ({g, p} : Set Mat3Q)) :
    x * y ∈ Submodule.span ℚ ({g, p} : Set Mat3Q) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
  intro a ha
  refine Submodule.span_induction ?_ (by simp)
    (fun c d _ _ hc hd ↦ by rw [mul_add]; exact add_mem hc hd)
    (fun r c _ hc ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc) hy
  intro b hb
  rcases Set.mem_insert_iff.1 ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.1 hb with rfl | hb'
  · rw [hg2]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 hb', hgp]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 ha', hpg]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 ha', Set.mem_singleton_iff.1 hb', hp2]
    exact Submodule.subset_span (by simp)

private lemma exists_linear_comb_of_mem_adjoin {g p : Mat3Q} (hg2 : g * g = p)
    (hgp : g * p = g) (hpg : p * g = g) (hp2 : p * p = p) {x : Mat3Q}
    (hx : x ∈ NonUnitalAlgebra.adjoin ℚ ({g} : Set Mat3Q)) :
    ∃ α β : ℚ, x = α • g + β • p := by
  have hle : NonUnitalAlgebra.adjoin ℚ ({g} : Set Mat3Q) ≤
      (Submodule.span ℚ ({g, p} : Set Mat3Q)).toNonUnitalSubalgebra
        (fun _ _ ↦ span_pair_closed hg2 hgp hpg hp2) :=
    NonUnitalAlgebra.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (Submodule.subset_span (by simp)))
  obtain ⟨α, β, heq⟩ := Submodule.mem_span_pair.1 (hle hx)
  exact ⟨α, β, heq.symm⟩

private lemma exists_linear_comb_uv {i : Fin 2} {x : Mat3Q}
    (hx : x ∈ NonUnitalAlgebra.adjoin ℚ ({![matU, matV] i} : Set Mat3Q)) :
    (i = 0 → ∃ α β : ℚ, x = α • matU + β • proj01) ∧
    (i = 1 → ∃ α β : ℚ, x = α • matV + β • proj02) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun _ ↦ exists_linear_comb_of_mem_adjoin matU_sq
      (by simp [matU, proj01, add_mul, mul_add, add_comm])
      (by simp [matU, proj01, add_mul, mul_add, add_comm])
      (by simp [proj01, add_mul, mul_add, add_comm]) (by simpa using hx), fun h ↦ by simp at h⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    refine ⟨fun h ↦ by simp at h, fun _ ↦ exists_linear_comb_of_mem_adjoin matV_sq
      (by simp [matV, proj02, add_mul, mul_add, add_comm])
      (by simp [matV, proj02, add_mul, mul_add, add_comm])
      (by simp [proj02, add_mul, mul_add, add_comm]) (by simpa using hx)⟩

private lemma mul_zero_zero_of_alternating :
    ∀ {w : List (Fin 2 × Mat3Q)} (hne : w ≠ []),
      (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ p ∈ w, p.2 ∈ NonUnitalAlgebra.adjoin ℚ ({![matU, matV] p.1} : Set Mat3Q)) →
      ((w.map Prod.snd).prod 0 0 = (w.map fun p ↦ p.2 0 0).prod) ∧
      ((w.head hne).1 = 0 → (w.map Prod.snd).prod 2 0 = 0) ∧
      ((w.head hne).1 = 1 → (w.map Prod.snd).prod 1 0 = 0)
  | [], hne, _, _ => (hne rfl).elim
  | [(i, x)], _, _, hw => by
    obtain ⟨h0, h1⟩ := exists_linear_comb_uv (hw (i, x) (by simp))
    refine ⟨by simp, fun hi ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨α, β, rfl⟩ := h0 hi; simp [matU, proj01]
    · obtain ⟨α, β, rfl⟩ := h1 hi; simp [matV, proj02]
  | (i, x) :: (j, y) :: rest, _, halt, hw => by
    simp only [List.map_cons, List.isChain_cons_cons] at halt
    obtain ⟨ih_diag, ih_20, ih_10⟩ :=
      mul_zero_zero_of_alternating (List.cons_ne_nil (j, y) rest) halt.2
        fun p hp ↦ hw p (List.mem_cons_of_mem (i, x) hp)
    set P : Mat3Q := (((j, y) :: rest).map Prod.snd).prod
    obtain ⟨hx0, hx1⟩ := exists_linear_comb_uv (hw (i, x) (by simp))
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact (halt.1 rfl).elim
    · obtain rfl : j' = 0 := Subsingleton.elim j' 0
      obtain ⟨α, β, rfl⟩ := hx0 rfl
      let X : Mat3Q := α • matU + β • proj01
      refine ⟨?_, fun _ ↦ ?_, fun h ↦ by simp at h⟩
      · change (X * P) 0 0 = X 0 0 * (((Fin.succ 0, y) :: rest).map fun p ↦ p.2 0 0).prod
        rw [Matrix.mul_apply, Fin.sum_univ_three, ← ih_diag, ih_10 rfl]
        have hx02 : X 0 2 = 0 := by simp [X, matU, proj01]
        rw [hx02, mul_zero, zero_mul, add_zero, add_zero]
      · change (X * P) 2 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h2 : X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 2 2 = 0 := by simp [X, matU, proj01]
        rw [h2.1, h2.2.1, h2.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain ⟨α, β, rfl⟩ := hx1 rfl
      let X : Mat3Q := α • matV + β • proj02
      refine ⟨?_, fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · change (X * P) 0 0 = X 0 0 * ((((0 : Fin 2), y) :: rest).map fun p ↦ p.2 0 0).prod
        rw [Matrix.mul_apply, Fin.sum_univ_three, ← ih_diag, ih_20 rfl]
        have hx01 : X 0 1 = 0 := by simp [X, matV, proj02]
        rw [hx01, zero_mul, mul_zero, add_zero, add_zero]
      · change (X * P) 1 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h1 : X 1 0 = 0 ∧ X 1 1 = 0 ∧ X 1 2 = 0 := by simp [X, matV, proj02]
        rw [h1.1, h1.2.1, h1.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain rfl : j' = 0 := Subsingleton.elim j' 0
      exact (halt.1 rfl).elim

/-- Domain-authentic non-vacuity and strict separation witness on `Matrix (Fin 3) (Fin 3) ℚ`:
there exist a normalized linear functional `φ` and a pair of elements
`a : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ` that are Boolean independent under `φ`
(`IsBooleanIndependentElements φ a`) yet not freely independent under `φ`
(`¬ TauCeti.IsFreelyIndependentElements φ a`). -/
theorem exists_isBooleanIndependentElements_and_not_isFreelyIndependentElements :
    ∃ (φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ) (a : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ),
      φ 1 = 1 ∧ IsBooleanIndependentElements φ a ∧ ¬ IsFreelyIndependentElements φ a := by
  refine ⟨stateZeroZero, ![matU, matV], by simp [stateZeroZero_apply], ?_, ?_⟩
  · rw [isBooleanIndependentElements_iff, isBooleanIndependent_iff]
    exact fun w hne halt hw ↦ (mul_zero_zero_of_alternating hne halt hw).1
  · intro hfree
    let b1 : Mat3Q := matV * matV - 1
    have hb1_mem : b1 ∈ Algebra.adjoin ℚ ({matV} : Set Mat3Q) :=
      sub_mem (mul_mem (Algebra.self_mem_adjoin_singleton ℚ _)
        (Algebra.self_mem_adjoin_singleton ℚ _)) (Subalgebra.one_mem _)
    have hu_mem : matU ∈ Algebra.adjoin ℚ ({matU} : Set Mat3Q) :=
      Algebra.self_mem_adjoin_singleton ℚ _
    let w : List (Fin 2 × Mat3Q) := [(0, matU), (1, b1), (0, matU)]
    have hzero := isFreelyIndependent_iff.1 (isFreelyIndependentElements_iff.1 hfree)
      w (by simp [w]) (by decide)
      (by
        simp only [w, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl)
        exacts [hu_mem, hb1_mem, hu_mem])
      (by
        simp only [w, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;>
          simp [stateZeroZero_apply, matU, b1, matV_sq, proj02])
    have heval : stateZeroZero (w.map Prod.snd).prod = -1 := by
      rw [stateZeroZero_apply]
      simp [w, b1, matV_sq, matU, proj02, sub_mul, add_mul, mul_add]
    rw [heval] at hzero
    norm_num at hzero

/-- Non-tautology witness on `Matrix (Fin 3) (Fin 3) ℚ`: there exist a normalized linear
functional `φ` and `a : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ` that are not Boolean independent. -/
theorem exists_not_isBooleanIndependentElements :
    ∃ (φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ) (a : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ),
      φ 1 = 1 ∧ ¬ IsBooleanIndependentElements φ a := by
  refine ⟨stateZeroZero, ![matU, matU], by simp [stateZeroZero_apply], fun hbool ↦ ?_⟩
  have hmul := hbool.apply_mul_of_ne (i := 0) (j := 1) (by decide)
  have hlhs : stateZeroZero (![matU, matU] 0 * ![matU, matU] 1) = 1 := by
    simp [stateZeroZero_apply, matU_sq, proj01]
  have hrhs : stateZeroZero (![matU, matU] 0) * stateZeroZero (![matU, matU] 1) = 0 := by
    simp [stateZeroZero_apply, matU]
  rw [hlhs, hrhs] at hmul
  norm_num at hmul

/-- Direct non-vacuity and non-tautology witness for `IsBooleanIndependent` on
`Matrix (Fin 3) (Fin 3) ℚ`: there exist a normalized linear functional `φ` and two families
`I₁, I₂` of nontrivial non-unital subalgebras such that `IsBooleanIndependent φ I₁` holds while
`¬ IsBooleanIndependent φ I₂`. -/
theorem exists_isBooleanIndependent_and_not :
    ∃ (φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ)
      (I₁ I₂ : Fin 2 → NonUnitalSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ)),
      φ 1 = 1 ∧ (∀ i, I₁ i ≠ ⊥) ∧ IsBooleanIndependent φ I₁ ∧ ¬ IsBooleanIndependent φ I₂ := by
  refine ⟨stateZeroZero,
    fun i ↦ NonUnitalAlgebra.adjoin ℚ {![matU, matV] i},
    fun i ↦ NonUnitalAlgebra.adjoin ℚ {![matU, matU] i},
    by simp [stateZeroZero_apply], ?_, ?_, ?_⟩
  · intro i hbot
    have hmem : ![matU, matV] i ∈ (⊥ : NonUnitalSubalgebra ℚ Mat3Q) :=
      hbot ▸ NonUnitalAlgebra.self_mem_adjoin_singleton ℚ (![matU, matV] i)
    have hzero : ![matU, matV] i = 0 := NonUnitalAlgebra.mem_bot.mp hmem
    fin_cases i
    · have h01 := congrArg (fun M : Mat3Q ↦ M 0 1) hzero
      simp [matU] at h01
    · have h02 := congrArg (fun M : Mat3Q ↦ M 0 2) hzero
      simp [matV] at h02
  · rw [isBooleanIndependent_iff]
    exact fun w hne halt hw ↦ (mul_zero_zero_of_alternating hne halt hw).1
  · intro hbool
    have hmul := hbool.apply_mul_of_ne (i := 0) (j := 1) (by decide)
      (NonUnitalAlgebra.self_mem_adjoin_singleton ℚ matU)
      (NonUnitalAlgebra.self_mem_adjoin_singleton ℚ matU)
    have hlhs : stateZeroZero (matU * matU) = 1 := by simp [stateZeroZero_apply, matU_sq, proj01]
    have hrhs : stateZeroZero matU * stateZeroZero matU = 0 := by simp [stateZeroZero_apply, matU]
    rw [hlhs, hrhs] at hmul
    norm_num at hmul

end Witnesses

end ProbabilityTheory

module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet

import Mathlib.Data.Set.Finite.Basic

/-!
# Endomorphism Word Semigroups and Semigroup Preperiodicity

This module formalizes composite word evaluation (`Dynamics.evalWord`) for families of self-maps
$\phi: \alpha \to (V \to V)$, the generated endomorphism semigroup (`Dynamics.generatedSemigroup`)
and its word-length filtrations (`Dynamics.mapsOfLength`, `Dynamics.mapsOfLengthLe`), total
semigroup orbits (`Dynamics.semigroupOrbit`), free endomorphism semigroups
(`Dynamics.IsFreeSemigroup`), and semigroup preperiodic and map-preperiodic points
(`Dynamics.IsPreperiodic`, `Dynamics.IsPreperiodicMap`), including their orbit-and-stratum
characterizations, equivalence under freeness, bridge from single-generator preperiodicity
(`Dynamics.singlePreperiodicSet`), and concrete non-vacuity and separation witnesses on
$\mathbb{N}$ and $\mathbb{Z}$.

## Main declarations
- `Dynamics.evalWord`, `Dynamics.generatedSemigroup`, `Dynamics.mapsOfLength`,
  `Dynamics.mapsOfLengthLe`, `Dynamics.semigroupOrbit`: composite word evaluation, generated
  endomorphism monoid, word-length filtrations, and total semigroup orbits.
- `Dynamics.IsFreeSemigroup`, `Dynamics.IsFreeSemigroup.disjoint_mapsOfLength`,
  `Dynamics.IsFreeSemigroup.infinite_generatedSemigroup`: free endomorphism semigroups, disjoint
  homogeneous length strata, and infinitude over nonempty alphabets.
- `Dynamics.IsPreperiodic`, `Dynamics.IsPreperiodicMap`,
  `Dynamics.IsFreeSemigroup.isPreperiodicMap_iff_isPreperiodic`,
  `Dynamics.isPreperiodic_of_mem_singlePreperiodicSet`: semigroup preperiodicity,
  map-preperiodicity, equivalence under freeness, and single-map preperiodic inclusion.

## Source correspondence
- Section: `Dynamics.evalWord`,
  `Dynamics.generatedSemigroup`, `Dynamics.semigroupOrbit`, `Dynamics.IsFreeSemigroup`,
  `Dynamics.IsPreperiodic`, `Dynamics.IsPreperiodicMap`
- Definition: `Dynamics.evalWord`,
  `Dynamics.evalWord_def`, `Dynamics.evalWord_nil`, `Dynamics.evalWord_nil_apply`,
  `Dynamics.evalWord_cons`, `Dynamics.evalWord_cons_apply`, `Dynamics.evalWord_singleton`,
  `Dynamics.evalWord_singleton_apply`, `Dynamics.generatedSemigroup`,
  `Dynamics.generatedSemigroup_def`, `Dynamics.mem_generatedSemigroup_iff`,
  `Dynamics.mapsOfLength`, `Dynamics.mapsOfLength_def`, `Dynamics.mem_mapsOfLength_iff`,
  `Dynamics.mapsOfLengthLe`, `Dynamics.mapsOfLengthLe_def`, `Dynamics.mem_mapsOfLengthLe_iff`,
  `Dynamics.semigroupOrbit`, `Dynamics.semigroupOrbit_def`, `Dynamics.mem_semigroupOrbit_iff`,
  `Dynamics.IsFreeSemigroup`, `Dynamics.isFreeSemigroup_def`, `Dynamics.isFreeSemigroup_iff`,
  `Dynamics.IsPreperiodic`, `Dynamics.isPreperiodic_def`, `Dynamics.isPreperiodic_iff`,
  `Dynamics.IsPreperiodicMap`, `Dynamics.isPreperiodicMap_def`, `Dynamics.isPreperiodicMap_iff`
- Theorem: `Dynamics.evalWord_append`,
  `Dynamics.evalWord_append_apply`, `Dynamics.evalWord_replicate`,
  `Dynamics.evalWord_replicate_apply`, `Dynamics.evalWord_mem_generatedSemigroup`,
  `Dynamics.id_mem_generatedSemigroup`, `Dynamics.apply_mem_generatedSemigroup`,
  `Dynamics.comp_mem_generatedSemigroup`, `Dynamics.mapsOfLength_zero`,
  `Dynamics.mapsOfLength_one`, `Dynamics.comp_mem_mapsOfLength`,
  `Dynamics.mapsOfLength_subset_mapsOfLengthLe`, `Dynamics.mapsOfLengthLe_mono`,
  `Dynamics.mapsOfLengthLe_zero`, `Dynamics.biUnion_mapsOfLength_eq_mapsOfLengthLe`,
  `Dynamics.mapsOfLength_subset_generatedSemigroup`,
  `Dynamics.mapsOfLengthLe_subset_generatedSemigroup`,
  `Dynamics.iUnion_mapsOfLength_eq_generatedSemigroup`,
  `Dynamics.iUnion_mapsOfLengthLe_eq_generatedSemigroup`,
  `Dynamics.evalWord_apply_mem_semigroupOrbit`,
  `Dynamics.semigroupOrbit_eq_image_generatedSemigroup`, `Dynamics.self_mem_semigroupOrbit`,
  `Dynamics.apply_mem_semigroupOrbit`, `Dynamics.mapsTo_semigroupOrbit`,
  `Dynamics.apply_mem_semigroupOrbit_of_mem_generatedSemigroup`,
  `Dynamics.IsFreeSemigroup.evalWord_ne_id_of_ne_nil`,
  `Dynamics.IsFreeSemigroup.disjoint_mapsOfLength`,
  `Dynamics.IsFreeSemigroup.infinite_generatedSemigroup`,
  `Dynamics.IsPreperiodic.of_isPreperiodicMap`,
  `Dynamics.IsFreeSemigroup.isPreperiodicMap_iff_isPreperiodic`,
  `Dynamics.isPreperiodic_iff_exists_mem_semigroupOrbit_and_mapsOfLength`,
  `Dynamics.isPreperiodicMap_iff_exists_mem_semigroupOrbit_and_generatedSemigroup`,
  `Dynamics.isPreperiodic_of_mem_singlePreperiodicSet`, `Dynamics.evalWord_const_succ_apply`,
  `Dynamics.not_isFreeSemigroup_const_succ`, `Dynamics.not_isPreperiodic_const_succ`,
  `Dynamics.not_isPreperiodicMap_const_succ`, `Dynamics.isPreperiodicMap_clamp_zero`,
  `Dynamics.isPreperiodic_clamp_zero`, `Dynamics.isPreperiodic_signed_shift_zero`,
  `Dynamics.not_isPreperiodicMap_signed_shift`
-/

@[expose] public section

section SemigroupPreperiodic

namespace Dynamics

open Function

variable {V α : Type*}

/-- Evaluating a word $w \in \mathrm{List}\,\alpha$ of generator indices with respect to
$\phi : \alpha \to V \to V$ produces the composite endomorphism
$\phi(i_1) \circ \cdots \circ \phi(i_k) : V \to V$, where the empty word acts as the identity
map. -/
def evalWord (φ : α → V → V) (w : List α) : V → V :=
  w.foldr (fun i f ↦ φ i ∘ f) id

/-- Definitional equality for `Dynamics.evalWord`. -/
lemma evalWord_def (φ : α → V → V) (w : List α) :
    evalWord φ w = w.foldr (fun i f ↦ φ i ∘ f) id :=
  rfl

/-- Evaluating the empty word under `Dynamics.evalWord` yields the identity map. -/
@[simp, grind =] lemma evalWord_nil (φ : α → V → V) : evalWord φ [] = id := rfl

/-- Pointwise evaluation of the empty word under `Dynamics.evalWord` acts as the identity. -/
@[grind =] lemma evalWord_nil_apply (φ : α → V → V) (x : V) : evalWord φ [] x = x := rfl

/-- Evaluating a cons word $i :: w$ under `Dynamics.evalWord` composes $\phi(i)$ on the left with
the evaluation of $w$. -/
@[simp, grind =] lemma evalWord_cons (φ : α → V → V) (i : α) (w : List α) :
    evalWord φ (i :: w) = φ i ∘ evalWord φ w := rfl

/-- Pointwise evaluation of a cons word $i :: w$ under `Dynamics.evalWord` applies $\phi(i)$ to the
evaluation of $w$ at $x$. -/
@[grind =] lemma evalWord_cons_apply (φ : α → V → V) (i : α) (w : List α) (x : V) :
    evalWord φ (i :: w) x = φ i (evalWord φ w x) := rfl

/-- Evaluating a single-letter word $[i]$ under `Dynamics.evalWord` recovers the generator
$\phi(i)$. -/
@[grind =] lemma evalWord_singleton (φ : α → V → V) (i : α) : evalWord φ [i] = φ i := rfl

/-- Pointwise evaluation of a single-letter word $[i]$ under `Dynamics.evalWord` applies
$\phi(i)$ to $x$. -/
@[grind =] lemma evalWord_singleton_apply (φ : α → V → V) (i : α) (x : V) :
    evalWord φ [i] x = φ i x := rfl

/-- Evaluating a concatenated word $w_1 \mathbin{+\!\!+} w_2$ under `Dynamics.evalWord` equals the
composition of the evaluations of $w_1$ and $w_2$. -/
@[simp, grind =] lemma evalWord_append (φ : α → V → V) (w₁ w₂ : List α) :
    evalWord φ (w₁ ++ w₂) = evalWord φ w₁ ∘ evalWord φ w₂ := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih =>
    rw [List.cons_append, evalWord_cons, ih]
    rfl

/-- Pointwise evaluation of a concatenated word $w_1 \mathbin{+\!\!+} w_2$ under
`Dynamics.evalWord` applies the evaluation of $w_1$ to that of $w_2$ at $x$. -/
@[grind =] lemma evalWord_append_apply (φ : α → V → V) (w₁ w₂ : List α) (x : V) :
    evalWord φ (w₁ ++ w₂) x = evalWord φ w₁ (evalWord φ w₂ x) := by
  rw [evalWord_append, Function.comp_apply]

/-- Evaluating `List.replicate` of length $n$ on letter $i$ yields the $n$-fold iterate
$(\phi(i))^{[n]}$. -/
@[simp, grind =] lemma evalWord_replicate (φ : α → V → V) (n : ℕ) (i : α) :
    evalWord φ (List.replicate n i) = (φ i)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, evalWord_cons, ih, Function.iterate_succ']

/-- Pointwise evaluation of `List.replicate` of length $n$ on letter $i$ applies the $n$-fold
iterate $(\phi(i))^{[n]}$ at $x$. -/
@[grind =] lemma evalWord_replicate_apply (φ : α → V → V) (n : ℕ) (i : α) (x : V) :
    evalWord φ (List.replicate n i) x = ((φ i)^[n]) x := by
  rw [evalWord_replicate]

/-- The semigroup (monoid) of endomorphisms of $V$ generated by $\phi : \alpha \to V \to V$ under
composition. -/
def generatedSemigroup (φ : α → V → V) : Set (V → V) :=
  Set.range (evalWord φ)

/-- Definitional equality for `Dynamics.generatedSemigroup`. -/
lemma generatedSemigroup_def (φ : α → V → V) :
    generatedSemigroup φ = Set.range (evalWord φ) :=
  rfl

/-- Simp characterization of membership in `Dynamics.generatedSemigroup`: $f \in \mathcal{M}_\phi$
if and only if $f = \Phi_\phi(w)$ for some word $w \in \mathrm{List}\,\alpha$. -/
@[simp, grind =] lemma mem_generatedSemigroup_iff {φ : α → V → V} {f : V → V} :
    f ∈ generatedSemigroup φ ↔ ∃ w : List α, evalWord φ w = f :=
  Iff.rfl

/-- Every word evaluation `Dynamics.evalWord` belongs to `Dynamics.generatedSemigroup`. -/
lemma evalWord_mem_generatedSemigroup (φ : α → V → V) (w : List α) :
    evalWord φ w ∈ generatedSemigroup φ :=
  ⟨w, rfl⟩

/-- The identity map belongs to `Dynamics.generatedSemigroup` as the evaluation of the empty
word. -/
theorem id_mem_generatedSemigroup (φ : α → V → V) : id ∈ generatedSemigroup φ :=
  ⟨[], rfl⟩

/-- Every generator $\phi(i)$ belongs to `Dynamics.generatedSemigroup`. -/
theorem apply_mem_generatedSemigroup (φ : α → V → V) (i : α) : φ i ∈ generatedSemigroup φ :=
  ⟨[i], rfl⟩

/-- `Dynamics.generatedSemigroup` is closed under function composition. -/
theorem comp_mem_generatedSemigroup {φ : α → V → V} {f g : V → V}
    (hf : f ∈ generatedSemigroup φ) (hg : g ∈ generatedSemigroup φ) :
    f ∘ g ∈ generatedSemigroup φ := by
  rcases hf with ⟨w₁, rfl⟩
  rcases hg with ⟨w₂, rfl⟩
  exact ⟨w₁ ++ w₂, evalWord_append φ w₁ w₂⟩

/-- The homogeneous stratum $\mathcal{S}_n(\phi)$ of $n$-fold compositions of generators in
$\phi$. -/
def mapsOfLength (φ : α → V → V) (n : ℕ) : Set (V → V) :=
  evalWord φ '' {w : List α | w.length = n}

/-- Definitional equality for `Dynamics.mapsOfLength`. -/
lemma mapsOfLength_def (φ : α → V → V) (n : ℕ) :
    mapsOfLength φ n = evalWord φ '' {w : List α | w.length = n} :=
  rfl

/-- Simp characterization of membership in `Dynamics.mapsOfLength`: $f \in \mathcal{S}_n(\phi)$ if
and only if $f = \Phi_\phi(w)$ for some word $w$ of length $n$. -/
@[simp, grind =] lemma mem_mapsOfLength_iff {φ : α → V → V} {n : ℕ} {f : V → V} :
    f ∈ mapsOfLength φ n ↔ ∃ w : List α, w.length = n ∧ evalWord φ w = f :=
  Iff.rfl

/-- At length $0$, `Dynamics.mapsOfLength` consists solely of the identity map. -/
theorem mapsOfLength_zero (φ : α → V → V) : mapsOfLength φ 0 = {id} := by
  ext f
  simp only [mem_mapsOfLength_iff, List.length_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, hf⟩ ↦ hf.symm, fun hf ↦ ⟨[], rfl, hf.symm⟩⟩

/-- At length $1$, `Dynamics.mapsOfLength` equals the range of the generator family $\phi$. -/
theorem mapsOfLength_one (φ : α → V → V) : mapsOfLength φ 1 = Set.range φ := by
  ext f
  simp only [mem_mapsOfLength_iff, List.length_eq_one_iff, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hf⟩ ↦ ⟨i, hf⟩, fun ⟨i, hf⟩ ↦ ⟨[i], ⟨i, rfl⟩, hf⟩⟩

/-- Composition of a map in `Dynamics.mapsOfLength` of length $m$ with a map of length $n$ lies in
`Dynamics.mapsOfLength` of length $m + n$. -/
theorem comp_mem_mapsOfLength {φ : α → V → V} {m n : ℕ} {f g : V → V}
    (hf : f ∈ mapsOfLength φ m) (hg : g ∈ mapsOfLength φ n) :
    f ∘ g ∈ mapsOfLength φ (m + n) := by
  rw [mem_mapsOfLength_iff] at hf hg ⊢
  rcases hf with ⟨w₁, hw₁, rfl⟩
  rcases hg with ⟨w₂, hw₂, rfl⟩
  exact ⟨w₁ ++ w₂, by rw [List.length_append, hw₁, hw₂], evalWord_append φ w₁ w₂⟩

/-- The bounded-length filtration $\mathcal{S}_{\le n}(\phi)$ of compositions of at most $n$
generators in $\phi$. -/
def mapsOfLengthLe (φ : α → V → V) (n : ℕ) : Set (V → V) :=
  evalWord φ '' {w : List α | w.length ≤ n}

/-- Definitional equality for `Dynamics.mapsOfLengthLe`. -/
lemma mapsOfLengthLe_def (φ : α → V → V) (n : ℕ) :
    mapsOfLengthLe φ n = evalWord φ '' {w : List α | w.length ≤ n} :=
  rfl

/-- Simp characterization of membership in `Dynamics.mapsOfLengthLe`:
$f \in \mathcal{S}_{\le n}(\phi)$ if and only if $f = \Phi_\phi(w)$ for some word $w$ of length at
most $n$. -/
@[simp, grind =] lemma mem_mapsOfLengthLe_iff {φ : α → V → V} {n : ℕ} {f : V → V} :
    f ∈ mapsOfLengthLe φ n ↔ ∃ w : List α, w.length ≤ n ∧ evalWord φ w = f :=
  Iff.rfl

/-- Every homogeneous stratum `Dynamics.mapsOfLength` of length $n$ is contained in
`Dynamics.mapsOfLengthLe` at bound $n$. -/
theorem mapsOfLength_subset_mapsOfLengthLe (φ : α → V → V) (n : ℕ) :
    mapsOfLength φ n ⊆ mapsOfLengthLe φ n :=
  fun _ ⟨w, hw, hf⟩ ↦ ⟨w, hw.le, hf⟩

/-- Monotonicity of `Dynamics.mapsOfLengthLe` in the word-length bound. -/
theorem mapsOfLengthLe_mono (φ : α → V → V) {m n : ℕ} (hmn : m ≤ n) :
    mapsOfLengthLe φ m ⊆ mapsOfLengthLe φ n :=
  fun _ ⟨w, hw, hf⟩ ↦ ⟨w, hw.trans hmn, hf⟩

/-- At bound $0$, `Dynamics.mapsOfLengthLe` consists solely of the identity map. -/
theorem mapsOfLengthLe_zero (φ : α → V → V) : mapsOfLengthLe φ 0 = {id} := by
  ext f
  simp only [mem_mapsOfLengthLe_iff, Nat.le_zero, List.length_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, hf⟩ ↦ hf.symm, fun hf ↦ ⟨[], rfl, hf.symm⟩⟩

/-- For every bound $n \in \mathbb{N}$, `Dynamics.mapsOfLengthLe` equals the union of
`Dynamics.mapsOfLength` over $k \in \{0, \dots, n\}$. -/
theorem biUnion_mapsOfLength_eq_mapsOfLengthLe (φ : α → V → V) (n : ℕ) :
    (⋃ k ∈ Set.Iic n, mapsOfLength φ k) = mapsOfLengthLe φ n := by
  ext f
  simp only [Set.mem_iUnion₂, Set.mem_Iic, mem_mapsOfLength_iff, mem_mapsOfLengthLe_iff]
  exact ⟨fun ⟨_, hk, w, hw, hf⟩ ↦ ⟨w, hw.le.trans hk, hf⟩,
    fun ⟨w, hw, hf⟩ ↦ ⟨w.length, hw, w, rfl, hf⟩⟩

/-- Every homogeneous stratum `Dynamics.mapsOfLength` is contained in
`Dynamics.generatedSemigroup`. -/
theorem mapsOfLength_subset_generatedSemigroup (φ : α → V → V) (n : ℕ) :
    mapsOfLength φ n ⊆ generatedSemigroup φ :=
  fun _ ⟨w, _, hf⟩ ↦ ⟨w, hf⟩

/-- Every bounded-length filtration `Dynamics.mapsOfLengthLe` is contained in
`Dynamics.generatedSemigroup`. -/
theorem mapsOfLengthLe_subset_generatedSemigroup (φ : α → V → V) (n : ℕ) :
    mapsOfLengthLe φ n ⊆ generatedSemigroup φ :=
  fun _ ⟨w, _, hf⟩ ↦ ⟨w, hf⟩

/-- The union of `Dynamics.mapsOfLength` over all $n \in \mathbb{N}$ equals
`Dynamics.generatedSemigroup`. -/
theorem iUnion_mapsOfLength_eq_generatedSemigroup (φ : α → V → V) :
    (⋃ n : ℕ, mapsOfLength φ n) = generatedSemigroup φ := by
  ext f
  simp only [Set.mem_iUnion, mem_mapsOfLength_iff, mem_generatedSemigroup_iff]
  exact ⟨fun ⟨_, w, _, hf⟩ ↦ ⟨w, hf⟩, fun ⟨w, hf⟩ ↦ ⟨w.length, w, rfl, hf⟩⟩

/-- The union of `Dynamics.mapsOfLengthLe` over all $n \in \mathbb{N}$ equals
`Dynamics.generatedSemigroup`. -/
theorem iUnion_mapsOfLengthLe_eq_generatedSemigroup (φ : α → V → V) :
    (⋃ n : ℕ, mapsOfLengthLe φ n) = generatedSemigroup φ := by
  ext f
  simp only [Set.mem_iUnion, mem_mapsOfLengthLe_iff, mem_generatedSemigroup_iff]
  exact ⟨fun ⟨_, w, _, hf⟩ ↦ ⟨w, hf⟩, fun ⟨w, hf⟩ ↦ ⟨w.length, w, le_rfl, hf⟩⟩

/-- The total semigroup orbit $\mathrm{Orb}_\phi(P) = \{\Phi_\phi(w)(P) \mid w \in
\mathrm{List}\,\alpha\}$ of a point $P \in V$ under the semigroup generated by
$\phi : \alpha \to V \to V$. -/
def semigroupOrbit (φ : α → V → V) (P : V) : Set V :=
  Set.range (fun w : List α ↦ evalWord φ w P)

/-- Definitional equality for `Dynamics.semigroupOrbit`. -/
lemma semigroupOrbit_def (φ : α → V → V) (P : V) :
    semigroupOrbit φ P = Set.range (fun w : List α ↦ evalWord φ w P) :=
  rfl

/-- Simp characterization of membership in `Dynamics.semigroupOrbit`: $Q \in \mathrm{Orb}_\phi(P)$
if and only if $Q = \Phi_\phi(w)(P)$ for some word $w \in \mathrm{List}\,\alpha$. -/
@[simp, grind =] lemma mem_semigroupOrbit_iff {φ : α → V → V} {P Q : V} :
    Q ∈ semigroupOrbit φ P ↔ ∃ w : List α, evalWord φ w P = Q :=
  Iff.rfl

/-- Every word evaluation at $P$ belongs to `Dynamics.semigroupOrbit` of $P$. -/
lemma evalWord_apply_mem_semigroupOrbit (φ : α → V → V) (w : List α) (P : V) :
    evalWord φ w P ∈ semigroupOrbit φ P :=
  ⟨w, rfl⟩

/-- The semigroup orbit $\mathrm{Orb}_\phi(P)$ coincides with the evaluation image
$\{f(P) \mid f \in \mathcal{M}_\phi\}$ of `Dynamics.generatedSemigroup` at $P$. -/
theorem semigroupOrbit_eq_image_generatedSemigroup (φ : α → V → V) (P : V) :
    semigroupOrbit φ P = (fun f : V → V ↦ f P) '' generatedSemigroup φ := by
  ext Q
  simp only [mem_semigroupOrbit_iff, Set.mem_image, mem_generatedSemigroup_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨evalWord φ w, ⟨w, rfl⟩, hw⟩, fun ⟨_, ⟨w, rfl⟩, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Every point $P \in V$ belongs to its own semigroup orbit `Dynamics.semigroupOrbit`. -/
theorem self_mem_semigroupOrbit (φ : α → V → V) (P : V) : P ∈ semigroupOrbit φ P :=
  ⟨[], rfl⟩

/-- Every semigroup orbit `Dynamics.semigroupOrbit` is closed under each generator $\phi(i)$. -/
theorem apply_mem_semigroupOrbit {φ : α → V → V} {P Q : V} (hQ : Q ∈ semigroupOrbit φ P) (i : α) :
    φ i Q ∈ semigroupOrbit φ P := by
  rcases hQ with ⟨w, rfl⟩
  exact ⟨i :: w, rfl⟩

/-- Each generator $\phi(i)$ maps `Dynamics.semigroupOrbit` of $P$ into itself. -/
theorem mapsTo_semigroupOrbit (φ : α → V → V) (P : V) (i : α) :
    Set.MapsTo (φ i) (semigroupOrbit φ P) (semigroupOrbit φ P) :=
  fun _ hQ ↦ apply_mem_semigroupOrbit hQ i

/-- Every semigroup orbit `Dynamics.semigroupOrbit` is closed under applying any map in
`Dynamics.generatedSemigroup`. -/
theorem apply_mem_semigroupOrbit_of_mem_generatedSemigroup {φ : α → V → V} {P Q : V} {f : V → V}
    (hf : f ∈ generatedSemigroup φ) (hQ : Q ∈ semigroupOrbit φ P) :
    f Q ∈ semigroupOrbit φ P := by
  rcases hf with ⟨w₁, rfl⟩
  rcases hQ with ⟨w₂, rfl⟩
  exact ⟨w₁ ++ w₂, evalWord_append_apply φ w₁ w₂ P⟩

/-- The semigroup generated by $\phi : \alpha \to V \to V$ is free on $\alpha$ if distinct words in
$\mathrm{List}\,\alpha$ induce distinct maps $V \to V$, i.e., `Dynamics.evalWord` is injective. -/
def IsFreeSemigroup (φ : α → V → V) : Prop :=
  Function.Injective (evalWord φ)

/-- Definitional equality for `Dynamics.IsFreeSemigroup`. -/
lemma isFreeSemigroup_def (φ : α → V → V) :
    IsFreeSemigroup φ = Function.Injective (evalWord φ) :=
  rfl

/-- Simp characterization of `Dynamics.IsFreeSemigroup` as injectivity of `Dynamics.evalWord`. -/
@[simp, grind =] lemma isFreeSemigroup_iff (φ : α → V → V) :
    IsFreeSemigroup φ ↔ Function.Injective (evalWord φ) :=
  Iff.rfl

/-- Under `Dynamics.IsFreeSemigroup`, any non-empty word $w \ne []$ evaluates to a map distinct
from the identity map. -/
lemma IsFreeSemigroup.evalWord_ne_id_of_ne_nil {φ : α → V → V} (hfree : IsFreeSemigroup φ)
    {w : List α} (hw : w ≠ []) : evalWord φ w ≠ id :=
  fun h ↦ hw (hfree (h.trans (evalWord_nil φ).symm))

/-- When `Dynamics.IsFreeSemigroup` holds for $\phi$, the homogeneous length strata
`Dynamics.mapsOfLength` are pairwise disjoint across distinct word lengths. -/
theorem IsFreeSemigroup.disjoint_mapsOfLength {φ : α → V → V} (hfree : IsFreeSemigroup φ) :
    Pairwise (Disjoint on mapsOfLength φ) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  exact hmn (hw₁.symm.trans ((congr_arg List.length (hfree heq.symm)).trans hw₂))

/-- When `Dynamics.IsFreeSemigroup` holds over a nonempty alphabet $\alpha$, the generated
semigroup `Dynamics.generatedSemigroup` is infinite. -/
theorem IsFreeSemigroup.infinite_generatedSemigroup [Nonempty α] {φ : α → V → V}
    (hfree : IsFreeSemigroup φ) : (generatedSemigroup φ).Infinite := by
  obtain ⟨i⟩ := ‹Nonempty α›
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ evalWord φ (List.replicate n i))
    (fun m n hmn ↦ ?_) (fun n ↦ ⟨List.replicate n i, rfl⟩)
  simpa only [List.length_replicate] using congr_arg List.length (hfree hmn)

/-- A point $P \in V$ is preperiodic for the semigroup action $\phi : \alpha \to V \to V$ if there
exist words $f, g \in \mathrm{List}\,\alpha$ with $g$ non-empty such that the evaluation of $g$
fixes the evaluation of $f$ at $P$. -/
def IsPreperiodic (φ : α → V → V) (P : V) : Prop :=
  ∃ f g : List α, g ≠ [] ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P

/-- Definitional equality for `Dynamics.IsPreperiodic`. -/
lemma isPreperiodic_def (φ : α → V → V) (P : V) :
    IsPreperiodic φ P =
      ∃ f g : List α, g ≠ [] ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P :=
  rfl

/-- Simp characterization of `Dynamics.IsPreperiodic`. -/
@[simp, grind =] lemma isPreperiodic_iff (φ : α → V → V) (P : V) :
    IsPreperiodic φ P ↔ ∃ f g : List α, g ≠ [] ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P :=
  Iff.rfl

/-- A point $P \in V$ is map-preperiodic for $\phi : \alpha \to V \to V$ if there exist words
$f, g \in \mathrm{List}\,\alpha$ such that the evaluation of $g$ is not the identity map and fixes
the evaluation of $f$ at $P$. -/
def IsPreperiodicMap (φ : α → V → V) (P : V) : Prop :=
  ∃ f g : List α, evalWord φ g ≠ id ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P

/-- Definitional equality for `Dynamics.IsPreperiodicMap`. -/
lemma isPreperiodicMap_def (φ : α → V → V) (P : V) :
    IsPreperiodicMap φ P =
      ∃ f g : List α, evalWord φ g ≠ id ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P :=
  rfl

/-- Simp characterization of `Dynamics.IsPreperiodicMap`. -/
@[simp, grind =] lemma isPreperiodicMap_iff (φ : α → V → V) (P : V) :
    IsPreperiodicMap φ P ↔
      ∃ f g : List α, evalWord φ g ≠ id ∧ evalWord φ g (evalWord φ f P) = evalWord φ f P :=
  Iff.rfl

/-- Every map-preperiodic point satisfies `Dynamics.IsPreperiodic`, since the empty word evaluates
to the identity map. -/
lemma IsPreperiodic.of_isPreperiodicMap {φ : α → V → V} {P : V} (h : IsPreperiodicMap φ P) :
    IsPreperiodic φ P := by
  rcases h with ⟨f, g, hg, hfix⟩
  refine ⟨f, g, ?_, hfix⟩
  rintro rfl
  exact hg rfl

/-- When `Dynamics.IsFreeSemigroup` holds for $\phi$, `Dynamics.IsPreperiodicMap` is equivalent to
`Dynamics.IsPreperiodic`. -/
theorem IsFreeSemigroup.isPreperiodicMap_iff_isPreperiodic {φ : α → V → V}
    (hfree : IsFreeSemigroup φ) (P : V) :
    IsPreperiodicMap φ P ↔ IsPreperiodic φ P :=
  ⟨IsPreperiodic.of_isPreperiodicMap,
    fun ⟨f, g, hg, hfix⟩ ↦ ⟨f, g, hfree.evalWord_ne_id_of_ne_nil hg, hfix⟩⟩

/-- A point $P \in V$ satisfies `Dynamics.IsPreperiodic` for $\phi$ if and only if some point
$Q \in \mathrm{Orb}_\phi(P)$ in its semigroup orbit is fixed by a map in `Dynamics.mapsOfLength` of
positive word length $n \ge 1$. -/
theorem isPreperiodic_iff_exists_mem_semigroupOrbit_and_mapsOfLength (φ : α → V → V) (P : V) :
    IsPreperiodic φ P ↔
      ∃ Q ∈ semigroupOrbit φ P, ∃ n > 0, ∃ g ∈ mapsOfLength φ n, g Q = Q := by
  refine ⟨fun ⟨f, g, hg, hfix⟩ ↦ ⟨evalWord φ f P, ⟨f, rfl⟩, g.length,
    List.length_pos_iff.mpr hg, evalWord φ g, ⟨g, rfl, rfl⟩, hfix⟩, ?_⟩
  rintro ⟨_, ⟨f, rfl⟩, n, hn, _, ⟨g, rfl, rfl⟩, hfix⟩
  exact ⟨f, g, List.length_pos_iff.mp hn, hfix⟩

/-- A point $P \in V$ satisfies `Dynamics.IsPreperiodicMap` for $\phi$ if and only if some point
$Q \in \mathrm{Orb}_\phi(P)$ in its semigroup orbit is fixed by a non-identity map
$g \in \mathcal{M}_\phi$ in `Dynamics.generatedSemigroup`. -/
theorem isPreperiodicMap_iff_exists_mem_semigroupOrbit_and_generatedSemigroup (φ : α → V → V)
    (P : V) :
    IsPreperiodicMap φ P ↔
      ∃ Q ∈ semigroupOrbit φ P, ∃ g ∈ generatedSemigroup φ, g ≠ id ∧ g Q = Q := by
  refine ⟨fun ⟨f, g, hg, hfix⟩ ↦ ⟨evalWord φ f P, ⟨f, rfl⟩, evalWord φ g, ⟨g, rfl⟩, hg, hfix⟩,
    ?_⟩
  rintro ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, hg, hfix⟩
  exact ⟨f, g, hg, hfix⟩

/-- Every point preperiodic under a single generator $\phi(i)$ in `Dynamics.singlePreperiodicSet`
satisfies `Dynamics.IsPreperiodic` for $\phi$. -/
theorem isPreperiodic_of_mem_singlePreperiodicSet {φ : α → V → V} {i : α} {P : V}
    (hP : P ∈ singlePreperiodicSet (φ i)) : IsPreperiodic φ P := by
  rcases (mem_singlePreperiodicSet_iff_exists_pos_add (φ i) P).mp hP with ⟨m, n, hn, hiter⟩
  refine ⟨List.replicate m i, List.replicate n i, ?_, ?_⟩
  · simp only [ne_eq, List.replicate_eq_nil_iff, hn.ne', not_false_eq_true]
  · rw [evalWord_replicate, evalWord_replicate, ← Function.iterate_add_apply, hiter]

end Dynamics

end SemigroupPreperiodic

section SemigroupPreperiodicExamples

namespace Dynamics

/-- Evaluating a Boolean word $w$ under the constant successor family $m \mapsto m + 1$ on
$\mathbb{N}$ shifts $n$ by the word length $|w|$. -/
lemma evalWord_const_succ_apply (w : List Bool) (n : ℕ) :
    evalWord (fun _ ↦ fun m : ℕ ↦ m + 1) w n = n + w.length := by
  induction w with
  | nil => rw [evalWord_nil_apply, List.length_nil, add_zero]
  | cons _ w ih =>
    rw [evalWord_cons_apply, ih, List.length_cons]
    omega

/-- A constant family of identical successor self-maps indexed by `Bool` does not generate a free
semigroup. -/
theorem not_isFreeSemigroup_const_succ :
    ¬ IsFreeSemigroup (fun _ ↦ fun n : ℕ ↦ n + 1 : Bool → ℕ → ℕ) := by
  intro h
  have heq : evalWord (fun _ ↦ fun n : ℕ ↦ n + 1 : Bool → ℕ → ℕ) [false] =
      evalWord (fun _ ↦ fun n : ℕ ↦ n + 1 : Bool → ℕ → ℕ) [true] := by
    rw [evalWord_singleton, evalWord_singleton]
  have hne : ([false] : List Bool) ≠ [true] := by decide
  exact hne (h heq)

/-- Under the constant successor family $m \mapsto m + 1$ on $\mathbb{N}$, no point
$n \in \mathbb{N}$ is semigroup preperiodic. -/
theorem not_isPreperiodic_const_succ (n : ℕ) :
    ¬ IsPreperiodic (fun _ ↦ fun m : ℕ ↦ m + 1 : Bool → ℕ → ℕ) n := by
  rintro ⟨f, g, hg, heq⟩
  rw [evalWord_const_succ_apply, evalWord_const_succ_apply] at heq
  have hlen : 0 < g.length := List.length_pos_iff.mpr hg
  omega

/-- Under the constant successor family $m \mapsto m + 1$ on $\mathbb{N}$, no point
$n \in \mathbb{N}$ is map-preperiodic. -/
theorem not_isPreperiodicMap_const_succ (n : ℕ) :
    ¬ IsPreperiodicMap (fun _ ↦ fun m : ℕ ↦ m + 1 : Bool → ℕ → ℕ) n :=
  fun h ↦ not_isPreperiodic_const_succ n (IsPreperiodic.of_isPreperiodicMap h)

/-- The clamped shift family $n \mapsto \text{if } n \le 1 \text{ then } 1 \text{ else } n + 1$ on
$\mathbb{N}$ has $0$ as a map-preperiodic point. -/
theorem isPreperiodicMap_clamp_zero :
    IsPreperiodicMap (fun _ ↦ fun n : ℕ ↦ if n ≤ 1 then 1 else n + 1 : Bool → ℕ → ℕ) 0 := by
  refine ⟨[true], [true], ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    rw [evalWord_singleton_apply] at h0
    dsimp at h0
    omega
  · rw [evalWord_singleton_apply, evalWord_singleton_apply]
    rfl

/-- The clamped shift family $n \mapsto \text{if } n \le 1 \text{ then } 1 \text{ else } n + 1$ on
$\mathbb{N}$ has $0$ as a semigroup preperiodic point. -/
theorem isPreperiodic_clamp_zero :
    IsPreperiodic (fun _ ↦ fun n : ℕ ↦ if n ≤ 1 then 1 else n + 1 : Bool → ℕ → ℕ) 0 :=
  IsPreperiodic.of_isPreperiodicMap isPreperiodicMap_clamp_zero

private def signedWordOffset : List Bool → ℤ
  | [] => 0
  | b :: w => signedWordOffset w + if b then 1 else -1

private lemma evalWord_signed_shift_apply (w : List Bool) (z : ℤ) :
    evalWord (fun b : Bool ↦ fun x : ℤ ↦ if b then x + 1 else x - 1) w z =
      z + signedWordOffset w := by
  induction w with
  | nil => simp only [evalWord_nil_apply, signedWordOffset, add_zero]
  | cons b w ih =>
    rw [evalWord_cons_apply, ih]
    cases b <;>
      · dsimp [signedWordOffset]
        omega

/-- Under the bidirectional unit shift family $z \mapsto z \pm 1$ on $\mathbb{Z}$, the point $0$
satisfies `Dynamics.IsPreperiodic` via the non-empty cancelling word $[\mathrm{true},
\mathrm{false}]$. -/
theorem isPreperiodic_signed_shift_zero :
    IsPreperiodic (fun b : Bool ↦ fun z : ℤ ↦ if b then z + 1 else z - 1) 0 :=
  ⟨[], [true, false], List.cons_ne_nil _ _, rfl⟩

/-- Under the bidirectional unit shift family $z \mapsto z \pm 1$ on $\mathbb{Z}$, no point
$z \in \mathbb{Z}$ satisfies `Dynamics.IsPreperiodicMap`, witnessing that `Dynamics.IsPreperiodic`
is strictly weaker than `Dynamics.IsPreperiodicMap` when `Dynamics.IsFreeSemigroup` fails. -/
theorem not_isPreperiodicMap_signed_shift (z : ℤ) :
    ¬ IsPreperiodicMap (fun b : Bool ↦ fun x : ℤ ↦ if b then x + 1 else x - 1) z := by
  rintro ⟨f, g, hg_ne, hfix⟩
  rw [evalWord_signed_shift_apply] at hfix
  have hoff : signedWordOffset g = 0 := by omega
  refine hg_ne (funext fun y ↦ ?_)
  rw [evalWord_signed_shift_apply, hoff, add_zero, id_eq]

end Dynamics

end SemigroupPreperiodicExamples

module

public import PaperLib.Algebra.Universal.Clone.Basic

/-!
# Universal Algebraic Geometry and Algebraic Equivalence of Clones

This module develops universal algebraic geometry for function clones and first-order structures
following Plotkin (1997), Daniyarova--Myasnikov--Remeslennikov (2012), and Pinus (2016): solution
sets of systems of equations (`PaperLib.opSolSet`), operation graphs (`PaperLib.opGraph`),
algebraic sets and graded universal algebraic geometries (`PaperLib.Clone.IsAlgSet`,
`PaperLib.Clone.algSets`, `PaperLib.Clone.algGeom`, `PaperLib.FirstOrder.Language.IsAlgSet`,
`PaperLib.FirstOrder.Language.algSets`, `PaperLib.FirstOrder.Language.algGeom`), the algebraic
closure operator (`PaperLib.Clone.algClosure`) and its point-separation characterization
(`PaperLib.Clone.mem_algClosure_iff`, `PaperLib.Clone.isAlgSet_iff_forall_notMem`), algebraic
equivalence of clones and its quotients and carrier-bijection transport
(`PaperLib.Clone.AlgEquiv`, `PaperLib.Clone.algEquivSetoid`, `PaperLib.Clone.AlgEquivQuot`,
`PaperLib.Clone.ConstMalcevAlgEquivQuot`, `PaperLib.Clone.algEquivQuotEquiv`,
`PaperLib.Clone.constMalcevAlgEquivQuotEquiv`), constant and monotone clones
(`PaperLib.Clone.constClone`, `PaperLib.Clone.monotoneClone`), and concrete separation and
equivalence benchmarks on `Bool`.

## Main declarations

- `PaperLib.opSolSet`, `PaperLib.opGraph`, `PaperLib.Clone.IsAlgSet`, `PaperLib.Clone.algSets`,
  `PaperLib.Clone.algGeom`, `PaperLib.Clone.isAlgSet_univ`, `PaperLib.Clone.IsAlgSet.eq_locus`,
  `PaperLib.Clone.IsAlgSet.inter`, `PaperLib.Clone.isAlgSet_iInter`,
  `PaperLib.Clone.isAlgSet_sInter`, `PaperLib.Clone.IsAlgSet.mono`,
  `PaperLib.Clone.isAlgSet_opGraph_of_mem`, `PaperLib.Clone.isAlgSet_empty_of_isConstantive`.
- `PaperLib.FirstOrder.Language.IsAlgSet`, `PaperLib.FirstOrder.Language.isAlgSet_iff_termClone`,
  `PaperLib.FirstOrder.Language.algSets`, `PaperLib.FirstOrder.Language.algGeom`.
- `PaperLib.Clone.algClosure`, `PaperLib.Clone.subset_algClosure`,
  `PaperLib.Clone.isAlgSet_algClosure`, `PaperLib.Clone.algClosure_idem`,
  `PaperLib.Clone.isAlgSet_iff_algClosure_eq`, `PaperLib.Clone.mem_algClosure_iff`,
  `PaperLib.Clone.notMem_algClosure_iff`, `PaperLib.Clone.isAlgSet_iff_forall_notMem`.
- `PaperLib.Clone.AlgEquiv`, `PaperLib.Clone.algEquiv_iff`,
  `PaperLib.Clone.algEquiv_iff_algClosure`, `PaperLib.Clone.algEquivSetoid`,
  `PaperLib.Clone.AlgEquivQuot`, `PaperLib.Clone.ConstMalcevAlgEquivQuot`,
  `PaperLib.Clone.isAlgSet_map_iff`, `PaperLib.Clone.isAlgSet_image_map_iff`,
  `PaperLib.Clone.algClosure_image_map`, `PaperLib.Clone.algEquiv_map_iff`,
  `PaperLib.Clone.algEquivQuotEquiv`, `PaperLib.Clone.constMalcevAlgEquivQuotEquiv`.
- `PaperLib.Clone.constClone`, `PaperLib.Clone.monotoneClone`,
  `PaperLib.Clone.not_algEquiv_bot_of_isConstantive`,
  `PaperLib.Clone.not_algEquiv_bot_constClone_bool`, `PaperLib.Clone.not_algEquiv_bot_top_bool`,
  `PaperLib.Clone.monotoneClone_ne_top_bool`, `PaperLib.Clone.monotoneClone_algEquiv_top_bool`,
  `PaperLib.Clone.exists_ne_and_algEquiv_bool`.

## References

* Erhard Aichinger, Bernardo Rossi, *On the number of universal algebraic geometries*,
  arXiv:2107.11063 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

universe u v w

section EquationsAndGraphs

variable {A : Type u}

/-- The solution set in `Fin n → A` of a system `E` of `n`-ary operation equations `(f, g)`. -/
@[expose]
def opSolSet {n : ℕ} (E : Set (((Fin n → A) → A) × ((Fin n → A) → A))) : Set (Fin n → A) :=
  {x | ∀ p ∈ E, p.1 x = p.2 x}

/-- Definitional unfolding of `opSolSet`. -/
lemma opSolSet_def {n : ℕ} (E : Set (((Fin n → A) → A) × ((Fin n → A) → A))) :
    opSolSet E = {x | ∀ p ∈ E, p.1 x = p.2 x} := rfl

/-- Membership characterization for the operation equation solution set `opSolSet E`. -/
@[grind =]
lemma mem_opSolSet_iff {n : ℕ} {E : Set (((Fin n → A) → A) × ((Fin n → A) → A))}
    {x : Fin n → A} : x ∈ opSolSet E ↔ ∀ p ∈ E, p.1 x = p.2 x := Iff.rfl

/-- The empty system of `n`-ary equations has full solution set `Set.univ`. -/
@[simp]
theorem opSolSet_empty {n : ℕ} :
    opSolSet (∅ : Set (((Fin n → A) → A) × ((Fin n → A) → A))) = Set.univ := by
  ext x; simp [mem_opSolSet_iff]

/-- The solution set of a singleton equation `{p}` is the equalizer locus `{x | p.1 x = p.2 x}`. -/
@[simp]
theorem opSolSet_singleton {n : ℕ} (p : ((Fin n → A) → A) × ((Fin n → A) → A)) :
    opSolSet ({p} : Set (((Fin n → A) → A) × ((Fin n → A) → A))) = {x | p.1 x = p.2 x} := by
  ext x; simp [mem_opSolSet_iff]

/-- The solution set of `E₁ ∪ E₂` is the intersection `opSolSet E₁ ∩ opSolSet E₂`. -/
theorem opSolSet_union {n : ℕ} (E₁ E₂ : Set (((Fin n → A) → A) × ((Fin n → A) → A))) :
    opSolSet (E₁ ∪ E₂) = opSolSet E₁ ∩ opSolSet E₂ := by
  ext x; simp [mem_opSolSet_iff, or_imp, forall_and]

/-- The solution set of an indexed union `⋃ i, E i` is `⋂ i, opSolSet (E i)`. -/
theorem opSolSet_iUnion {ι : Sort*} {n : ℕ}
    (E : ι → Set (((Fin n → A) → A) × ((Fin n → A) → A))) :
    opSolSet (⋃ i, E i) = ⋂ i, opSolSet (E i) := by
  ext x; simp only [mem_opSolSet_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i p hp ↦ h p i hp, fun h p i hp ↦ h i p hp⟩

/-- The graph of `f : (Fin n → A) → A`, viewed as `{x : Fin (n + 1) → A | x (Fin.last n) =
f (Fin.init x)}`. -/
@[expose]
def opGraph {n : ℕ} (f : (Fin n → A) → A) : Set (Fin (n + 1) → A) :=
  {x | x (Fin.last n) = f (Fin.init x)}

/-- Definitional unfolding of `opGraph`. -/
lemma opGraph_def {n : ℕ} (f : (Fin n → A) → A) :
    opGraph f = {x | x (Fin.last n) = f (Fin.init x)} := rfl

/-- Membership characterization for the operation graph `opGraph f`. -/
@[simp, grind =]
lemma mem_opGraph_iff {n : ℕ} {f : (Fin n → A) → A} {x : Fin (n + 1) → A} :
    x ∈ opGraph f ↔ x (Fin.last n) = f (Fin.init x) := Iff.rfl

end EquationsAndGraphs

namespace Clone

section AlgebraicSets

variable {A : Type u}

/-- A subset `B : Set (Fin n → A)` is an `n`-ary algebraic set of `C` if `0 < n` and `B` is the
solution set of a system of equations over `C.ops n`. -/
@[expose]
def IsAlgSet (C : Clone A) (n : ℕ) (B : Set (Fin n → A)) : Prop :=
  0 < n ∧ ∃ E ⊆ C.ops n ×ˢ C.ops n, B = opSolSet E

/-- Definitional unfolding of `Clone.IsAlgSet`. -/
lemma isAlgSet_def (C : Clone A) (n : ℕ) (B : Set (Fin n → A)) :
    C.IsAlgSet n B = (0 < n ∧ ∃ E ⊆ C.ops n ×ˢ C.ops n, B = opSolSet E) := rfl

/-- Characterization of `Clone.IsAlgSet`. -/
@[grind =]
lemma isAlgSet_iff {C : Clone A} {n : ℕ} {B : Set (Fin n → A)} :
    C.IsAlgSet n B ↔ 0 < n ∧ ∃ E ⊆ C.ops n ×ˢ C.ops n, B = opSolSet E := Iff.rfl

/-- Every algebraic set of a clone has strictly positive arity. -/
theorem IsAlgSet.pos {C : Clone A} {n : ℕ} {B : Set (Fin n → A)} (hB : C.IsAlgSet n B) : 0 < n :=
  hB.1

/-- No subset at arity `0` is an algebraic set of a clone. -/
@[simp, grind ←]
theorem not_isAlgSet_zero (C : Clone A) (B : Set (Fin 0 → A)) : ¬ C.IsAlgSet 0 B :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- The collection $\mathrm{Alg}_n\,\mathcal{C}$ of all `n`-ary algebraic sets of `C`. -/
@[expose]
def algSets (C : Clone A) (n : ℕ) : Set (Set (Fin n → A)) := {B | C.IsAlgSet n B}

/-- Definitional unfolding of `Clone.algSets`. -/
lemma algSets_def (C : Clone A) (n : ℕ) : C.algSets n = {B | C.IsAlgSet n B} := rfl

/-- Membership characterization for `Clone.algSets`. -/
@[simp, grind =]
lemma mem_algSets_iff {C : Clone A} {n : ℕ} {B : Set (Fin n → A)} :
    B ∈ C.algSets n ↔ C.IsAlgSet n B := Iff.rfl

/-- At arity `0`, `C.algSets 0` is empty. -/
@[simp]
theorem algSets_zero (C : Clone A) : C.algSets 0 = ∅ := by ext B; simp

/-- The universal algebraic geometry $\mathrm{Alg}\,\mathcal{C}$ of `C` across positive arities. -/
@[expose]
def algGeom (C : Clone A) : Set (Σ n : ℕ, Set (Fin n → A)) := {p | C.IsAlgSet p.1 p.2}

/-- Definitional unfolding of `Clone.algGeom`. -/
lemma algGeom_def (C : Clone A) : C.algGeom = {p | C.IsAlgSet p.1 p.2} := rfl

/-- Membership characterization for `Clone.algGeom`. -/
@[simp, grind =]
lemma mem_algGeom_iff {C : Clone A} {p : Σ n : ℕ, Set (Fin n → A)} :
    p ∈ C.algGeom ↔ C.IsAlgSet p.1 p.2 := Iff.rfl

/-- For `0 < n`, the ambient power `Set.univ : Set (Fin n → A)` is algebraic in `C`. -/
theorem isAlgSet_univ {C : Clone A} {n : ℕ} (hn : 0 < n) :
    C.IsAlgSet n (Set.univ : Set (Fin n → A)) := ⟨hn, ∅, Set.empty_subset _, opSolSet_empty.symm⟩

/-- The equalizer locus `{x | f x = g x}` of two `n`-ary operations in `C` is algebraic in `C`. -/
theorem IsAlgSet.eq_locus {C : Clone A} {n : ℕ} {f g : (Fin n → A) → A}
    (hf : f ∈ C.ops n) (hg : g ∈ C.ops n) : C.IsAlgSet n {x | f x = g x} :=
  ⟨C.pos_of_mem hf, {(f, g)}, Set.singleton_subset_iff.mpr ⟨hf, hg⟩,
    (opSolSet_singleton (f, g)).symm⟩

/-- Binary intersection of `n`-ary algebraic sets of `C` is algebraic in `C`. -/
theorem IsAlgSet.inter {C : Clone A} {n : ℕ} {B₁ B₂ : Set (Fin n → A)}
    (h₁ : C.IsAlgSet n B₁) (h₂ : C.IsAlgSet n B₂) : C.IsAlgSet n (B₁ ∩ B₂) := by
  rcases h₁ with ⟨hn, E₁, hE₁, rfl⟩; rcases h₂ with ⟨_, E₂, hE₂, rfl⟩
  exact ⟨hn, E₁ ∪ E₂, Set.union_subset hE₁ hE₂, (opSolSet_union E₁ E₂).symm⟩

/-- Arbitrary indexed intersections of `n`-ary algebraic sets (`0 < n`) are algebraic in `C`. -/
theorem isAlgSet_iInter {ι : Sort*} {C : Clone A} {n : ℕ} (hn : 0 < n)
    {B : ι → Set (Fin n → A)} (hB : ∀ i, C.IsAlgSet n (B i)) : C.IsAlgSet n (⋂ i, B i) := by
  classical
  choose E hE hBE using fun i ↦ (hB i).2
  exact ⟨hn, ⋃ i, E i, Set.iUnion_subset hE, (Set.iInter_congr hBE).trans (opSolSet_iUnion E).symm⟩

/-- Arbitrary set intersections `⋂₀ ℬ` of `n`-ary algebraic sets (`0 < n`) are algebraic in `C`. -/
theorem isAlgSet_sInter {C : Clone A} {n : ℕ} (hn : 0 < n)
    {ℬ : Set (Set (Fin n → A))} (hℬ : ∀ B ∈ ℬ, C.IsAlgSet n B) : C.IsAlgSet n (⋂₀ ℬ) := by
  rw [Set.sInter_eq_biInter]
  exact isAlgSet_iInter hn fun B ↦ isAlgSet_iInter hn fun hB ↦ hℬ B hB

/-- Monotonicity of algebraic sets in the clone (`C₁ ≤ C₂`). -/
theorem IsAlgSet.mono {C₁ C₂ : Clone A} (hle : C₁ ≤ C₂) {n : ℕ} {B : Set (Fin n → A)}
    (hB : C₁.IsAlgSet n B) : C₂.IsAlgSet n B := by
  rcases hB with ⟨hn, E, hE, rfl⟩
  exact ⟨hn, E, hE.trans (Set.prod_mono (Clone.le_iff.mp hle n) (Clone.le_iff.mp hle n)), rfl⟩

/-- The graph `opGraph f` of every `f ∈ C.ops n` is an `(n + 1)`-ary algebraic set of `C`. -/
theorem isAlgSet_opGraph_of_mem {C : Clone A} {n : ℕ} {f : (Fin n → A) → A}
    (hf : f ∈ C.ops n) : C.IsAlgSet (n + 1) (opGraph f) := by
  have heq : opGraph f = {x : Fin (n + 1) → A | x (Fin.last n) = minorOp f Fin.castSucc x} :=
    Set.ext fun _ ↦ Iff.rfl
  exact heq ▸ IsAlgSet.eq_locus (C.proj_mem (Fin.last n)) (C.minorOp_mem hf Fin.castSucc)

/-- On a nontrivial carrier, `∅` at any positive arity is algebraic in every constantive clone. -/
theorem isAlgSet_empty_of_isConstantive [Nontrivial A] {C : Clone A} (hC : C.IsConstantive)
    {n : ℕ} (hn : 0 < n) : C.IsAlgSet n ∅ := by
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  have h := IsAlgSet.eq_locus (hC.const_mem hn a) (hC.const_mem hn b)
  have hempty : {x : Fin n → A | a = b} = ∅ := by ext x; simp [hab]
  rwa [hempty] at h

end AlgebraicSets

section AlgebraicClosure

variable {A : Type u}

/-- The algebraic closure $\mathrm{V}_{\mathcal{C}}(X)$ of `X : Set (Fin n → A)` with respect to
`C`, defined as the intersection of all `n`-ary algebraic sets of `C` containing `X`. -/
@[expose]
def algClosure (C : Clone A) {n : ℕ} (X : Set (Fin n → A)) : Set (Fin n → A) :=
  ⋂₀ {B | C.IsAlgSet n B ∧ X ⊆ B}

/-- Definitional unfolding of `Clone.algClosure`. -/
lemma algClosure_def (C : Clone A) {n : ℕ} (X : Set (Fin n → A)) :
    C.algClosure X = ⋂₀ {B | C.IsAlgSet n B ∧ X ⊆ B} := rfl

/-- Extensivity of algebraic closure: `X ⊆ C.algClosure X`. -/
theorem subset_algClosure (C : Clone A) {n : ℕ} (X : Set (Fin n → A)) : X ⊆ C.algClosure X :=
  fun _ hx _ hB ↦ hB.2 hx

/-- For `0 < n`, `C.algClosure X` is an `n`-ary algebraic set of `C`. -/
theorem isAlgSet_algClosure {C : Clone A} {n : ℕ} (hn : 0 < n) (X : Set (Fin n → A)) :
    C.IsAlgSet n (C.algClosure X) := isAlgSet_sInter hn fun _ hB ↦ hB.1

/-- `C.algClosure X` is contained in every `n`-ary algebraic set `B` of `C` containing `X`. -/
theorem algClosure_le_of_isAlgSet {C : Clone A} {n : ℕ} {X B : Set (Fin n → A)}
    (hB : C.IsAlgSet n B) (hXB : X ⊆ B) : C.algClosure X ⊆ B := Set.sInter_subset_of_mem ⟨hB, hXB⟩

/-- Monotonicity of `Clone.algClosure` with respect to subset inclusion. -/
theorem algClosure_mono {C : Clone A} {n : ℕ} {X Y : Set (Fin n → A)} (hXY : X ⊆ Y) :
    C.algClosure X ⊆ C.algClosure Y := Set.sInter_subset_sInter fun _ hB ↦ ⟨hB.1, hXY.trans hB.2⟩

/-- Antitonicity of `Clone.algClosure` in the clone (`C₁ ≤ C₂`). -/
theorem algClosure_anti_clone {C₁ C₂ : Clone A} (hle : C₁ ≤ C₂) {n : ℕ} (X : Set (Fin n → A)) :
    C₂.algClosure X ⊆ C₁.algClosure X := Set.sInter_subset_sInter fun _ hB ↦ ⟨hB.1.mono hle, hB.2⟩

/-- Idempotence of the algebraic closure operator `Clone.algClosure`. -/
@[simp]
theorem algClosure_idem (C : Clone A) {n : ℕ} (X : Set (Fin n → A)) :
    C.algClosure (C.algClosure X) = C.algClosure X := by
  cases n with
  | zero =>
    have h0 : ∀ Y : Set (Fin 0 → A), C.algClosure Y = Set.univ := fun Y ↦ by
      ext x; simp [algClosure_def]
    rw [h0, h0]
  | succ m =>
    exact Set.Subset.antisymm
      (algClosure_le_of_isAlgSet (isAlgSet_algClosure (Nat.succ_pos m) X) Set.Subset.rfl)
      (C.subset_algClosure (C.algClosure X))

/-- Every algebraic set of `C` is equal to its own algebraic closure. -/
theorem IsAlgSet.algClosure_eq {C : Clone A} {n : ℕ} {B : Set (Fin n → A)}
    (hB : C.IsAlgSet n B) : C.algClosure B = B :=
  Set.Subset.antisymm (algClosure_le_of_isAlgSet hB Set.Subset.rfl) (C.subset_algClosure B)

/-- For `0 < n`, a subset `X : Set (Fin n → A)` is algebraic in `C` iff `C.algClosure X = X`. -/
theorem isAlgSet_iff_algClosure_eq {C : Clone A} {n : ℕ} (hn : 0 < n) {X : Set (Fin n → A)} :
    C.IsAlgSet n X ↔ C.algClosure X = X :=
  ⟨IsAlgSet.algClosure_eq, fun h ↦ h ▸ isAlgSet_algClosure hn X⟩

/-- Point-separation characterization of `Clone.algClosure`: `a ∈ C.algClosure X` iff every pair of
`n`-ary operations in `C` agreeing on `X` also agrees at `a`. -/
theorem mem_algClosure_iff {C : Clone A} {n : ℕ} {X : Set (Fin n → A)} {a : Fin n → A} :
    a ∈ C.algClosure X ↔ ∀ f ∈ C.ops n, ∀ g ∈ C.ops n, Set.EqOn f g X → f a = g a := by
  refine ⟨fun ha f hf g hg hfg ↦ algClosure_le_of_isAlgSet (IsAlgSet.eq_locus hf hg) hfg ha, ?_⟩
  rintro h _ ⟨⟨_, E, hE, rfl⟩, hXB⟩ p hp
  exact h p.1 (hE hp).1 p.2 (hE hp).2 fun x hx ↦ hXB hx p hp

/-- Contrapositive point-separation theorem: `a ∉ C.algClosure X` iff two `n`-ary operations in `C`
agree on `X` and separate `a`. -/
theorem notMem_algClosure_iff {C : Clone A} {n : ℕ} {X : Set (Fin n → A)} {a : Fin n → A} :
    a ∉ C.algClosure X ↔ ∃ f ∈ C.ops n, ∃ g ∈ C.ops n, Set.EqOn f g X ∧ f a ≠ g a := by
  simp only [mem_algClosure_iff, not_forall, exists_prop]

/-- Point-separation characterization of `Clone.IsAlgSet` for `0 < n`: `B` is algebraic in `C` iff
every tuple `a ∉ B` can be separated from `B` by two `n`-ary operations in `C`. -/
theorem isAlgSet_iff_forall_notMem {C : Clone A} {n : ℕ} (hn : 0 < n) {B : Set (Fin n → A)} :
    C.IsAlgSet n B ↔ ∀ a ∉ B, ∃ f ∈ C.ops n, ∃ g ∈ C.ops n, Set.EqOn f g B ∧ f a ≠ g a := by
  rw [isAlgSet_iff_algClosure_eq hn]
  refine ⟨fun hB a ha ↦ notMem_algClosure_iff.mp (hB.symm ▸ ha), fun h ↦ ?_⟩
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (C.subset_algClosure B)
  by_contra haB; exact notMem_algClosure_iff.mpr (h a haB) ha

end AlgebraicClosure

section AlgebraicEquivalence

variable {A : Type u} {B : Type v} {C_t : Type w}

/-- Two clones `C, D : Clone A` are algebraically equivalent ($\mathcal{C} \sim_{\mathrm{alg}}
\mathcal{D}$) if they determine the same universal algebraic geometry. -/
@[expose]
def AlgEquiv (C D : Clone A) : Prop := C.algGeom = D.algGeom

/-- Definitional unfolding of `Clone.AlgEquiv`. -/
lemma algEquiv_def (C D : Clone A) : C.AlgEquiv D = (C.algGeom = D.algGeom) := rfl

/-- `C.AlgEquiv D` holds iff `C.algSets n = D.algSets n` for every positive arity `0 < n`. -/
@[grind =]
theorem algEquiv_iff {C D : Clone A} :
    C.AlgEquiv D ↔ ∀ n, 0 < n → C.algSets n = D.algSets n := by
  refine ⟨fun h n _ ↦ Set.ext fun S ↦ Set.ext_iff.mp h ⟨n, S⟩, fun h ↦ Set.ext fun ⟨n, S⟩ ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m => exact Set.ext_iff.mp (h (m + 1) (Nat.succ_pos m)) S

/-- Closure-operator criterion: `C.AlgEquiv D` iff `C` and `D` induce the same `algClosure` at
every positive arity. -/
theorem algEquiv_iff_algClosure {C D : Clone A} :
    C.AlgEquiv D ↔
      ∀ (n : ℕ), 0 < n → ∀ X : Set (Fin n → A), C.algClosure X = D.algClosure X := by
  rw [algEquiv_iff]
  refine ⟨fun h n hn X ↦ ?_, fun h n hn ↦ ?_⟩
  · have hsets : ∀ S : Set (Fin n → A), C.IsAlgSet n S ↔ D.IsAlgSet n S :=
      fun S ↦ Set.ext_iff.mp (h n hn) S
    simp only [algClosure_def, hsets]
  · ext X; simp only [mem_algSets_iff, isAlgSet_iff_algClosure_eq hn, h n hn X]

/-- Reflexivity of `Clone.AlgEquiv`. -/
@[refl]
theorem AlgEquiv.refl (C : Clone A) : C.AlgEquiv C := rfl

/-- Symmetry of `Clone.AlgEquiv`. -/
@[symm]
theorem AlgEquiv.symm {C D : Clone A} (h : C.AlgEquiv D) : D.AlgEquiv C := Eq.symm h

/-- Transitivity of `Clone.AlgEquiv`. -/
theorem AlgEquiv.trans {C D E : Clone A} (h₁ : C.AlgEquiv D) (h₂ : D.AlgEquiv E) :
    C.AlgEquiv E := Eq.trans h₁ h₂

/-- Commutativity of `Clone.AlgEquiv`. -/
theorem algEquiv_comm {C D : Clone A} : C.AlgEquiv D ↔ D.AlgEquiv C :=
  ⟨AlgEquiv.symm, AlgEquiv.symm⟩

/-- `Clone.AlgEquiv` is an equivalence relation on `Clone A`. -/
theorem equivalence_algEquiv (A : Type u) : Equivalence (AlgEquiv (A := A)) :=
  ⟨AlgEquiv.refl, AlgEquiv.symm, AlgEquiv.trans⟩

/-- The setoid on `Clone A` given by algebraic equivalence `Clone.AlgEquiv`. -/
@[expose]
def algEquivSetoid (A : Type u) : Setoid (Clone A) := ⟨AlgEquiv, equivalence_algEquiv A⟩

/-- Relation characterization for `Clone.algEquivSetoid`. -/
@[simp, grind =]
lemma algEquivSetoid_r {C D : Clone A} : (algEquivSetoid A).r C D ↔ C.AlgEquiv D := Iff.rfl

/-- The quotient $\mathcal{L}_A / {\sim_{\mathrm{alg}}}$ of `Clone A` modulo `Clone.AlgEquiv`. -/
@[expose]
def AlgEquivQuot (A : Type u) : Type u := Quotient (algEquivSetoid A)

/-- Canonical projection from `Clone A` onto `Clone.AlgEquivQuot A`. -/
@[expose]
def algEquivQuotMk (C : Clone A) : AlgEquivQuot A := Quotient.mk (algEquivSetoid A) C

/-- `Clone.algEquivQuotMk` is surjective. -/
theorem surjective_algEquivQuotMk (A : Type u) :
    Function.Surjective (algEquivQuotMk (A := A)) := Quotient.mk_surjective

/-- Equality in `Clone.AlgEquivQuot A` characterizes `Clone.AlgEquiv`. -/
@[simp, grind =]
theorem algEquivQuotMk_eq_iff {C D : Clone A} :
    algEquivQuotMk C = algEquivQuotMk D ↔ C.AlgEquiv D := Quotient.eq

/-- The setoid on constantive Mal'cev clones on `A` induced by `Clone.AlgEquiv`. -/
@[expose]
def constMalcevAlgEquivSetoid (A : Type u) :
    Setoid {C : Clone A // C.IsConstantive ∧ C.IsMalcev} :=
  (algEquivSetoid A).comap Subtype.val

/-- Relation characterization for `Clone.constMalcevAlgEquivSetoid`. -/
@[simp, grind =]
lemma constMalcevAlgEquivSetoid_r {C D : {C : Clone A // C.IsConstantive ∧ C.IsMalcev}} :
    (constMalcevAlgEquivSetoid A).r C D ↔ C.val.AlgEquiv D.val := Iff.rfl

/-- The quotient of constantive Mal'cev clones on `A` modulo algebraic equivalence. -/
@[expose]
def ConstMalcevAlgEquivQuot (A : Type u) : Type u := Quotient (constMalcevAlgEquivSetoid A)

/-- Canonical projection onto `Clone.ConstMalcevAlgEquivQuot A`. -/
@[expose]
def constMalcevAlgEquivQuotMk (C : {C : Clone A // C.IsConstantive ∧ C.IsMalcev}) :
    ConstMalcevAlgEquivQuot A := Quotient.mk (constMalcevAlgEquivSetoid A) C

/-- `Clone.constMalcevAlgEquivQuotMk` is surjective. -/
theorem surjective_constMalcevAlgEquivQuotMk (A : Type u) :
    Function.Surjective (constMalcevAlgEquivQuotMk (A := A)) := Quotient.mk_surjective

/-- Equality in `Clone.ConstMalcevAlgEquivQuot A` characterizes `Clone.AlgEquiv` on carriers. -/
@[simp, grind =]
theorem constMalcevAlgEquivQuotMk_eq_iff {C D : {C : Clone A // C.IsConstantive ∧ C.IsMalcev}} :
    constMalcevAlgEquivQuotMk C = constMalcevAlgEquivQuotMk D ↔ C.val.AlgEquiv D.val := Quotient.eq

private lemma isAlgSet_preimage_of_map {X : Type*} {Y : Type*} (e : X ≃ Y) {C : Clone X}
    {n : ℕ} {S : Set (Fin n → Y)} (h : (C.map e).IsAlgSet n S) :
    C.IsAlgSet n ((fun x : Fin n → X ↦ e ∘ x) ⁻¹' S) := by
  rcases h with ⟨hn, E, hE, rfl⟩
  let pull : ((Fin n → Y) → Y) × ((Fin n → Y) → Y) → ((Fin n → X) → X) × ((Fin n → X) → X) :=
    fun p ↦ (fun x ↦ e.symm (p.1 (e ∘ x)), fun x ↦ e.symm (p.2 (e ∘ x)))
  refine ⟨hn, pull '' E, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(mem_map_ops_iff e C).mp (hE hp).1, (mem_map_ops_iff e C).mp (hE hp).2⟩
  · ext x
    exact ⟨by rintro hx _ ⟨p, hp, rfl⟩; exact congrArg e.symm (hx p hp),
      fun hx p hp ↦ e.symm.injective (hx (pull p) ⟨p, hp, rfl⟩)⟩

/-- Preimage transport of algebraic sets along `e : A ≃ B`: `(C.map e).IsAlgSet n S` iff
`C.IsAlgSet n ((e ∘ ·) ⁻¹' S)`. -/
@[simp]
theorem isAlgSet_map_iff (e : A ≃ B) (C : Clone A) (n : ℕ) (S : Set (Fin n → B)) :
    (C.map e).IsAlgSet n S ↔ C.IsAlgSet n ((fun x : Fin n → A ↦ e ∘ x) ⁻¹' S) := by
  refine ⟨isAlgSet_preimage_of_map e, fun h ↦ ?_⟩
  have hC : (C.map e).map e.symm = C := by rw [← map_trans, Equiv.self_trans_symm, map_refl]
  rw [← hC] at h
  have h' := isAlgSet_preimage_of_map e.symm h
  have hpre : (fun y : Fin n → B ↦ e.symm ∘ y) ⁻¹' ((fun x : Fin n → A ↦ e ∘ x) ⁻¹' S) = S := by
    ext y; simp [Function.comp_def]
  rwa [hpre] at h'

/-- Direct-image transport of algebraic sets along `e : A ≃ B`: `(e ∘ ·) '' X` is algebraic in
`C.map e` iff `X` is algebraic in `C`. -/
theorem isAlgSet_image_map_iff (e : A ≃ B) (C : Clone A) (n : ℕ) (X : Set (Fin n → A)) :
    (C.map e).IsAlgSet n ((fun x : Fin n → A ↦ e ∘ x) '' X) ↔ C.IsAlgSet n X := by
  rw [isAlgSet_map_iff, Set.preimage_image_eq (f := fun x : Fin n → A ↦ e ∘ x) X
    (fun _ _ h ↦ funext fun i ↦ e.injective (congrFun h i))]

/-- Algebraic closure commutes with componentwise bijection transport `(e ∘ ·)` across carriers. -/
theorem algClosure_image_map (e : A ≃ B) (C : Clone A) {n : ℕ} (X : Set (Fin n → A)) :
    (C.map e).algClosure ((fun x : Fin n → A ↦ e ∘ x) '' X) =
      (fun x : Fin n → A ↦ e ∘ x) '' C.algClosure X := by
  ext y; constructor
  · intro hy
    refine ⟨e.symm ∘ y, fun S ⟨hS, hXS⟩ ↦ ?_, funext fun i ↦ e.apply_symm_apply (y i)⟩
    have himg : (C.map e).IsAlgSet n ((fun x : Fin n → A ↦ e ∘ x) '' S) :=
      (isAlgSet_image_map_iff e C n S).mpr hS
    rcases hy ((fun x : Fin n → A ↦ e ∘ x) '' S) ⟨himg, Set.image_mono hXS⟩ with ⟨x, hx, hxy⟩
    have hxeq : x = e.symm ∘ y := funext fun i ↦ by
      simpa [Function.comp_apply] using congrArg e.symm (congrFun hxy i)
    rwa [← hxeq]
  · rintro ⟨x, hx, rfl⟩ S ⟨hS, hXS⟩
    exact hx ((fun x : Fin n → A ↦ e ∘ x) ⁻¹' S)
      ⟨(isAlgSet_map_iff e C n S).mp hS, Set.image_subset_iff.mp hXS⟩

/-- Algebraic equivalence of clones is invariant under carrier transport `Clone.map`. -/
@[simp, grind =]
theorem algEquiv_map_iff (e : A ≃ B) (C D : Clone A) :
    (C.map e).AlgEquiv (D.map e) ↔ C.AlgEquiv D := by
  simp only [algEquiv_iff]
  refine ⟨fun h n hn ↦ Set.ext fun X ↦ ?_, fun h n hn ↦ Set.ext fun S ↦ ?_⟩
  · rw [mem_algSets_iff, mem_algSets_iff, ← isAlgSet_image_map_iff e C,
      ← isAlgSet_image_map_iff e D]
    exact Set.ext_iff.mp (h n hn) _
  · rw [mem_algSets_iff, mem_algSets_iff, isAlgSet_map_iff, isAlgSet_map_iff]
    exact Set.ext_iff.mp (h n hn) _

/-- Bijection `Clone.AlgEquivQuot A ≃ Clone.AlgEquivQuot B` induced by `e : A ≃ B`. -/
@[expose]
def algEquivQuotEquiv (e : A ≃ B) : AlgEquivQuot A ≃ AlgEquivQuot B where
  toFun := Quotient.lift (fun C ↦ algEquivQuotMk (C.map e))
    fun _ _ h ↦ algEquivQuotMk_eq_iff.mpr ((algEquiv_map_iff e _ _).mpr h)
  invFun := Quotient.lift (fun C ↦ algEquivQuotMk (C.map e.symm))
    fun _ _ h ↦ algEquivQuotMk_eq_iff.mpr ((algEquiv_map_iff e.symm _ _).mpr h)
  left_inv := Quotient.ind fun C ↦ by
    change algEquivQuotMk ((C.map e).map e.symm) = algEquivQuotMk C
    rw [← map_trans, Equiv.self_trans_symm, map_refl]
  right_inv := Quotient.ind fun C ↦ by
    change algEquivQuotMk ((C.map e.symm).map e) = algEquivQuotMk C
    rw [← map_trans, Equiv.symm_trans_self, map_refl]

/-- Action of `Clone.algEquivQuotEquiv e` on quotient classes `Clone.algEquivQuotMk C`. -/
@[simp, grind =]
theorem algEquivQuotEquiv_mk (e : A ≃ B) (C : Clone A) :
    algEquivQuotEquiv e (algEquivQuotMk C) = algEquivQuotMk (C.map e) := rfl

/-- The inverse of `Clone.algEquivQuotEquiv e` is `Clone.algEquivQuotEquiv e.symm`. -/
@[simp]
theorem algEquivQuotEquiv_symm (e : A ≃ B) :
    (algEquivQuotEquiv e).symm = algEquivQuotEquiv e.symm := rfl

/-- `Clone.algEquivQuotEquiv` sends the identity equivalence to the identity equivalence. -/
@[simp]
theorem algEquivQuotEquiv_refl :
    algEquivQuotEquiv (Equiv.refl A) = Equiv.refl (AlgEquivQuot A) := by
  ext q; refine Quotient.inductionOn q fun C ↦ ?_
  change algEquivQuotEquiv (Equiv.refl A) (algEquivQuotMk C) = algEquivQuotMk C; simp

/-- `Clone.algEquivQuotEquiv` respects composition of equivalences. -/
@[simp]
theorem algEquivQuotEquiv_trans (e₁ : A ≃ B) (e₂ : B ≃ C_t) :
    algEquivQuotEquiv (e₁.trans e₂) = (algEquivQuotEquiv e₁).trans (algEquivQuotEquiv e₂) := by
  ext q; refine Quotient.inductionOn q fun C ↦ ?_
  change algEquivQuotEquiv (e₁.trans e₂) (algEquivQuotMk C) =
    algEquivQuotEquiv e₂ (algEquivQuotEquiv e₁ (algEquivQuotMk C)); simp

/-- Bijection `Clone.ConstMalcevAlgEquivQuot A ≃ Clone.ConstMalcevAlgEquivQuot B` induced by
`e : A ≃ B`. -/
@[expose]
def constMalcevAlgEquivQuotEquiv (e : A ≃ B) :
    ConstMalcevAlgEquivQuot A ≃ ConstMalcevAlgEquivQuot B where
  toFun := Quotient.lift
    (fun C ↦ constMalcevAlgEquivQuotMk
      ⟨C.val.map e, (isConstantive_map_iff e C.val).mpr C.property.1,
        (isMalcev_map_iff e C.val).mpr C.property.2⟩)
    fun _ _ h ↦ constMalcevAlgEquivQuotMk_eq_iff.mpr ((algEquiv_map_iff e _ _).mpr h)
  invFun := Quotient.lift
    (fun C ↦ constMalcevAlgEquivQuotMk
      ⟨C.val.map e.symm, (isConstantive_map_iff e.symm C.val).mpr C.property.1,
        (isMalcev_map_iff e.symm C.val).mpr C.property.2⟩)
    fun _ _ h ↦ constMalcevAlgEquivQuotMk_eq_iff.mpr ((algEquiv_map_iff e.symm _ _).mpr h)
  left_inv := Quotient.ind fun C ↦ by
    apply constMalcevAlgEquivQuotMk_eq_iff.mpr; dsimp only
    rw [← map_trans, Equiv.self_trans_symm, map_refl]
  right_inv := Quotient.ind fun C ↦ by
    apply constMalcevAlgEquivQuotMk_eq_iff.mpr; dsimp only
    rw [← map_trans, Equiv.symm_trans_self, map_refl]

/-- Action of `Clone.constMalcevAlgEquivQuotEquiv e` on quotient classes. -/
@[simp, grind =]
theorem constMalcevAlgEquivQuotEquiv_mk (e : A ≃ B)
    (C : {C : Clone A // C.IsConstantive ∧ C.IsMalcev}) :
    constMalcevAlgEquivQuotEquiv e (constMalcevAlgEquivQuotMk C) =
      constMalcevAlgEquivQuotMk
        ⟨C.val.map e, (isConstantive_map_iff e C.val).mpr C.property.1,
          (isMalcev_map_iff e C.val).mpr C.property.2⟩ := rfl

/-- The inverse of `Clone.constMalcevAlgEquivQuotEquiv e` is
`Clone.constMalcevAlgEquivQuotEquiv e.symm`. -/
@[simp]
theorem constMalcevAlgEquivQuotEquiv_symm (e : A ≃ B) :
    (constMalcevAlgEquivQuotEquiv e).symm = constMalcevAlgEquivQuotEquiv e.symm := rfl

/-- `Clone.constMalcevAlgEquivQuotEquiv` sends the identity equivalence to the identity. -/
@[simp]
theorem constMalcevAlgEquivQuotEquiv_refl :
    constMalcevAlgEquivQuotEquiv (Equiv.refl A) = Equiv.refl (ConstMalcevAlgEquivQuot A) := by
  ext q; refine Quotient.inductionOn q fun C ↦ ?_
  change constMalcevAlgEquivQuotEquiv (Equiv.refl A) (constMalcevAlgEquivQuotMk C) =
    constMalcevAlgEquivQuotMk C; simp

/-- `Clone.constMalcevAlgEquivQuotEquiv` respects composition of equivalences. -/
@[simp]
theorem constMalcevAlgEquivQuotEquiv_trans (e₁ : A ≃ B) (e₂ : B ≃ C_t) :
    constMalcevAlgEquivQuotEquiv (e₁.trans e₂) =
      (constMalcevAlgEquivQuotEquiv e₁).trans (constMalcevAlgEquivQuotEquiv e₂) := by
  ext q; refine Quotient.inductionOn q fun C ↦ ?_
  change constMalcevAlgEquivQuotEquiv (e₁.trans e₂) (constMalcevAlgEquivQuotMk C) =
    constMalcevAlgEquivQuotEquiv e₂ (constMalcevAlgEquivQuotEquiv e₁ (constMalcevAlgEquivQuotMk C))
  simp

end AlgebraicEquivalence

end Clone

namespace FirstOrder.Language

section StructureAlgGeom

open _root_.FirstOrder

variable (L : _root_.FirstOrder.Language.{v, w}) (A : Type u) [L.Structure A]

/-- A subset `B : Set (Fin n → A)` is an `n`-ary algebraic set of an `L`-structure `A` if `0 < n`
and `B` is the solution set of a system of `L`-term equations in `Fin n` variables. -/
@[expose]
def IsAlgSet (n : ℕ) (B : Set (Fin n → A)) : Prop :=
  0 < n ∧ ∃ E : Set (L.Term (Fin n) × L.Term (Fin n)),
    B = {x | ∀ p ∈ E, p.1.realize x = p.2.realize x}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsAlgSet`. -/
lemma isAlgSet_def (n : ℕ) (B : Set (Fin n → A)) :
    IsAlgSet L A n B = (0 < n ∧ ∃ E : Set (L.Term (Fin n) × L.Term (Fin n)),
      B = {x | ∀ p ∈ E, p.1.realize x = p.2.realize x}) := rfl

variable {L A}

/-- Characterization of `PaperLib.FirstOrder.Language.IsAlgSet`. -/
@[grind =]
lemma isAlgSet_iff {n : ℕ} {B : Set (Fin n → A)} :
    IsAlgSet L A n B ↔ 0 < n ∧ ∃ E : Set (L.Term (Fin n) × L.Term (Fin n)),
      B = {x | ∀ p ∈ E, p.1.realize x = p.2.realize x} := Iff.rfl

/-- Bridge theorem: `B` is algebraic over an `L`-structure `A` iff `B` is algebraic over
`termClone L A`. -/
@[simp]
theorem isAlgSet_iff_termClone {n : ℕ} {B : Set (Fin n → A)} :
    IsAlgSet L A n B ↔ (termClone L A).IsAlgSet n B := by
  rw [isAlgSet_iff, Clone.isAlgSet_iff]; constructor
  · rintro ⟨hn, E, rfl⟩
    let evalPair : L.Term (Fin n) × L.Term (Fin n) → ((Fin n → A) → A) × ((Fin n → A) → A) :=
      fun p ↦ (fun x ↦ p.1.realize x, fun x ↦ p.2.realize x)
    refine ⟨hn, evalPair '' E, ?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact ⟨mem_termClone_ops_iff.mpr ⟨hn, p.1, rfl⟩, mem_termClone_ops_iff.mpr ⟨hn, p.2, rfl⟩⟩
    · ext x
      exact ⟨by rintro hx _ ⟨p, hp, rfl⟩; exact hx p hp, fun hx p hp ↦ hx (evalPair p) ⟨p, hp, rfl⟩⟩
  · rintro ⟨hn, E', hE', rfl⟩
    refine ⟨hn, {p | ((fun x ↦ p.1.realize x), (fun x ↦ p.2.realize x)) ∈ E'}, ?_⟩
    ext x; simp only [mem_opSolSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun h p hp ↦ h _ hp, fun h q hq ↦ ?_⟩
    rcases mem_termClone_ops_iff.mp (hE' hq).1 with ⟨_, t₁, hq₁⟩
    rcases mem_termClone_ops_iff.mp (hE' hq).2 with ⟨_, t₂, hq₂⟩
    have hmem : ((fun y ↦ t₁.realize y), (fun y ↦ t₂.realize y)) ∈ E' := by rwa [← hq₁, ← hq₂]
    simpa [hq₁, hq₂] using h (t₁, t₂) hmem

variable (L A)

/-- The `n`-ary algebraic sets $\mathrm{Alg}_n\,\mathbf{A}$ of an `L`-structure `A`. -/
@[expose]
def algSets (n : ℕ) : Set (Set (Fin n → A)) := {B | IsAlgSet L A n B}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.algSets`. -/
lemma algSets_def (n : ℕ) : algSets L A n = {B | IsAlgSet L A n B} := rfl

/-- Membership characterization for `PaperLib.FirstOrder.Language.algSets`. -/
@[simp, grind =]
lemma mem_algSets_iff {n : ℕ} {B : Set (Fin n → A)} :
    B ∈ algSets L A n ↔ IsAlgSet L A n B := Iff.rfl

/-- The `n`-ary algebraic sets of `A` coincide with those of `termClone L A`. -/
theorem algSets_eq_termClone (n : ℕ) : algSets L A n = (termClone L A).algSets n := by
  ext B; simp

/-- The universal algebraic geometry $\mathrm{Alg}\,\mathbf{A}$ of an `L`-structure `A`. -/
@[expose]
def algGeom : Set (Σ n : ℕ, Set (Fin n → A)) := {p | IsAlgSet L A p.1 p.2}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.algGeom`. -/
lemma algGeom_def : algGeom L A = {p | IsAlgSet L A p.1 p.2} := rfl

/-- Membership characterization for `PaperLib.FirstOrder.Language.algGeom`. -/
@[simp, grind =]
lemma mem_algGeom_iff {p : Σ n : ℕ, Set (Fin n → A)} :
    p ∈ algGeom L A ↔ IsAlgSet L A p.1 p.2 := Iff.rfl

/-- The universal algebraic geometry of `A` coincides with that of `termClone L A`. -/
theorem algGeom_eq_termClone : algGeom L A = (termClone L A).algGeom := by ext p; simp

end StructureAlgGeom

end FirstOrder.Language

namespace Clone

section ConstAndMonotoneClones

/-- The clone $\mathcal{C}_{\mathrm{const}}$ generated by all unary constant operations on `A`. -/
@[expose]
def constClone (A : Type u) : Clone A :=
  closure fun n ↦ if n = 1 then {f | ∃ a : A, f = fun _ ↦ a} else ∅

/-- Definitional unfolding of `Clone.constClone`. -/
lemma constClone_def (A : Type u) :
    constClone A = closure fun n ↦ if n = 1 then {f | ∃ a : A, f = fun _ ↦ a} else ∅ := rfl

/-- `Clone.constClone A` is constantive. -/
theorem isConstantive_constClone (A : Type u) : (constClone A).IsConstantive :=
  isConstantive_iff.mpr fun a ↦
    subset_closure_ops _ Nat.one_pos (by simp only [↓reduceIte, Set.mem_ofPred_eq]; exact ⟨a, rfl⟩)

/-- `Clone.constClone A` is the least constantive clone on `A`. -/
theorem constClone_le_iff {A : Type u} {C : Clone A} :
    constClone A ≤ C ↔ C.IsConstantive := by
  rw [constClone_def, closure_le_iff, isConstantive_iff]
  refine ⟨fun h a ↦ h 1 Nat.one_pos (by simp only [↓reduceIte, Set.mem_ofPred_eq]; exact ⟨a, rfl⟩),
    fun h n _ f hf ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1; rcases (by simpa using hf : ∃ a : A, f = fun _ ↦ a) with ⟨a, rfl⟩; exact h a
  · simp [hn1] at hf

/-- The clone of positive-arity coordinatewise monotone operations on a preordered type `A`. -/
@[expose]
def monotoneClone (A : Type u) [Preorder A] : Clone A where
  ops n := {f | 0 < n ∧ Monotone f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, fun _ _ hxy ↦ hxy i⟩
  comp_mem hf hg := ⟨(hg ⟨0, hf.1⟩).1, fun _ _ hxy ↦ hf.2 fun i ↦ (hg i).2 hxy⟩

/-- Definitional unfolding of `Clone.monotoneClone`. -/
lemma monotoneClone_def (A : Type u) [Preorder A] (n : ℕ) :
    (monotoneClone A).ops n = {f | 0 < n ∧ Monotone f} := rfl

/-- Membership characterization for `Clone.monotoneClone`. -/
@[grind =]
lemma mem_monotoneClone_ops_iff {A : Type u} [Preorder A] {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (monotoneClone A).ops n ↔ 0 < n ∧ Monotone f := Iff.rfl

/-- `Clone.monotoneClone A` is constantive on every preordered carrier `A`. -/
theorem isConstantive_monotoneClone (A : Type u) [Preorder A] :
    (monotoneClone A).IsConstantive :=
  isConstantive_iff.mpr fun _ ↦ mem_monotoneClone_ops_iff.mpr ⟨Nat.one_pos, monotone_const⟩

end ConstAndMonotoneClones

section Benchmarks

/-- On any nonempty carrier `A`, `∅` is never an algebraic set of the projection clone `⊥`. -/
@[grind ←]
theorem not_isAlgSet_bot_empty {A : Type u} [Nonempty A] (n : ℕ) :
    ¬ (⊥ : Clone A).IsAlgSet n ∅ := by
  rintro ⟨_, E, hE, hsol⟩; rcases ‹Nonempty A› with ⟨a⟩
  have hmem : (fun _ : Fin n ↦ a) ∈ opSolSet E := fun p hp ↦ by
    rcases mem_bot_ops_iff.mp (hE hp).1 with ⟨i, hi⟩
    rcases mem_bot_ops_iff.mp (hE hp).2 with ⟨j, hj⟩
    rw [hi, hj]
  rw [← hsol] at hmem; exact Set.notMem_empty _ hmem

/-- On any nontrivial carrier `A`, `⊥` is not algebraically equivalent to any constantive clone. -/
theorem not_algEquiv_bot_of_isConstantive {A : Type u} [Nontrivial A] {C : Clone A}
    (hC : C.IsConstantive) : ¬ (⊥ : Clone A).AlgEquiv C := by
  intro heq
  have h1 : (⊥ : Clone A).algSets 1 = C.algSets 1 := (algEquiv_iff.mp heq) 1 Nat.one_pos
  have hempty : (∅ : Set (Fin 1 → A)) ∈ C.algSets 1 :=
    isAlgSet_empty_of_isConstantive hC Nat.one_pos
  rw [← h1, mem_algSets_iff] at hempty; exact not_isAlgSet_bot_empty 1 hempty

/-- On any nontrivial carrier `A`, `Clone.AlgEquivQuot A` is nontrivial (`[⊥] ≠ [⊤]`). -/
instance instNontrivialAlgEquivQuot {A : Type u} [Nontrivial A] : Nontrivial (AlgEquivQuot A) where
  exists_pair_ne := ⟨algEquivQuotMk ⊥, algEquivQuotMk ⊤, fun h ↦
    not_algEquiv_bot_of_isConstantive
      (isConstantive_iff.mpr fun _ ↦ mem_top_ops_iff.mpr Nat.one_pos)
      (algEquivQuotMk_eq_iff.mp h)⟩

/-- On `Bool`, `⊥` and `Clone.constClone Bool` are algebraically inequivalent. -/
theorem not_algEquiv_bot_constClone_bool : ¬ (⊥ : Clone Bool).AlgEquiv (constClone Bool) :=
  not_algEquiv_bot_of_isConstantive (isConstantive_constClone Bool)

/-- On `Bool`, `⊥` and `⊤` are algebraically inequivalent. -/
theorem not_algEquiv_bot_top_bool : ¬ (⊥ : Clone Bool).AlgEquiv (⊤ : Clone Bool) :=
  not_algEquiv_bot_of_isConstantive
    (isConstantive_iff.mpr fun _ ↦ mem_top_ops_iff.mpr Nat.one_pos)

/-- On `Bool`, `Clone.monotoneClone Bool` is distinct from `⊤` (negation is not monotone). -/
theorem monotoneClone_ne_top_bool : monotoneClone Bool ≠ (⊤ : Clone Bool) := by
  intro h
  have hnot : (fun x : Fin 1 → Bool ↦ !x 0) ∈ (monotoneClone Bool).ops 1 := by
    rw [h]; exact mem_top_ops_iff.mpr Nat.one_pos
  have hbad : (!false) ≤ (!true) :=
    (mem_monotoneClone_ops_iff.mp hnot).2 fun _ ↦ Bool.false_le true
  revert hbad; decide

private lemma bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b with
  | false => exact absurd h (by decide)
  | true => rfl

private lemma bool_and_mono {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ && b₁) ≤ (a₂ && b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> revert ha hb <;> decide

/-- Every subset `B : Set (Fin n → Bool)` (`0 < n`) is algebraic in `Clone.monotoneClone Bool`. -/
theorem isAlgSet_monotoneClone_bool {n : ℕ} (hn : 0 < n) (B : Set (Fin n → Bool)) :
    (monotoneClone Bool).IsAlgSet n B := by
  rw [isAlgSet_iff_forall_notMem hn]; intro a ha
  let f : (Fin n → Bool) → Bool := fun x ↦ decide (∀ i, a i = true → x i = true)
  let q : (Fin n → Bool) → Bool := fun x ↦ decide (∃ j, a j = false ∧ x j = true)
  let g : (Fin n → Bool) → Bool := fun x ↦ f x && q x
  have hf_mono : Monotone f := fun x y hxy ↦ by
    by_cases hfx : f x = true
    · have hall : ∀ i, a i = true → x i = true := of_decide_eq_true hfx
      have hfy : f y = true := decide_eq_true_iff.mpr fun i hai ↦
        bool_eq_true_of_true_le ((hall i hai) ▸ hxy i)
      rw [hfx, hfy]
    · simp [Bool.eq_false_iff.mpr hfx]
  have hq_mono : Monotone q := fun x y hxy ↦ by
    by_cases hqx : q x = true
    · rcases of_decide_eq_true hqx with ⟨j, haj, hxj⟩
      have hqy : q y = true := decide_eq_true_iff.mpr
        ⟨j, haj, bool_eq_true_of_true_le (hxj ▸ hxy j)⟩
      rw [hqx, hqy]
    · simp [Bool.eq_false_iff.mpr hqx]
  have hg_mono : Monotone g := fun _ _ hxy ↦ bool_and_mono (hf_mono hxy) (hq_mono hxy)
  refine ⟨f, mem_monotoneClone_ops_iff.mpr ⟨hn, hf_mono⟩,
    g, mem_monotoneClone_ops_iff.mpr ⟨hn, hg_mono⟩, fun x hx ↦ ?_, ?_⟩
  · have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    by_cases hfx : f x = true
    · have hall : ∀ i, a i = true → x i = true := of_decide_eq_true hfx
      have hex : ∃ j, a j = false ∧ x j = true := by
        by_contra hno; apply hxa; ext j
        cases haj : a j with
        | false =>
          cases hxj : x j with
          | false => rfl
          | true => exact False.elim (hno ⟨j, haj, hxj⟩)
        | true => exact hall j haj
      have hqx : q x = true := decide_eq_true_iff.mpr hex
      simp [g, hfx, hqx]
    · simp [g, Bool.eq_false_iff.mpr hfx]
  · have hfa : f a = true := decide_eq_true_iff.mpr fun _ h ↦ h
    have hqa : q a = false := decide_eq_false_iff_not.mpr fun ⟨j, h0, h1⟩ ↦ by simp [h0] at h1
    simp [g, hfa, hqa]

/-- On `Bool`, the monotone clone is algebraically equivalent to the full clone `⊤`. -/
theorem monotoneClone_algEquiv_top_bool :
    (monotoneClone Bool).AlgEquiv (⊤ : Clone Bool) := by
  rw [algEquiv_iff]; intro n hn; ext B; simp only [mem_algSets_iff]
  exact ⟨fun h ↦ h.mono le_top, fun _ ↦ isAlgSet_monotoneClone_bool hn B⟩

/-- There exist two distinct clones on `Bool` that are algebraically equivalent. -/
theorem exists_ne_and_algEquiv_bool :
    ∃ C₁ C₂ : Clone Bool, C₁ ≠ C₂ ∧ C₁.AlgEquiv C₂ :=
  ⟨monotoneClone Bool, ⊤, monotoneClone_ne_top_bool, monotoneClone_algEquiv_top_bool⟩

end Benchmarks

end Clone

end PaperLib

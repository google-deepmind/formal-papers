module

public import PaperLib.Order.Pseudocomplemented.PriestleyDuality
public import PaperLib.Order.Pseudocomplemented.SplittingQuasiIdentity

import Mathlib.Data.Finset.Card

/-!
# Explicit Spectrum of `LeeAlgebra n` and Splitting Quasi-Identity Duality

The $(n + 1)$-element dual poset `ComplPseudocomplementedLattice.LeePoset n`
($\mathbf{1} \oplus \overline{\mathbf{n}}$) of `ComplPseudocomplementedLattice.LeeAlgebra n`, the
explicit order isomorphism `ComplPseudocomplementedLattice.LeeAlgebra.spectrumOrderIso n`, the
$p$-algebra isomorphism `ComplPseudocomplementedLattice.LeeAlgebra.dualLeePosetEquiv n`, and
Kowalski–Słomczyńska Lemma 2.3
(`FirstOrder.Language.holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism`).

## Main declarations

- `ComplPseudocomplementedLattice.LeePoset`, `ComplPseudocomplementedLattice.LeePoset.instLE`,
  `ComplPseudocomplementedLattice.LeePoset.instDecidableLE`,
  `ComplPseudocomplementedLattice.LeePoset.instPartialOrder`,
  `ComplPseudocomplementedLattice.LeePoset.instFintype`,
  `ComplPseudocomplementedLattice.LeePoset.card_leePoset`,
  `ComplPseudocomplementedLattice.LeePoset.isMax_atom`,
  `ComplPseudocomplementedLattice.LeePoset.not_isMax_bot`,
  `ComplPseudocomplementedLattice.LeePoset.maxAbove_atom`,
  `ComplPseudocomplementedLattice.LeePoset.maxAbove_bot`,
  `ComplPseudocomplementedLattice.LeePoset.card_maxAboveFinset_leePoset`
- `ComplPseudocomplementedLattice.LeeAlgebra.primeOfLeePoset`,
  `ComplPseudocomplementedLattice.LeeAlgebra.spectrumOrderIso`,
  `ComplPseudocomplementedLattice.LeeAlgebra.dualLeePosetEquiv`,
  `FirstOrder.Language.holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open FirstOrder.Language
open scoped ComplPseudocomplementedLattice

/-! ### Explicit Spectrum of `LeeAlgebra n` and Splitting Quasi-Identity Duality -/

namespace ComplPseudocomplementedLattice

/-- The $(n + 1)$-element poset $\mathbf{1} \oplus \overline{\mathbf{n}}$ dual to `LeeAlgebra n`,
consisting of a least element `bot` strictly below an $n$-element antichain
`atom i` (`i : Fin n`). -/
inductive LeePoset (n : ℕ) : Type
  | bot : LeePoset n
  | atom : Fin n → LeePoset n
  deriving DecidableEq

namespace LeePoset

/-- Partial order relation `≤` on `LeePoset n`. -/
def le {n : ℕ} : LeePoset n → LeePoset n → Prop
  | .bot, _ => True
  | .atom _, .bot => False
  | .atom i, .atom j => i = j

instance instLE (n : ℕ) : LE (LeePoset n) where
  le := le

instance instDecidableLE (n : ℕ) : DecidableRel (· ≤ · : LeePoset n → LeePoset n → Prop)
  | .bot, _ => isTrue trivial
  | .atom _, .bot => isFalse False.elim
  | .atom i, .atom j => inferInstanceAs (Decidable (i = j))

@[simp]
theorem bot_le {n : ℕ} (w : LeePoset n) : LeePoset.bot ≤ w :=
  trivial

@[simp]
theorem not_atom_le_bot {n : ℕ} (i : Fin n) : ¬ (LeePoset.atom i ≤ LeePoset.bot) :=
  False.elim

@[simp]
theorem atom_le_atom_iff {n : ℕ} {i j : Fin n} :
    LeePoset.atom i ≤ LeePoset.atom j ↔ i = j :=
  Iff.rfl

instance instPartialOrder (n : ℕ) : PartialOrder (LeePoset n) where
  le_refl w := by cases w <;> simp
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

instance instInhabited (n : ℕ) : Inhabited (LeePoset n) :=
  ⟨.bot⟩

/-- Equivalence `LeePoset n ≃ Option (Fin n)`. -/
def equivOptionFin (n : ℕ) : LeePoset n ≃ Option (Fin n) where
  toFun
    | .bot => none
    | .atom i => some i
  invFun
    | none => .bot
    | some i => .atom i
  left_inv w := by cases w <;> rfl
  right_inv o := by cases o <;> rfl

instance instFintype (n : ℕ) : Fintype (LeePoset n) :=
  Fintype.ofEquiv (Option (Fin n)) (equivOptionFin n).symm

/-- Cardinality of `LeePoset n` is `n + 1`. -/
@[simp]
theorem card_leePoset (n : ℕ) : Fintype.card (LeePoset n) = n + 1 := by
  rw [Fintype.card_congr (equivOptionFin n), Fintype.card_option, Fintype.card_fin]

theorem atom_injective (n : ℕ) : Function.Injective (LeePoset.atom (n := n)) :=
  fun _ _ h ↦ LeePoset.atom.inj h

/-- Every atom `LeePoset.atom i` is maximal in `LeePoset n`. -/
theorem isMax_atom {n : ℕ} (i : Fin n) : IsMax (LeePoset.atom i) := by
  intro y hy
  cases y with
  | bot => exact False.elim hy
  | atom j => obtain rfl : i = j := hy; exact le_rfl

/-- For `n ≥ 1`, `LeePoset.bot` is not maximal in `LeePoset n`. -/
theorem not_isMax_bot {n : ℕ} (hn : 1 ≤ n) : ¬ IsMax (LeePoset.bot : LeePoset n) :=
  fun hmax ↦ not_atom_le_bot ⟨0, hn⟩ (hmax (bot_le (LeePoset.atom ⟨0, hn⟩)))

/-- For every atom `LeePoset.atom i`, `Order.maxAbove (LeePoset.atom i)` is `{LeePoset.atom i}`. -/
@[simp]
theorem maxAbove_atom {n : ℕ} (i : Fin n) :
    Order.maxAbove (LeePoset.atom i) = {LeePoset.atom i} :=
  Order.maxAbove_eq_singleton (isMax_atom i)

/-- For `n ≥ 1`, `Order.maxAbove (LeePoset.bot : LeePoset n)` is `Set.range LeePoset.atom`. -/
theorem maxAbove_bot {n : ℕ} (hn : 1 ≤ n) :
    Order.maxAbove (LeePoset.bot : LeePoset n) = Set.range LeePoset.atom := by
  ext w
  simp only [Order.mem_maxAbove_iff, bot_le, true_and, Set.mem_range]
  cases w with
  | bot =>
    refine ⟨fun h ↦ absurd h (not_isMax_bot hn), ?_⟩
    rintro ⟨i, h⟩
    cases h
  | atom i =>
    exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ isMax_atom i⟩

/-- Every element `w : LeePoset n` has either `1` or `n` maximal majorants. -/
theorem card_maxAboveFinset_leePoset (n : ℕ) (w : LeePoset n) :
    (Order.maxAboveFinset w).card = 1 ∨ (Order.maxAboveFinset w).card = n := by
  cases w with
  | atom i =>
    left
    have hset : (Order.maxAboveFinset (LeePoset.atom i) : Set (LeePoset n)) =
        ({LeePoset.atom i} : Finset (LeePoset n)) := by
      rw [Order.coe_maxAboveFinset, maxAbove_atom, Finset.coe_singleton]
    rw [Finset.coe_inj.mp hset, Finset.card_singleton]
  | bot =>
    by_cases hn : n = 0
    · subst hn
      left
      have hmax : IsMax (LeePoset.bot : LeePoset 0) := by
        intro y _
        cases y with
        | bot => exact le_rfl
        | atom i => exact Fin.elim0 i
      have hset : (Order.maxAboveFinset (LeePoset.bot : LeePoset 0) : Set (LeePoset 0)) =
          ({LeePoset.bot} : Finset (LeePoset 0)) := by
        rw [Order.coe_maxAboveFinset, Order.maxAbove_eq_singleton hmax, Finset.coe_singleton]
      rw [Finset.coe_inj.mp hset, Finset.card_singleton]
    · right
      have hset : (Order.maxAboveFinset (LeePoset.bot : LeePoset n) : Set (LeePoset n)) =
          (Finset.univ.image LeePoset.atom : Finset (LeePoset n)) := by
        rw [Order.coe_maxAboveFinset, maxAbove_bot (Nat.pos_of_ne_zero hn), Finset.coe_image,
          Finset.coe_univ, Set.image_univ]
      rw [Finset.coe_inj.mp hset, Finset.card_image_of_injective _ (atom_injective n),
        Finset.card_fin]

end LeePoset

namespace LeeAlgebra

/-- Prime filter of `LeeAlgebra n` associated to an element of `LeePoset n`. -/
def primeOfLeePoset {n : ℕ} : LeePoset n → PrimeFilterSpectrum (LeeAlgebra n)
  | .bot =>
    let F : Order.PFilter (LeeAlgebra n) :=
      { dual :=
          { carrier := {x : (LeeAlgebra n)ᵒᵈ | OrderDual.ofDual x = ⊤}
            lower' := fun {_ _} hxy hx ↦ top_unique (hx ▸ hxy)
            nonempty' := ⟨OrderDual.toDual ⊤, rfl⟩
            directed' := fun _ hx _ hy ↦ ⟨OrderDual.toDual ⊤, rfl, hx ▸ le_rfl, hy ▸ le_rfl⟩ } }
    { toPFilter := F
      isPrime :=
        { compl_ideal :=
            { IsLowerSet := fun {_ _} hxy hy hx ↦ hy (top_unique (hx ▸ hxy))
              Nonempty := ⟨⊥, LeeAlgebra.ofFinset_ne_top ∅⟩
              Directed := fun x hx y hy ↦ by
                refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
                induction x using LeeAlgebra.recTopCoe with
                | top => exact absurd rfl hx
                | coe s =>
                  induction y using LeeAlgebra.recTopCoe with
                  | top => exact absurd rfl hy
                  | coe t =>
                    rw [← LeeAlgebra.ofFinset_sup]
                    exact LeeAlgebra.ofFinset_ne_top (s ∪ t) } } }
  | .atom i =>
    let F : Order.PFilter (LeeAlgebra n) :=
      { dual :=
          { carrier :=
              {x : (LeeAlgebra n)ᵒᵈ | LeeAlgebra.ofFinset (n := n) {i} ≤ OrderDual.ofDual x}
            lower' := fun {_ _} hxy hx ↦ hx.trans (OrderDual.ofDual_le_ofDual.mpr hxy)
            nonempty' := ⟨OrderDual.toDual ⊤, (le_top : LeeAlgebra.ofFinset (n := n) {i} ≤ ⊤)⟩
            directed' := fun x hx y hy ↦
              ⟨OrderDual.toDual (OrderDual.ofDual x ⊓ OrderDual.ofDual y),
                (le_inf hx hy :
                  LeeAlgebra.ofFinset (n := n) {i} ≤ OrderDual.ofDual x ⊓ OrderDual.ofDual y),
                (inf_le_left : OrderDual.ofDual x ⊓ OrderDual.ofDual y ≤ OrderDual.ofDual x),
                (inf_le_right : OrderDual.ofDual x ⊓ OrderDual.ofDual y ≤ OrderDual.ofDual y)⟩ } }
    { toPFilter := F
      isPrime :=
        { compl_ideal :=
            { IsLowerSet := fun {_ _} hxy hy hx ↦ hy (hx.trans hxy)
              Nonempty := ⟨⊥, fun h ↦ by
                change LeeAlgebra.ofFinset (n := n) {i} ≤ ⊥ at h
                rw [← LeeAlgebra.ofFinset_empty, LeeAlgebra.ofFinset_le_ofFinset,
                  Finset.singleton_subset_iff] at h
                exact Finset.notMem_empty i h⟩
              Directed := fun x hx y hy ↦ by
                refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
                induction x using LeeAlgebra.recTopCoe with
                | top => exact absurd (le_top : LeeAlgebra.ofFinset (n := n) {i} ≤ ⊤) hx
                | coe s =>
                  induction y using LeeAlgebra.recTopCoe with
                  | top => exact absurd (le_top : LeeAlgebra.ofFinset (n := n) {i} ≤ ⊤) hy
                  | coe t =>
                    change ¬ LeeAlgebra.ofFinset (n := n) {i} ≤
                      LeeAlgebra.ofFinset s ⊔ LeeAlgebra.ofFinset t
                    rw [← LeeAlgebra.ofFinset_sup, LeeAlgebra.ofFinset_le_ofFinset,
                      Finset.singleton_subset_iff, Finset.mem_union]
                    change ¬ LeeAlgebra.ofFinset (n := n) {i} ≤ LeeAlgebra.ofFinset s at hx
                    change ¬ LeeAlgebra.ofFinset (n := n) {i} ≤ LeeAlgebra.ofFinset t at hy
                    rw [LeeAlgebra.ofFinset_le_ofFinset, Finset.singleton_subset_iff] at hx hy
                    exact fun h ↦ h.elim hx hy } } }

@[simp]
theorem mem_primeOfLeePoset_bot {n : ℕ} {x : LeeAlgebra n} :
    x ∈ primeOfLeePoset LeePoset.bot ↔ x = ⊤ :=
  Iff.rfl

@[simp]
theorem mem_primeOfLeePoset_atom {n : ℕ} {i : Fin n} {x : LeeAlgebra n} :
    x ∈ primeOfLeePoset (LeePoset.atom i) ↔ LeeAlgebra.ofFinset {i} ≤ x :=
  Iff.rfl

/-- Any prime filter of `LeeAlgebra n` containing `ofFinset Finset.univ` contains `ofFinset {i}`
for some `i : Fin n`. -/
theorem exists_atom_mem_of_univ_mem {n : ℕ} (P : PrimeFilterSpectrum (LeeAlgebra n))
    (h : LeeAlgebra.ofFinset (Finset.univ : Finset (Fin n)) ∈ P) :
    ∃ i : Fin n, LeeAlgebra.ofFinset {i} ∈ P := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin n)).sup fun i : Fin n ↦ ({i} : Finset (Fin n)) := by
    ext i
    simp
  rw [huniv, LeeAlgebra.ofFinset_finsetSup, PrimeFilterSpectrum.finsetSup_mem_iff] at h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, hi⟩

/-- Explicit order isomorphism `PrimeFilterSpectrum (LeeAlgebra n) ≃o LeePoset n`. -/
noncomputable def spectrumOrderIso (n : ℕ) : PrimeFilterSpectrum (LeeAlgebra n) ≃o LeePoset n := by
  classical
  let toPoset : PrimeFilterSpectrum (LeeAlgebra n) → LeePoset n := fun P ↦
    if h : LeeAlgebra.ofFinset (Finset.univ : Finset (Fin n)) ∈ P then
      LeePoset.atom (Classical.choose (exists_atom_mem_of_univ_mem P h))
    else LeePoset.bot
  have hleft : ∀ w : LeePoset n, toPoset (primeOfLeePoset w) = w := by
    intro w
    cases w with
    | bot =>
      dsimp only [toPoset]
      split_ifs with h
      · rw [mem_primeOfLeePoset_bot] at h
        exact absurd h (LeeAlgebra.ofFinset_ne_top _)
      · rfl
    | atom j =>
      have hj : LeeAlgebra.ofFinset (Finset.univ : Finset (Fin n)) ∈
          primeOfLeePoset (LeePoset.atom j) :=
        mem_primeOfLeePoset_atom.mpr (LeeAlgebra.ofFinset_le_ofFinset.mpr (Finset.subset_univ {j}))
      dsimp only [toPoset]
      split_ifs
      have hi := Classical.choose_spec (exists_atom_mem_of_univ_mem
        (primeOfLeePoset (LeePoset.atom j)) hj)
      rw [mem_primeOfLeePoset_atom, LeeAlgebra.ofFinset_le_ofFinset,
        Finset.singleton_subset_iff, Finset.mem_singleton] at hi
      exact congrArg LeePoset.atom hi.symm
  have hright : ∀ P : PrimeFilterSpectrum (LeeAlgebra n), primeOfLeePoset (toPoset P) = P := by
    intro P
    dsimp only [toPoset]
    split_ifs with h
    · set i := Classical.choose (exists_atom_mem_of_univ_mem P h)
      have hi : LeeAlgebra.ofFinset {i} ∈ P :=
        Classical.choose_spec (exists_atom_mem_of_univ_mem P h)
      ext x
      induction x using LeeAlgebra.recTopCoe with
      | top =>
        simp
      | coe s =>
        rw [mem_primeOfLeePoset_atom, LeeAlgebra.ofFinset_le_ofFinset, Finset.singleton_subset_iff]
        refine ⟨fun his ↦ P.mem_of_le (LeeAlgebra.ofFinset_le_ofFinset.mpr
          (Finset.singleton_subset_iff.mpr his)) hi, fun hsP ↦ ?_⟩
        by_contra his
        have hbot : LeeAlgebra.ofFinset {i} ⊓ LeeAlgebra.ofFinset s ∈ P := P.inf_mem hi hsP
        rw [← LeeAlgebra.ofFinset_inf, Finset.disjoint_iff_inter_eq_empty.mp
          (Finset.disjoint_singleton_left.mpr his), LeeAlgebra.ofFinset_empty] at hbot
        exact P.bot_notMem hbot
    · ext x
      induction x using LeeAlgebra.recTopCoe with
      | top =>
        simp
      | coe s =>
        rw [mem_primeOfLeePoset_bot]
        refine ⟨fun hs ↦ absurd hs (LeeAlgebra.ofFinset_ne_top s), fun hsP ↦ ?_⟩
        exact absurd (P.mem_of_le (LeeAlgebra.ofFinset_le_ofFinset.mpr (Finset.subset_univ s))
          hsP) h
  have hrel : ∀ w₁ w₂ : LeePoset n, primeOfLeePoset w₁ ≤ primeOfLeePoset w₂ ↔ w₁ ≤ w₂ := by
    intro w₁ w₂
    cases w₁ with
    | bot =>
      cases w₂ with
      | bot => simp
      | atom j =>
        simp only [LeePoset.bot_le, iff_true]
        intro x hx
        rw [mem_primeOfLeePoset_bot] at hx
        subst hx
        exact mem_primeOfLeePoset_atom.mpr le_top
    | atom i =>
      cases w₂ with
      | bot =>
        simp only [LeePoset.not_atom_le_bot, iff_false]
        intro hle
        have htop : LeeAlgebra.ofFinset {i} ∈ primeOfLeePoset (LeePoset.bot : LeePoset n) :=
          hle (mem_primeOfLeePoset_atom.mpr le_rfl)
        rw [mem_primeOfLeePoset_bot] at htop
        exact LeeAlgebra.ofFinset_ne_top {i} htop
      | atom j =>
        simp only [LeePoset.atom_le_atom_iff]
        refine ⟨fun hle ↦ ?_, fun hij ↦ hij ▸ le_rfl⟩
        have hmem : LeeAlgebra.ofFinset {i} ∈ primeOfLeePoset (LeePoset.atom j) :=
          hle (mem_primeOfLeePoset_atom.mpr le_rfl)
        rw [mem_primeOfLeePoset_atom, LeeAlgebra.ofFinset_le_ofFinset,
          Finset.singleton_subset_iff, Finset.mem_singleton] at hmem
        exact hmem.symm
  exact
    { toEquiv :=
        { toFun := toPoset
          invFun := primeOfLeePoset
          left_inv := hright
          right_inv := hleft }
      map_rel_iff' := fun {P Q} ↦ by
        change toPoset P ≤ toPoset Q ↔ P ≤ Q
        conv_rhs => rw [← hright P, ← hright Q]
        exact (hrel (toPoset P) (toPoset Q)).symm }

/-- Explicit $p$-algebra isomorphism `LeeAlgebra n ≃ₚ (UpperSet (LeePoset n))ᵒᵈ`. -/
noncomputable def dualLeePosetEquiv (n : ℕ) : LeeAlgebra n ≃ₚ (UpperSet (LeePoset n))ᵒᵈ :=
  (PrimeFilterSpectrum.evalEquiv (LeeAlgebra n)).trans
    (PAlgEquiv.ofOrderIso (OrderIso.dual (UpperSet.map (spectrumOrderIso n))))

end LeeAlgebra

end ComplPseudocomplementedLattice

namespace FirstOrder.Language

open ComplPseudocomplementedLattice (LeeAlgebra LeePoset PAlgHom PPMorphism)

/-- **Kowalski–Słomczyńska Lemma 2.3**: for any finite partial order `X` and `n ≥ 1`, the dual
$p$-algebra `(UpperSet X)ᵒᵈ` models `splittingQuasiIdentity n` if and only if there is no
surjective `PPMorphism` from `X` onto `LeePoset n`. -/
theorem holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism
    {X : Type*} [PartialOrder X] [Finite X] {n : ℕ} (hn : 1 ≤ n) :
    (splittingQuasiIdentity n).Holds (UpperSet X)ᵒᵈ ↔
      ¬ ∃ f : X →ₚₚ LeePoset n, Function.Surjective f := by
  classical
  have hemb := not_holds_splittingQuasiIdentity_iff_exists_embedding hn (UpperSet X)ᵒᵈ
  dsimp only at hemb
  rw [← not_iff_not, not_not, hemb]
  refine ⟨?_, ?_⟩
  · rintro ⟨emb⟩
    let emb' : FirstOrder.Language.Embedding pAlgLanguage
        (UpperSet (LeePoset n))ᵒᵈ (UpperSet X)ᵒᵈ :=
      emb.comp (LeeAlgebra.dualLeePosetEquiv n).symm.toLanguageEquiv.toEmbedding
    let φ : PAlgHom (UpperSet (LeePoset n))ᵒᵈ (UpperSet X)ᵒᵈ :=
      PAlgHom.ofLanguageHom emb'.toHom
    exact PPMorphism.exists_surjective_of_injective_dualHom φ emb'.injective
  · rintro ⟨f, hf⟩
    let emb' : FirstOrder.Language.Embedding pAlgLanguage
        (UpperSet (LeePoset n))ᵒᵈ (UpperSet X)ᵒᵈ :=
      (PPMorphism.dualHom f).toLanguageEmbedding (PPMorphism.dualHom_injective_of_surjective hf)
    exact ⟨emb'.comp (LeeAlgebra.dualLeePosetEquiv n).toLanguageEquiv.toEmbedding⟩

end FirstOrder.Language

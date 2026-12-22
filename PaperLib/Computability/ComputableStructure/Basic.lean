module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Substructures
public import TauCeti.Computability.SingleOracle.Code

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Computable First-Order Structures, Computable Copies, Coded Maps, and Uniform Families

Foundational layer of computable structure theory over computable first-order languages
`L : Language.{0, 0}` (`[ComputableLanguage L]`):

1. **Coded atomic diagrams and computable structures**: pairing codes `eqAtomCode`, `relAtomCode`,
   `funAtomCode`; the atomic diagram `atomicDiagramOn L ι` along `ι : M ↪ ℕ`; `IsComputableOn L ι`
   and `IsComputableStructure L M`; uniform computability characterizations; and computable
   isomorphism transport.
2. **Coded map and isomorphism degrees**: `codedMapFun ι_M ι_N f : ℕ → ℕ`,
   `codedMapDeg ι_M ι_N f : TuringDegree`, totality, `ℕ`-specialization, inversion symmetry,
   composition bounds, `ComputableIn` characterization, and `isoDeg` / `ComputableCopy.isoDeg`.
3. **Computable copies and countability**: `ComputableCopy L` (computable `L`-structures on
   computable subsets `carrier : Set ℕ`), canonical lifting `ComputableCopy.ofPrimcodable`,
   extensionality, countability of `ComputableCopy L` and `IsomorphicCopies L M`.
4. **Uniformly computable families**: `IsUniformlyComputableFamily`,
   `IsUniformlyComputableFamilyOn`, $s$-$m$-$n$ code characterizations, `indexedSumLanguage`, and
   `ComputableLanguageFamily`.

## Main declarations

- `FirstOrder.Language.eqAtomCode`, `FirstOrder.Language.relAtomCode`,
  `FirstOrder.Language.funAtomCode`, `FirstOrder.Language.atomicDiagramOn`,
  `FirstOrder.Language.IsComputableOn`, `FirstOrder.Language.atomicDiagram`,
  `FirstOrder.Language.IsComputableStructure`.
- `FirstOrder.Language.codedMapFun`, `FirstOrder.Language.codedMapDeg`,
  `FirstOrder.Language.codedMapDeg_isTotal`, `FirstOrder.Language.codedMapDeg_refl_nat`,
  `FirstOrder.Language.codedMapDeg_symm`, `FirstOrder.Language.codedMapDeg_comp_le`,
  `FirstOrder.Language.isoDeg`, `FirstOrder.Language.ComputableCopy.isoDeg`.
- `FirstOrder.Language.ComputableCopy`, `FirstOrder.Language.ComputableCopy.ofIsComputableOn`,
  `FirstOrder.Language.ComputableCopy.ofPrimcodable`,
  `FirstOrder.Language.ComputableCopy.instCountable`,
  `FirstOrder.Language.IsomorphicCopies`.
- `FirstOrder.Language.IsUniformlyComputableFamily`,
  `FirstOrder.Language.IsUniformlyComputableFamilyOn`,
  `FirstOrder.Language.isUniformlyComputableFamilyOn_iff_exists_code`,
  `FirstOrder.Language.indexedSumLanguage`, `FirstOrder.Language.ComputableLanguageFamily`.
-/

@[expose] public section

open scoped Computability
open Encodable Denumerable

namespace FirstOrder.Language

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computablePred_if {α : Type*} [Primcodable α] {c p q : α → Prop} [DecidablePred c]
    (hc : ComputablePred c) (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ if c a then p a else q a := by
  classical
  exact (computablePred_or (computablePred_and hc hp) (computablePred_and hc.not hq)).of_eq
    fun a ↦ by by_cases h : c a <;> simp [h]

/-! ### 1. Atom Codes and Coded Atomic Diagrams -/

section AtomCodes

/-- Pairing code `(0, a, b)` for an equality atom `x_a = x_b`. -/
def eqAtomCode (a b : ℕ) : ℕ := Nat.pair 0 (Nat.pair a b)

theorem eqAtomCode_def (a b : ℕ) : eqAtomCode a b = Nat.pair 0 (Nat.pair a b) := rfl

/-- Pairing code `(1, n, rCode, args)` for a relation atom `R(x_{a_0}, ..., x_{a_{n-1}})`. -/
def relAtomCode (n rCode : ℕ) (args : List ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair n (Nat.pair rCode (Encodable.encode args)))

theorem relAtomCode_def (n rCode : ℕ) (args : List ℕ) :
    relAtomCode n rCode args =
      Nat.pair 1 (Nat.pair n (Nat.pair rCode (Encodable.encode args))) := rfl

/-- Pairing code `(2, n, fCode, args, b)` for a function-graph atom
`f(x_{a_0}, ..., x_{a_{n-1}}) = x_b`. -/
def funAtomCode (n fCode : ℕ) (args : List ℕ) (b : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair n (Nat.pair fCode (Nat.pair (Encodable.encode args) b)))

theorem funAtomCode_def (n fCode : ℕ) (args : List ℕ) (b : ℕ) :
    funAtomCode n fCode args b =
      Nat.pair 2 (Nat.pair n (Nat.pair fCode (Nat.pair (Encodable.encode args) b))) := rfl

theorem eqAtomCode_injective : ∀ ⦃a₁ b₁ a₂ b₂ : ℕ⦄,
    eqAtomCode a₁ b₁ = eqAtomCode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁ b₁ a₂ b₂ h
  simp only [eqAtomCode_def, Nat.pair_eq_pair] at h
  exact h.2

@[simp, grind =]
theorem eqAtomCode_inj {a₁ b₁ a₂ b₂ : ℕ} :
    eqAtomCode a₁ b₁ = eqAtomCode a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ eqAtomCode_injective h, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem relAtomCode_injective {n₁ r₁ l₁ n₂ r₂ l₂}
    (h : relAtomCode n₁ r₁ l₁ = relAtomCode n₂ r₂ l₂) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ l₁ = l₂ := by
  simp only [relAtomCode_def, Nat.pair_eq_pair] at h
  rcases h with ⟨_, hn, hr, hl⟩
  exact ⟨hn, hr, Encodable.encode_injective hl⟩

@[simp, grind =]
theorem relAtomCode_inj {n₁ r₁ l₁ n₂ r₂ l₂} :
    relAtomCode n₁ r₁ l₁ = relAtomCode n₂ r₂ l₂ ↔ n₁ = n₂ ∧ r₁ = r₂ ∧ l₁ = l₂ :=
  ⟨relAtomCode_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

theorem funAtomCode_injective {n₁ f₁ l₁ b₁ n₂ f₂ l₂ b₂}
    (h : funAtomCode n₁ f₁ l₁ b₁ = funAtomCode n₂ f₂ l₂ b₂) :
    n₁ = n₂ ∧ f₁ = f₂ ∧ l₁ = l₂ ∧ b₁ = b₂ := by
  simp only [funAtomCode_def, Nat.pair_eq_pair] at h
  rcases h with ⟨_, hn, hf, hl, hb⟩
  exact ⟨hn, hf, Encodable.encode_injective hl, hb⟩

@[simp, grind =]
theorem funAtomCode_inj {n₁ f₁ l₁ b₁ n₂ f₂ l₂ b₂} :
    funAtomCode n₁ f₁ l₁ b₁ = funAtomCode n₂ f₂ l₂ b₂ ↔
      n₁ = n₂ ∧ f₁ = f₂ ∧ l₁ = l₂ ∧ b₁ = b₂ :=
  ⟨funAtomCode_injective, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp] theorem eqAtomCode_ne_relAtomCode (a b n r l) :
    eqAtomCode a b ≠ relAtomCode n r l := by simp [eqAtomCode_def, relAtomCode_def]

@[simp] theorem eqAtomCode_ne_funAtomCode (a b n f l c) :
    eqAtomCode a b ≠ funAtomCode n f l c := by simp [eqAtomCode_def, funAtomCode_def]

@[simp] theorem relAtomCode_ne_funAtomCode (n₁ r l₁ n₂ f l₂ b) :
    relAtomCode n₁ r l₁ ≠ funAtomCode n₂ f l₂ b := by simp [relAtomCode_def, funAtomCode_def]

theorem primrec₂_eqAtomCode : Primrec₂ eqAtomCode :=
  (Primrec₂.natPair.comp (Primrec.const 0) Primrec₂.natPair).to₂

theorem primrec_relAtomCode : Primrec fun p : ℕ × ℕ × List ℕ ↦ relAtomCode p.1 p.2.1 p.2.2 :=
  Primrec₂.natPair.comp (Primrec.const 1) <| Primrec₂.natPair.comp Primrec.fst <|
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))

theorem primrec_funAtomCode :
    Primrec fun p : ℕ × ℕ × List ℕ × ℕ ↦ funAtomCode p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec₂.natPair.comp (Primrec.const 2) <| Primrec₂.natPair.comp Primrec.fst <|
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) <| Primrec₂.natPair.comp
      (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

end AtomCodes

section AtomicDiagram

/-- Coded atomic diagram of an `L`-structure `M` relative to an injection `ι : M ↪ ℕ`, encoding
equality atoms `(0, a, b)`, relation atoms `(1, n, rCode, args)`, and function graph atoms
`(2, n, fCode, args, b)`. -/
def atomicDiagramOn (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] : Set ℕ :=
  {c : ℕ |
    (∃ x y : M, x = y ∧ c = eqAtomCode (ι x) (ι y)) ∨
    (∃ (n : ℕ) (r : L.Relations n) (xs : Fin n → M),
      Structure.RelMap r xs ∧
      c = relAtomCode n (ComputableLanguage.encodeRel r) (List.ofFn fun i ↦ ι (xs i))) ∨
    (∃ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
      c = funAtomCode n (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ ι (xs i)) (ι (Structure.funMap f xs)))}

theorem atomicDiagramOn_def (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    atomicDiagramOn L ι =
      {c : ℕ |
        (∃ x y : M, x = y ∧ c = eqAtomCode (ι x) (ι y)) ∨
        (∃ (n : ℕ) (r : L.Relations n) (xs : Fin n → M),
          Structure.RelMap r xs ∧
          c = relAtomCode n (ComputableLanguage.encodeRel r) (List.ofFn fun i ↦ ι (xs i))) ∨
        (∃ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          c = funAtomCode n (ComputableLanguage.encodeFunc f)
            (List.ofFn fun i ↦ ι (xs i)) (ι (Structure.funMap f xs)))} := rfl

theorem mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] {c : ℕ} :
    c ∈ atomicDiagramOn L ι ↔
      (∃ x y : M, x = y ∧ c = eqAtomCode (ι x) (ι y)) ∨
      (∃ (n : ℕ) (r : L.Relations n) (xs : Fin n → M),
        Structure.RelMap r xs ∧
        c = relAtomCode n (ComputableLanguage.encodeRel r) (List.ofFn fun i ↦ ι (xs i))) ∨
      (∃ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
        c = funAtomCode n (ComputableLanguage.encodeFunc f)
          (List.ofFn fun i ↦ ι (xs i)) (ι (Structure.funMap f xs))) := Iff.rfl

@[simp, grind =]
theorem eqAtomCode_mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] (a b : ℕ) :
    eqAtomCode a b ∈ atomicDiagramOn L ι ↔ a ∈ Set.range ι ∧ a = b := by
  rw [mem_atomicDiagramOn_iff]
  constructor
  · rintro (⟨x, y, rfl, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩)
    · rw [eqAtomCode_inj] at h
      exact ⟨⟨x, h.1.symm⟩, h.1.trans h.2.symm⟩
    · exact absurd h (eqAtomCode_ne_relAtomCode _ _ _ _ _)
    · exact absurd h (eqAtomCode_ne_funAtomCode _ _ _ _ _ _)
  · rintro ⟨⟨x, rfl⟩, rfl⟩
    exact Or.inl ⟨x, x, rfl, rfl⟩

@[simp, grind =]
theorem relAtomCode_mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] (n rCode : ℕ) (args : List ℕ) :
    relAtomCode n rCode args ∈ atomicDiagramOn L ι ↔
      ∃ (r : L.Relations n) (xs : Fin n → M),
        ComputableLanguage.encodeRel r = rCode ∧
        (List.ofFn fun i ↦ ι (xs i)) = args ∧
        Structure.RelMap r xs := by
  rw [mem_atomicDiagramOn_iff]
  constructor
  · rintro (⟨_, _, _, h⟩ | ⟨n', r, xs, hrel, h⟩ | ⟨_, _, _, h⟩)
    · exact absurd h (eqAtomCode_ne_relAtomCode _ _ _ _ _).symm
    · obtain ⟨rfl, hr, hargs⟩ := relAtomCode_injective h
      exact ⟨r, xs, hr.symm, hargs.symm, hrel⟩
    · exact absurd h (relAtomCode_ne_funAtomCode _ _ _ _ _ _ _)
  · rintro ⟨r, xs, hr, hargs, hrel⟩
    exact Or.inr (Or.inl ⟨n, r, xs, hrel, by rw [hr, hargs]⟩)

theorem relAtomCode_ofFn_mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] {n : ℕ} (r : L.Relations n) (xs : Fin n → M) :
    relAtomCode n (ComputableLanguage.encodeRel r) (List.ofFn fun i ↦ ι (xs i)) ∈
      atomicDiagramOn L ι ↔ Structure.RelMap r xs := by
  rw [relAtomCode_mem_atomicDiagramOn_iff]
  constructor
  · rintro ⟨r', xs', hr, hxs, hrel⟩
    obtain rfl := ComputableLanguage.encodeRel_injective hr
    have hxs' : xs' = xs := funext fun i ↦ ι.injective (by simpa using congrArg (·[i]?) hxs)
    simpa [hxs'] using hrel
  · intro hrel; exact ⟨r, xs, rfl, rfl, hrel⟩

@[simp, grind =]
theorem funAtomCode_mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] (n fCode : ℕ) (args : List ℕ) (b : ℕ) :
    funAtomCode n fCode args b ∈ atomicDiagramOn L ι ↔
      ∃ (f : L.Functions n) (xs : Fin n → M),
        ComputableLanguage.encodeFunc f = fCode ∧
        (List.ofFn fun i ↦ ι (xs i)) = args ∧
        ι (Structure.funMap f xs) = b := by
  rw [mem_atomicDiagramOn_iff]
  constructor
  · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨n', f, xs, h⟩)
    · exact absurd h (eqAtomCode_ne_funAtomCode _ _ _ _ _ _).symm
    · exact absurd h (relAtomCode_ne_funAtomCode _ _ _ _ _ _ _).symm
    · obtain ⟨rfl, hf, hargs, hb⟩ := funAtomCode_injective h
      exact ⟨f, xs, hf.symm, hargs.symm, hb.symm⟩
  · rintro ⟨f, xs, hf, hargs, hb⟩
    exact Or.inr (Or.inr ⟨n, f, xs, by rw [hf, hargs, hb]⟩)

theorem funAtomCode_ofFn_mem_atomicDiagramOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} {ι : M ↪ ℕ} [L.Structure M] {n : ℕ} (f : L.Functions n) (xs : Fin n → M)
    (b : M) :
    funAtomCode n (ComputableLanguage.encodeFunc f) (List.ofFn fun i ↦ ι (xs i)) (ι b) ∈
      atomicDiagramOn L ι ↔ Structure.funMap f xs = b := by
  rw [funAtomCode_mem_atomicDiagramOn_iff]
  constructor
  · rintro ⟨f', xs', hf, hxs, hb⟩
    obtain rfl := ComputableLanguage.encodeFunc_injective hf
    have hxs' : xs' = xs := funext fun i ↦ ι.injective (by simpa using congrArg (·[i]?) hxs)
    exact ι.injective (hxs' ▸ hb)
  · intro hb; exact ⟨f, xs, rfl, rfl, congrArg ι hb⟩

/-- An `L`-structure `M` is *computable on `ι : M ↪ ℕ`* if `Set.range ι` and `atomicDiagramOn L ι`
are computable subsets of `ℕ`. -/
def IsComputableOn (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] : Prop :=
  ComputablePred (· ∈ Set.range ι) ∧ ComputablePred (· ∈ atomicDiagramOn L ι)

theorem isComputableOn_def (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    IsComputableOn L ι =
      (ComputablePred (· ∈ Set.range ι) ∧ ComputablePred (· ∈ atomicDiagramOn L ι)) := rfl

@[simp, grind =]
theorem isComputableOn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    IsComputableOn L ι ↔
      ComputablePred (· ∈ Set.range ι) ∧ ComputablePred (· ∈ atomicDiagramOn L ι) := Iff.rfl

theorem computablePred_range_of_computablePred_atomicDiagramOn {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} {ι : M ↪ ℕ} [L.Structure M]
    (hD : ComputablePred (· ∈ atomicDiagramOn L ι)) :
    ComputablePred (· ∈ Set.range ι) :=
  (computablePred_comp hD (primrec₂_eqAtomCode.to_comp.comp Computable.id
    Computable.id)).of_eq fun a ↦ by simp

theorem isComputableOn_iff_computablePred_atomicDiagramOn {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    IsComputableOn L ι ↔ ComputablePred (· ∈ atomicDiagramOn L ι) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨computablePred_range_of_computablePred_atomicDiagramOn h, h⟩⟩

/-- Atomic diagram of an `L`-structure on a `Primcodable` carrier `M`, taken along
`Encodable.encode : M ↪ ℕ`. -/
def atomicDiagram (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] : Set ℕ :=
  atomicDiagramOn L (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ)

theorem atomicDiagram_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] :
    atomicDiagram L M =
      atomicDiagramOn L (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ) := rfl

/-- A `Primcodable` first-order `L`-structure `M` is *computable* if its coded atomic diagram
`atomicDiagram L M` is a computable subset of `ℕ`. -/
class IsComputableStructure (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] : Prop where
  /-- Membership in `atomicDiagram L M` is computable. -/
  computablePred_atomicDiagram : ComputablePred (· ∈ atomicDiagram L M)

@[simp, grind =]
theorem isComputableStructure_iff_isComputableOn {L : Language.{0, 0}} [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] :
    IsComputableStructure L M ↔
      IsComputableOn L (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ) := by
  rw [isComputableOn_iff_computablePred_atomicDiagramOn]
  exact ⟨fun h ↦ h.computablePred_atomicDiagram, fun h ↦ ⟨h⟩⟩

theorem IsComputableStructure.isComputableOn {L : Language.{0, 0}} [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [h : IsComputableStructure L M] :
    IsComputableOn L (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ) :=
  (isComputableStructure_iff_isComputableOn M).mp h

private lemma list_ofFn_mem_range {M : Type*} (ι : M ↪ ℕ) {n : ℕ} (xs : Fin n → M) :
    ∀ a ∈ List.ofFn fun i ↦ ι (xs i), a ∈ Set.range ι := fun a ha ↦ by
  rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact ⟨xs i, rfl⟩

private lemma exists_fin_ofFn_eq_of_mem_range {M : Type*} (ι : M ↪ ℕ) {n : ℕ} {args : List ℕ}
    (hlen : args.length = n) (hmem : ∀ a ∈ args, a ∈ Set.range ι) :
    ∃ xs : Fin n → M, (List.ofFn fun i ↦ ι (xs i)) = args := by
  classical
  have hmem' : ∀ i : Fin n, args[i.val]'(hlen ▸ i.isLt) ∈ Set.range ι := fun i ↦
    hmem _ (List.getElem_mem _)
  let xs : Fin n → M := fun i ↦ (hmem' i).choose
  refine ⟨xs, List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_⟩
  simp [xs, (hmem' ⟨i, hi₂.trans_eq hlen⟩).choose_spec]

/-- Characterization of `IsComputableOn L ι` by computability of `Set.range ι`, uniform
computability of `RelMap` on `Set.range ι`, and a computable total evaluator for `funMap`. -/
theorem isComputableOn_iff_uniform {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    IsComputableOn L ι ↔
      ComputablePred (· ∈ Set.range ι) ∧
      ComputablePred (fun p : ℕ × ℕ × List ℕ ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧
          (List.ofFn fun i ↦ ι (xs i)) = p.2.2 ∧ Structure.RelMap r xs) ∧
      ∃ fEval : ℕ × ℕ × List ℕ → ℕ, Computable fEval ∧
        ∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          fEval (n, ComputableLanguage.encodeFunc f, List.ofFn fun i ↦ ι (xs i)) =
            ι (Structure.funMap f xs) := by
  classical
  constructor
  · rintro ⟨hU, hD⟩
    refine ⟨hU, (computablePred_comp hD primrec_relAtomCode.to_comp).of_eq fun p ↦
      relAtomCode_mem_atomicDiagramOn_iff p.1 p.2.1 p.2.2, ?_⟩
    let guard : ℕ × ℕ × List ℕ → Prop := fun p ↦
      funcRange L (p.1, p.2.1) ∧ p.2.2.length = p.1 ∧ ∀ a ∈ p.2.2, a ∈ Set.range ι
    have hguard : ComputablePred guard := computablePred_and
      (computablePred_comp (computablePred_funcRange L)
        (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (computablePred_and
        ((Computable.list_length.comp (Computable.snd.comp Computable.snd)).computablePred_eq
          Computable.fst)
        (ComputablePred.forall_mem_list (Computable.snd.comp Computable.snd)
          (computablePred_comp hU Computable.snd)))
    let P : ℕ × ℕ × List ℕ → ℕ → Prop := fun p b ↦
      if guard p then funAtomCode p.1 p.2.1 p.2.2 b ∈ atomicDiagramOn L ι else b = 0
    have hfa : Primrec fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ funAtomCode q.1.1 q.1.2.1 q.1.2.2 q.2 :=
      primrec_funAtomCode.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
    have hP_comp : ComputablePred fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ P q.1 q.2 :=
      computablePred_if (computablePred_comp hguard Computable.fst)
        (computablePred_comp hD hfa.to_comp)
        ((Computable.snd (α := ℕ × ℕ × List ℕ) (β := ℕ)).computablePred_eq (Computable.const 0))
    have hP_ex : ∀ p, ∃ b, P p b := fun ⟨n, fCode, args⟩ ↦ by
      dsimp only [P]
      split_ifs with hg
      · obtain ⟨⟨f, hf⟩, hlen, hmem⟩ := hg
        obtain ⟨xs, hxs⟩ := exists_fin_ofFn_eq_of_mem_range ι hlen hmem
        exact ⟨ι (Structure.funMap f xs),
          (funAtomCode_mem_atomicDiagramOn_iff n fCode args _).mpr ⟨f, xs, hf, hxs, rfl⟩⟩
      · exact ⟨0, rfl⟩
    refine ⟨fun p ↦ Nat.find (hP_ex p), Computable.find hP_comp hP_ex, fun n f xs ↦ ?_⟩
    have hspec := Nat.find_spec (hP_ex (n, ComputableLanguage.encodeFunc f,
      List.ofFn fun i ↦ ι (xs i)))
    have hg : guard (n, ComputableLanguage.encodeFunc f, List.ofFn fun i ↦ ι (xs i)) :=
      ⟨⟨f, rfl⟩, by simp, list_ofFn_mem_range ι xs⟩
    dsimp only [P] at hspec
    rw [ite_eq_left_iff.mpr fun hng ↦ absurd hg hng, funAtomCode_mem_atomicDiagramOn_iff] at hspec
    obtain ⟨f', xs', hf', hxs', hb⟩ := hspec
    have hfeq : f' = f := ComputableLanguage.encodeFunc_injective hf'
    rw [hfeq] at hb
    have hxs : xs' = xs := funext fun i ↦ ι.injective (by simpa using congrArg (·[i]?) hxs')
    exact hb.symm.trans (congrArg (fun x ↦ ι (Structure.funMap f x)) hxs)
  · rintro ⟨hU, hR, fEval, hfEval, hfSpec⟩
    refine ⟨hU, ?_⟩
    let tag : ℕ → ℕ := fun c ↦ c.unpair.1
    let body : ℕ → ℕ := fun c ↦ c.unpair.2
    let n2 : ℕ → ℕ := fun c ↦ (body c).unpair.1
    let f2 : ℕ → ℕ := fun c ↦ (body c).unpair.2.unpair.1
    let args2 : ℕ → List ℕ := fun c ↦
      Denumerable.ofNat (List ℕ) (body c).unpair.2.unpair.2.unpair.1
    let b2 : ℕ → ℕ := fun c ↦ (body c).unpair.2.unpair.2.unpair.2
    have htag : Computable tag := Computable.fst.comp Computable.unpair
    have hbody : Computable body := Computable.snd.comp Computable.unpair
    have hn2 : Computable n2 := Computable.fst.comp (Computable.unpair.comp hbody)
    have hf2 : Computable f2 := Computable.fst.comp
      (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hbody)))
    have hargs2 : Computable args2 := (Computable.ofNat (List ℕ)).comp <|
      Computable.fst.comp <| Computable.unpair.comp <|
        Computable.snd.comp <| Computable.unpair.comp <|
          Computable.snd.comp (Computable.unpair.comp hbody)
    have hb2 : Computable b2 := Computable.snd.comp <| Computable.unpair.comp <|
      Computable.snd.comp <| Computable.unpair.comp <|
        Computable.snd.comp (Computable.unpair.comp hbody)
    have h0 : ComputablePred fun c ↦
        (body c).unpair.1 ∈ Set.range ι ∧ (body c).unpair.1 = (body c).unpair.2 :=
      computablePred_comp
        (computablePred_and (computablePred_comp hU (Computable.fst.comp Computable.unpair))
          ((Computable.fst.comp Computable.unpair).computablePred_eq
            (Computable.snd.comp Computable.unpair))) hbody
    have h1 : ComputablePred fun c ↦
        ∃ (r : L.Relations (n2 c)) (xs : Fin (n2 c) → M),
          ComputableLanguage.encodeRel r = f2 c ∧
          (List.ofFn fun i ↦ ι (xs i)) =
            Denumerable.ofNat (List ℕ) (body c).unpair.2.unpair.2 ∧
          Structure.RelMap r xs :=
      computablePred_comp hR <| hn2.pair <| hf2.pair <|
        (Computable.ofNat (List ℕ)).comp (Computable.snd.comp (Computable.unpair.comp
          (Computable.snd.comp (Computable.unpair.comp hbody))))
    have h2 : ComputablePred fun c ↦
        funcRange L (n2 c, f2 c) ∧ (args2 c).length = n2 c ∧
        (∀ a ∈ args2 c, a ∈ Set.range ι) ∧ fEval (n2 c, f2 c, args2 c) = b2 c :=
      computablePred_and (computablePred_comp (computablePred_funcRange L) (hn2.pair hf2)) <|
        computablePred_and ((Computable.list_length.comp hargs2).computablePred_eq hn2) <|
          computablePred_and
            (ComputablePred.forall_mem_list hargs2 (computablePred_comp hU Computable.snd))
            ((hfEval.comp (hn2.pair (hf2.pair hargs2))).computablePred_eq hb2)
    have hpred : ComputablePred fun c ↦
        (tag c = 0 ∧ (body c).unpair.1 ∈ Set.range ι ∧
          (body c).unpair.1 = (body c).unpair.2) ∨
        (tag c = 1 ∧ ∃ (r : L.Relations (n2 c)) (xs : Fin (n2 c) → M),
          ComputableLanguage.encodeRel r = f2 c ∧
          (List.ofFn fun i ↦ ι (xs i)) =
            Denumerable.ofNat (List ℕ) (body c).unpair.2.unpair.2 ∧
          Structure.RelMap r xs) ∨
        (tag c = 2 ∧ funcRange L (n2 c, f2 c) ∧
          (args2 c).length = n2 c ∧ (∀ a ∈ args2 c, a ∈ Set.range ι) ∧
          fEval (n2 c, f2 c, args2 c) = b2 c) :=
      computablePred_or (computablePred_and (htag.computablePred_eq (Computable.const 0)) h0) <|
        computablePred_or (computablePred_and (htag.computablePred_eq (Computable.const 1)) h1)
          (computablePred_and (htag.computablePred_eq (Computable.const 2)) h2)
    refine hpred.of_eq fun c ↦ ?_
    constructor
    · rintro (⟨ht0, ha, hab⟩ | ⟨ht1, r, xs, hr, hargs, hrel⟩ | ⟨ht2, ⟨f, hf⟩, hlen, hmem, hev⟩)
      · have hc : c = eqAtomCode (body c).unpair.1 (body c).unpair.2 := by
          rw [eqAtomCode_def, ← ht0, Nat.pair_unpair, Nat.pair_unpair]
        rw [hc, eqAtomCode_mem_atomicDiagramOn_iff]
        exact ⟨ha, hab⟩
      · have hc : c = relAtomCode (n2 c) (f2 c)
            (Denumerable.ofNat (List ℕ) (body c).unpair.2.unpair.2) := by
          rw [relAtomCode_def, ← ht1, encode_ofNat]; simp [n2, f2, tag, body]
        rw [hc, relAtomCode_mem_atomicDiagramOn_iff]
        exact ⟨r, xs, hr, hargs, hrel⟩
      · obtain ⟨xs, hxs⟩ := exists_fin_ofFn_eq_of_mem_range ι hlen hmem
        have hc : c = funAtomCode (n2 c) (f2 c) (args2 c) (b2 c) := by
          simp only [funAtomCode_def, n2, f2, args2, b2, tag, body, ← ht2, encode_ofNat,
            Nat.pair_unpair]
        rw [hc, funAtomCode_mem_atomicDiagramOn_iff]
        exact ⟨f, xs, hf, hxs, by rw [← hfSpec (n2 c) f xs, hf, hxs, hev]⟩
    · intro hc
      rw [mem_atomicDiagramOn_iff] at hc
      rcases hc with ⟨x, y, rfl, rfl⟩ | ⟨n, r, xs, hrel, rfl⟩ | ⟨n, f, xs, rfl⟩
      · left; exact ⟨by simp [tag, eqAtomCode_def], by simp [body, eqAtomCode_def]⟩
      · right; left
        have hn2_eq : n2 (relAtomCode n (ComputableLanguage.encodeRel r)
            (List.ofFn fun i ↦ ι (xs i))) = n := by
          simp [n2, body, relAtomCode_def]
        refine ⟨by simp [tag, relAtomCode_def], ?_⟩
        rw [hn2_eq]
        exact ⟨r, xs, by simp [f2, body, relAtomCode_def], by simp [body, relAtomCode_def], hrel⟩
      · right; right
        refine ⟨by simp [tag, funAtomCode_def], ?_⟩
        simp only [n2, f2, args2, b2, body, funAtomCode_def, Nat.unpair_pair, ofNat_encode]
        exact ⟨⟨f, rfl⟩, by simp, list_ofFn_mem_range ι xs, hfSpec n f xs⟩

/-- For a relational language `L`, `IsComputableOn L ι` is equivalent to computability of
`Set.range ι` together with uniform computability of `RelMap` on `Set.range ι`. -/
theorem isComputableOn_of_isRelational_iff {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsRelational] {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    IsComputableOn L ι ↔
      ComputablePred (· ∈ Set.range ι) ∧
      ComputablePred (fun p : ℕ × ℕ × List ℕ ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧
          (List.ofFn fun i ↦ ι (xs i)) = p.2.2 ∧ Structure.RelMap r xs) := by
  rw [isComputableOn_iff_uniform]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun _ ↦ 0,
    Computable.const 0, fun _ f ↦ isEmptyElim f⟩⟩

private lemma computablePred_mem_range_encode (M : Type*) [Primcodable M] :
    ComputablePred (· ∈ Set.range (Encodable.encode : M → ℕ)) :=
  Primcodable.mem_range_encode.computablePred

private def decOne (M : Type*) [Primcodable M] (n : ℕ) : Option M :=
  (Encodable.decode (α := M) n).bind fun m ↦ if Encodable.encode m = n then some m else none

private lemma primrec_decOne (M : Type*) [Primcodable M] : Primrec (decOne M) := by
  classical
  have hinner : Primrec₂ fun (n : ℕ) (m : M) ↦ if Encodable.encode m = n then some m else none :=
    (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact (Primrec.option_bind Primrec.decode hinner).of_eq fun _ ↦ rfl

private lemma decOne_encode {M : Type*} [Primcodable M] (m : M) :
    decOne M (Encodable.encode m) = some m := by
  simp [decOne, Encodable.encodek]

private lemma filterMap_decOne_map_encode {M : Type*} [Primcodable M] (lm : List M) :
    (lm.map Encodable.encode).filterMap (decOne M) = lm := by
  induction lm with
  | nil => rfl
  | cons m lm ih => simp [decOne_encode, ih]

/-- Characterization of `IsComputableStructure L M` on a `Primcodable` carrier `M` by uniform
computability of `RelMap` and `funMap` directly on `M`. -/
theorem isComputableStructure_iff_uniform {L : Language.{0, 0}} [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] :
    IsComputableStructure L M ↔
      ComputablePred (fun p : ℕ × ℕ × List M ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧ List.ofFn xs = p.2.2 ∧
          Structure.RelMap r xs) ∧
      ∃ fEval : ℕ × ℕ × List M → Option M, Computable fEval ∧
        ∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          fEval (n, ComputableLanguage.encodeFunc f, List.ofFn xs) =
            some (Structure.funMap f xs) := by
  classical
  rw [isComputableStructure_iff_isComputableOn, isComputableOn_iff_uniform]
  let ι : M ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  have hU : ComputablePred (· ∈ Set.range ι) := computablePred_mem_range_encode M
  have hfm : Primrec (fun l : List ℕ ↦ l.filterMap (decOne M)) :=
    Primrec.listFilterMap Primrec.id ((primrec_decOne M).comp Primrec.snd).to₂
  have hvalid : ComputablePred fun l : List ℕ ↦ (l.filterMap (decOne M)).map Encodable.encode = l :=
    (Primrec.eq.comp (Primrec.list_map hfm (Primrec.encode.comp Primrec.snd).to₂)
      Primrec.id).computablePred
  have heqR :
      (ComputablePred fun p : ℕ × ℕ × List ℕ ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧
          (List.ofFn fun i ↦ ι (xs i)) = p.2.2 ∧ Structure.RelMap r xs) ↔
      (ComputablePred fun p : ℕ × ℕ × List M ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧ List.ofFn xs = p.2.2 ∧
          Structure.RelMap r xs) := by
    constructor
    · intro h
      refine (computablePred_comp h (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
        (Computable.list_map (Computable.snd.comp Computable.snd)
          (Computable.encode.comp Computable.snd).to₂)))).of_eq fun p ↦ ?_
      refine exists_congr fun r ↦ exists_congr fun xs ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ ?_
      have hmap : (List.ofFn fun i ↦ ι (xs i)) = (List.ofFn xs).map Encodable.encode := by
        simp [List.map_ofFn, ι]; rfl
      rw [hmap, (List.map_injective_iff.mpr Encodable.encode_injective).eq_iff]
    · intro h
      have hsub : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
          (p.2.2.filterMap (decOne M)).map Encodable.encode = p.2.2 ∧
          ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
            ComputableLanguage.encodeRel r = p.2.1 ∧ List.ofFn xs = p.2.2.filterMap (decOne M) ∧
            Structure.RelMap r xs :=
        computablePred_and (computablePred_comp hvalid (Computable.snd.comp Computable.snd))
          (computablePred_comp h (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
            (hfm.to_comp.comp (Computable.snd.comp Computable.snd)))))
      refine hsub.of_eq fun ⟨n, rCode, args⟩ ↦ ⟨?_, ?_⟩
      · rintro ⟨hl, r, xs, hr, hxs, hrel⟩
        refine ⟨r, xs, hr, ?_, hrel⟩
        have hmap : (List.ofFn fun i ↦ ι (xs i)) = (List.ofFn xs).map Encodable.encode := by
          simp [List.map_ofFn, ι]; rfl
        rw [hmap, hxs, hl]
      · rintro ⟨r, xs, hr, hxs, hrel⟩
        dsimp only at hxs
        have hl : args = (List.ofFn xs).map Encodable.encode := by rw [← hxs, List.map_ofFn]; rfl
        have hfm_eq : args.filterMap (decOne M) = List.ofFn xs := hl ▸ filterMap_decOne_map_encode _
        exact ⟨by rw [hfm_eq, hl], r, xs, hr, hfm_eq.symm, hrel⟩
  have heqF :
      (∃ fEval : ℕ × ℕ × List ℕ → ℕ, Computable fEval ∧
        ∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          fEval (n, ComputableLanguage.encodeFunc f, List.ofFn fun i ↦ ι (xs i)) =
            ι (Structure.funMap f xs)) ↔
      (∃ fEval : ℕ × ℕ × List M → Option M, Computable fEval ∧
        ∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          fEval (n, ComputableLanguage.encodeFunc f, List.ofFn xs) =
            some (Structure.funMap f xs)) := by
    constructor
    · rintro ⟨fEval, hfEval, hspec⟩
      have hfArg : Computable fun p : ℕ × ℕ × List M ↦
          fEval (p.1, p.2.1, p.2.2.map Encodable.encode) :=
        hfEval.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
          (Computable.list_map (Computable.snd.comp Computable.snd)
            (Computable.encode.comp Computable.snd).to₂)))
      refine ⟨fun p ↦ decOne M (fEval (p.1, p.2.1, p.2.2.map Encodable.encode)),
        (primrec_decOne M).to_comp.comp hfArg, fun n f xs ↦ ?_⟩
      have hmap : (List.ofFn xs).map Encodable.encode = List.ofFn fun i ↦ ι (xs i) := by
        simp [List.map_ofFn, ι]; rfl
      dsimp only; rw [hmap, hspec n f xs]
      exact decOne_encode (Structure.funMap f xs)
    · rintro ⟨fEval, hfEval, hspec⟩
      let fN : ℕ × ℕ × List ℕ → ℕ := fun p ↦
        ((fEval (p.1, p.2.1, p.2.2.filterMap (decOne M))).map Encodable.encode).getD 0
      have hfN : Computable fN := Computable.option_getD
        (Computable.option_map (hfEval.comp (Computable.fst.pair
          ((Computable.fst.comp Computable.snd).pair
            (hfm.to_comp.comp (Computable.snd.comp Computable.snd)))))
          (Computable.encode.comp Computable.snd).to₂) (Computable.const 0)
      refine ⟨fN, hfN, fun n f xs ↦ ?_⟩
      have hmap : (List.ofFn fun i ↦ ι (xs i)) = (List.ofFn xs).map Encodable.encode := by
        simp [List.map_ofFn, ι]; rfl
      have hfm_eq : (List.ofFn fun i ↦ ι (xs i)).filterMap (decOne M) = List.ofFn xs :=
        hmap ▸ filterMap_decOne_map_encode _
      dsimp only [fN]
      rw [hfm_eq, hspec n f xs, Option.map_some, Option.getD_some]; rfl
  exact ⟨fun ⟨_, hR, hF⟩ ↦ ⟨heqR.mp hR, heqF.mp hF⟩,
    fun ⟨hR, hF⟩ ↦ ⟨hU, heqR.mpr hR, heqF.mpr hF⟩⟩

/-- Specialization of `isComputableStructure_iff_uniform` to nonempty `Primcodable` structures. -/
theorem isComputableStructure_iff_uniform_of_nonempty {L : Language.{0, 0}} [ComputableLanguage L]
    (M : Type*) [Primcodable M] [Nonempty M] [L.Structure M] :
    IsComputableStructure L M ↔
      ComputablePred (fun p : ℕ × ℕ × List M ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧ List.ofFn xs = p.2.2 ∧
          Structure.RelMap r xs) ∧
      ∃ fEval : ℕ × ℕ × List M → M, Computable fEval ∧
        ∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → M),
          fEval (n, ComputableLanguage.encodeFunc f, List.ofFn xs) =
            Structure.funMap f xs := by
  rw [isComputableStructure_iff_uniform]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨fEval, hfEval, hspec⟩
    obtain ⟨m₀⟩ := ‹Nonempty M›
    exact ⟨fun p ↦ (fEval p).getD m₀,
      Computable.option_getD hfEval (Computable.const m₀), fun n f xs ↦ by simp [hspec]⟩
  · rintro ⟨fEval, hfEval, hspec⟩
    exact ⟨fun p ↦ some (fEval p), Computable.option_some.comp hfEval,
      fun n f xs ↦ congrArg some (hspec n f xs)⟩

/-- On a `Primcodable` structure in a relational language, `IsComputableStructure L M` reduces
to uniform computability of `RelMap`. -/
theorem isComputableStructure_of_isRelational_iff {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsRelational] (M : Type*) [Primcodable M] [L.Structure M] :
    IsComputableStructure L M ↔
      ComputablePred (fun p : ℕ × ℕ × List M ↦
        ∃ (r : L.Relations p.1) (xs : Fin p.1 → M),
          ComputableLanguage.encodeRel r = p.2.1 ∧ List.ofFn xs = p.2.2 ∧
          Structure.RelMap r xs) := by
  rw [isComputableStructure_iff_uniform]
  exact ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun _ ↦ none, Computable.const none,
    fun _ f ↦ isEmptyElim f⟩⟩

/-- Every `Primcodable` structure over `Language.empty` is computable. -/
instance instIsComputableStructureEmpty (M : Type*) [Primcodable M] [Language.empty.Structure M] :
    IsComputableStructure Language.empty M := by
  rw [isComputableStructure_of_isRelational_iff]
  refine (PaperLib.ComputablePred.empty (α := ℕ × ℕ × List M)).of_eq fun ⟨n, rCode, args⟩ ↦ ?_
  simp only [Set.mem_empty_iff_false, false_iff, not_exists]
  intro r; exact Empty.elim r

/-- An `L`-isomorphism compatible with `ι_M` and `ι_N` preserves the coded atomic diagram. -/
theorem atomicDiagramOn_eq_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N]
    {ι_M : M ↪ ℕ} {ι_N : N ↪ ℕ} (e : M ≃[L] N) (hι : ∀ x : M, ι_N (e x) = ι_M x) :
    atomicDiagramOn L ι_N = atomicDiagramOn L ι_M := by
  ext c
  rw [mem_atomicDiagramOn_iff, mem_atomicDiagramOn_iff]
  constructor
  · rintro (⟨x, y, hxy, rfl⟩ | ⟨n, r, xs, hrel, rfl⟩ | ⟨n, f, xs, rfl⟩)
    · exact Or.inl ⟨e.symm x, e.symm y, congrArg e.symm hxy, by simp [← hι]⟩
    · refine Or.inr (Or.inl ⟨n, r, e.symm ∘ xs, ?_, ?_⟩)
      · have hcomp : e ∘ (e.symm ∘ xs) = xs := funext fun i ↦ e.apply_symm_apply (xs i)
        exact (e.map_rel r (e.symm ∘ xs)).mp (hcomp.symm ▸ hrel)
      · congr 1; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        simp only [List.getElem_ofFn, Function.comp_apply]; rw [← hι, e.apply_symm_apply]
    · refine Or.inr (Or.inr ⟨n, f, e.symm ∘ xs, ?_⟩)
      have hmap : e (Structure.funMap f (e.symm ∘ xs)) = Structure.funMap f xs := by
        rw [e.map_fun]; congr 1; funext i; exact e.apply_symm_apply (xs i)
      congr 1
      · refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        simp only [List.getElem_ofFn, Function.comp_apply]; rw [← hι, e.apply_symm_apply]
      · rw [← hι, hmap]
  · rintro (⟨x, y, hxy, rfl⟩ | ⟨n, r, xs, hrel, rfl⟩ | ⟨n, f, xs, rfl⟩)
    · exact Or.inl ⟨e x, e y, congrArg e hxy, by simp [hι]⟩
    · refine Or.inr (Or.inl ⟨n, r, e ∘ xs, (e.map_rel r xs).mpr hrel, ?_⟩)
      congr 1; refine List.ext_getElem (by simp) fun i _ _ ↦ by simp [hι]
    · refine Or.inr (Or.inr ⟨n, f, e ∘ xs, ?_⟩)
      congr 1
      · refine List.ext_getElem (by simp) fun i _ _ ↦ by simp [hι]
      · rw [← e.map_fun, hι]

/-- Transporting `IsComputableStructure` forward along a computable `L`-isomorphism. -/
theorem Equiv.isComputableStructure {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [Primcodable M] [Primcodable N] [L.Structure M] [L.Structure N]
    [hM : IsComputableStructure L M] (e : M ≃[L] N) (he : _root_.Computable e) :
    IsComputableStructure L N := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  obtain ⟨hRM, fEvalM, hfEvalM, hspecM⟩ := (isComputableStructure_iff_uniform M).mp hM
  rw [isComputableStructure_iff_uniform]
  have hmap : Computable fun p : ℕ × ℕ × List N ↦ (p.1, p.2.1, p.2.2.map e.symm) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.list_map (Computable.snd.comp Computable.snd)
        (hsymm.comp Computable.snd).to₂))
  refine ⟨(computablePred_comp hRM hmap).of_eq fun ⟨n, rCode, args⟩ ↦ ?_,
    fun p ↦ (fEvalM (p.1, p.2.1, p.2.2.map e.symm)).map e,
    Computable.option_map (hfEvalM.comp hmap) (he.comp Computable.snd).to₂, fun n f xs ↦ ?_⟩
  · constructor
    · rintro ⟨r, ys, hr, hys, hrel⟩
      refine ⟨r, e ∘ ys, hr, ?_, (e.map_rel r ys).mpr hrel⟩
      have h1 : args.map e.symm = (List.ofFn (e ∘ ys)).map e.symm := by
        rw [List.map_ofFn]; simpa [Function.comp_def] using hys.symm
      exact (List.map_injective_iff.mpr e.symm.injective h1).symm
    · rintro ⟨r, xs, hr, hxs, hrel⟩
      refine ⟨r, e.symm ∘ xs, hr, ?_, (e.symm.map_rel r xs).mpr hrel⟩
      rw [← hxs, List.map_ofFn]
  · have harg : (List.ofFn xs).map e.symm = List.ofFn (e.symm ∘ xs) := by rw [List.map_ofFn]
    dsimp only
    rw [harg, hspecM n f (e.symm ∘ xs), Option.map_some, e.map_fun]
    congr 2; funext i; exact e.apply_symm_apply (xs i)

/-- The standard order structure `(ℕ, ≤)` (`Language.order`) is computable. -/
theorem isComputableStructure_order_nat :
    @IsComputableStructure Language.order _ ℕ _ (orderStructure ℕ) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let leCode : ℕ := ComputableLanguage.encodeRel (L := Language.order) .le
  rw [isComputableStructure_of_isRelational_iff]
  have hp : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      (p.1 = 2 ∧ p.2.1 = leCode) ∧
      (p.2.2.length = 2 ∧ p.2.2[0]?.getD 0 ≤ p.2.2[1]?.getD 0) :=
    computablePred_and
      (computablePred_and (Computable.fst.computablePred_eq (Computable.const 2))
        ((Computable.fst.comp Computable.snd).computablePred_eq (Computable.const leCode)))
      (computablePred_and
        ((Computable.list_length.comp (Computable.snd.comp Computable.snd)).computablePred_eq
          (Computable.const 2))
        ((Primrec.nat_le.comp
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp
            (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 0))
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp
            (Primrec.snd.comp Primrec.snd) (Primrec.const 1)) (Primrec.const 0))).computablePred))
  refine hp.of_eq fun ⟨n, rCode, args⟩ ↦ ?_
  constructor
  · rintro ⟨⟨hn, hr⟩, ⟨hlen, hle⟩⟩
    dsimp only at hn hr hlen hle; subst hn; subst hr
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    exact ⟨.le, ![a, b], rfl, by simp, by change a ≤ b; simpa using hle⟩
  · rintro ⟨r, xs, hr, hxs, hrel⟩
    cases r; rw [← hxs]
    refine ⟨⟨rfl, hr.symm⟩, ⟨by simp, ?_⟩⟩
    change xs 0 ≤ xs 1 at hrel; simpa using hrel

end AtomicDiagram

/-! ### 2. Coded Maps and Isomorphism Degrees -/

section CodedMaps

/-- Totalized coding of `f : M → N` relative to `ι_M : M ↪ ℕ` and `ι_N : N ↪ ℕ`. -/
noncomputable def codedMapFun {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) : ℕ → ℕ :=
  fun n ↦ by classical exact if h : ∃ m, ι_M m = n then ι_N (f h.choose) + 1 else 0

theorem codedMapFun_def {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) (n : ℕ) :
    codedMapFun ι_M ι_N f n =
      let : Decidable (∃ m, ι_M m = n) := Classical.propDecidable _
      if h : ∃ m, ι_M m = n then ι_N (f h.choose) + 1 else 0 := by classical rfl

@[simp, grind =]
theorem codedMapFun_apply {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) (m : M) :
    codedMapFun ι_M ι_N f (ι_M m) = ι_N (f m) + 1 := by
  classical
  have hex : ∃ x, ι_M x = ι_M m := ⟨m, rfl⟩
  simp only [codedMapFun, hex, ↓reduceDIte]
  exact congrArg (· + 1) (congrArg (fun x ↦ ι_N (f x)) (ι_M.injective hex.choose_spec))

@[simp, grind =]
theorem codedMapFun_of_notMem {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) {n : ℕ}
    (hn : n ∉ Set.range ι_M) : codedMapFun ι_M ι_N f n = 0 := by
  classical
  dsimp only [codedMapFun]; split_ifs with h <;> [exact absurd h hn; rfl]

theorem codedMapFun_ne_zero_iff {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) (n : ℕ) :
    codedMapFun ι_M ι_N f n ≠ 0 ↔ n ∈ Set.range ι_M := by
  by_cases hn : n ∈ Set.range ι_M
  · obtain ⟨m, rfl⟩ := hn; simp
  · simp [hn]

/-- The Turing degree of a map `f : M → N` relative to `ι_M : M ↪ ℕ` and `ι_N : N ↪ ℕ`. -/
noncomputable def codedMapDeg {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) :
    TuringDegree := TuringDegree.ofFun (codedMapFun ι_M ι_N f)

theorem codedMapDeg_def {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) :
    codedMapDeg ι_M ι_N f = TuringDegree.ofFun (codedMapFun ι_M ι_N f) := rfl

theorem codedMapDeg_isTotal {M N : Type*} (ι_M : M ↪ ℕ) (ι_N : N ↪ ℕ) (f : M → N) :
    (codedMapDeg ι_M ι_N f).IsTotal := TuringDegree.isTotal_ofFun (codedMapFun ι_M ι_N f)

@[simp, grind =]
theorem codedMapDeg_refl_nat (f : ℕ → ℕ) :
    codedMapDeg (Function.Embedding.refl ℕ) (Function.Embedding.refl ℕ) f =
      TuringDegree.ofFun f := by
  rw [codedMapDeg_def, TuringDegree.ofFun_eq_ofFun_iff]
  have heq : codedMapFun (Function.Embedding.refl ℕ) (Function.Embedding.refl ℕ) f =
      fun n ↦ f n + 1 := funext fun n ↦ codedMapFun_apply _ _ f n
  rw [heq]
  exact ⟨(Nat.Primrec.succ.recursiveIn.comp (RecursiveIn.oracle _ rfl)).of_eq fun _ ↦ by simp,
    (Nat.Primrec.pred.recursiveIn.comp (RecursiveIn.oracle _ rfl)).of_eq fun _ ↦ by simp⟩

theorem codedMapDeg_id_of_computablePred {M : Type*} {ι : M ↪ ℕ}
    (hU : ComputablePred (· ∈ Set.range ι)) : codedMapDeg ι ι id = ⊥ := by
  classical
  rw [codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
  refine (ComputablePred.ite Computable.succ (Computable.const 0) hU).of_eq fun n ↦ ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn; simp
  · simp [hn]

theorem codedMapDeg_symm_le {M N : Type*} {ι_M : M ↪ ℕ} {ι_N : N ↪ ℕ} (f : M ≃ N)
    (hN : ComputablePred (· ∈ Set.range ι_N)) :
    codedMapDeg ι_N ι_M f.symm ≤ codedMapDeg ι_M ι_N f := by
  classical
  rw [codedMapDeg_def, codedMapDeg_def, TuringDegree.ofFun_le_ofFun_iff]
  let g := codedMapFun ι_M ι_N f
  let test : ℕ → Part ℕ := fun p ↦ Part.some (if g p.unpair.2 = p.unpair.1 + 1 then 0 else 1)
  have htest : Nat.RecursiveIn {(g : ℕ →. ℕ)} test := by
    have hp : Nat.Primrec fun q : ℕ ↦ if q.unpair.2 = q.unpair.1 + 1 then 0 else 1 :=
      Primrec.nat_iff.mp <| Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)))
        (Primrec.const 0) (Primrec.const 1)
    have hpair : Nat.RecursiveIn {(g : ℕ →. ℕ)} fun p : ℕ ↦
        Part.some (Nat.pair p.unpair.1 (g p.unpair.2)) :=
      (Nat.RecursiveIn.pair Nat.RecursiveIn.left
        ((Nat.RecursiveIn.oracle _ rfl).comp_primrec Nat.Primrec.right)).of_eq fun p ↦ by
        simp [Seq.seq]
    exact (hp.recursiveIn.comp hpair).of_eq fun p ↦ by simp [test]
  have hbranch : Nat.RecursiveIn {(g : ℕ →. ℕ)} fun k ↦
      bif decide (k ∈ Set.range ι_N) then
        (Nat.rfind fun n ↦ (fun m ↦ decide (m = 0)) <$> test (Nat.pair k n)).map (· + 1)
      else Part.some 0 :=
    Nat.RecursiveIn.cond hN.decide.computableIn
      (htest.rfind.map_primrec Nat.Primrec.succ) Nat.Primrec.zero.recursiveIn
  refine hbranch.of_eq fun k ↦ ?_
  by_cases hk : k ∈ Set.range ι_N
  · obtain ⟨y, rfl⟩ := hk
    have hmem : ι_M (f.symm y) ∈ Nat.rfind fun n ↦ (fun m ↦ decide (m = 0)) <$>
        test (Nat.pair (ι_N y) n) := by
      refine Nat.mem_rfind.mpr ⟨?_, fun {n} hn ↦ ?_⟩
      · simp [test, g, f.apply_symm_apply]
      · have hne : g n ≠ ι_N y + 1 := fun hgn ↦ by
          have hne0 : g n ≠ 0 := by omega
          obtain ⟨x, rfl⟩ := (codedMapFun_ne_zero_iff ι_M ι_N f n).mp hne0
          simp only [g, codedMapFun_apply] at hgn
          have hfx : f x = y := ι_N.injective (by omega)
          have hx : x = f.symm y := by rw [← hfx, f.symm_apply_apply]
          subst hx; exact lt_irrefl _ hn
        simp [test, hne]
    have hrhs : ((Encodable.decode (α := ℕ) (ι_N y) : Part ℕ).bind
        fun a ↦ Part.map encode ((codedMapFun ι_N ι_M f.symm : ℕ →. ℕ) a)) =
        Part.some (ι_M (f.symm y) + 1) := by simp [encode_nat]
    have htrue : decide (ι_N y ∈ Set.range ι_N) = true := decide_eq_true ⟨y, rfl⟩
    rw [htrue, Bool.cond_true, hrhs, Part.eq_some_iff, Part.mem_map_iff]
    exact ⟨ι_M (f.symm y), hmem, rfl⟩
  · simp [hk]

theorem codedMapDeg_symm {M N : Type*} {ι_M : M ↪ ℕ} {ι_N : N ↪ ℕ} (f : M ≃ N)
    (hM : ComputablePred (· ∈ Set.range ι_M)) (hN : ComputablePred (· ∈ Set.range ι_N)) :
    codedMapDeg ι_N ι_M f.symm = codedMapDeg ι_M ι_N f :=
  le_antisymm (codedMapDeg_symm_le f hN) (by simpa using codedMapDeg_symm_le f.symm hM)

theorem codedMapDeg_comp_le {M N P : Type*} {ι_M : M ↪ ℕ} {ι_N : N ↪ ℕ} {ι_P : P ↪ ℕ}
    (f : M → N) (g : N → P) :
    codedMapDeg ι_M ι_P (g ∘ f) ≤ codedMapDeg ι_M ι_N f ⊔ codedMapDeg ι_N ι_P g := by
  rw [codedMapDeg_def, codedMapDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_ofPFun_coe,
    TuringDegree.ofFun_eq_ofPFun_coe, TuringDegree.ofFun_eq_ofPFun_coe,
    TuringDegree.ofPFun_sup_ofPFun, TuringDegree.ofPFun_le_ofPFun_iff]
  let cf := codedMapFun ι_M ι_N f
  let cg := codedMapFun ι_N ι_P g
  let joinOr : ℕ →. ℕ := (cf : ℕ →. ℕ).turingJoin (cg : ℕ →. ℕ)
  have hcf : ComputableIn {joinOr} cf :=
    ((Nat.RecursiveIn.oracle _ rfl).comp_primrec
      (Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))).map_primrec
        (Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) |>.of_eq fun n ↦ by
      simp [joinOr, PFun.turingJoin_two_mul]
  have hcg : ComputableIn {joinOr} cg :=
    ((Nat.RecursiveIn.oracle _ rfl).comp_primrec
      (Primrec.nat_iff.mp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))).map_primrec
        (Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) |>.of_eq fun n ↦ by
      simp [joinOr, PFun.turingJoin_two_mul_add_one]; omega
  have hcomp : ComputableIn {joinOr} fun n ↦ if cf n = 0 then 0 else cg (cf n - 1) := by
    refine (Nat.RecursiveIn.cond
      (ComputableIn.comp ((Primrec.eq (α := ℕ)).decide.comp (Primrec.id : Primrec fun n : ℕ ↦ n)
        (Primrec.const 0)).computableIn hcf)
      ((Computable.const (α := ℕ) 0).computableIn)
      (ComputableIn.comp hcg (Primrec.pred.computableIn.comp hcf))).of_eq fun n ↦ ?_
    cases h : cf n <;> simp [h]
  refine hcomp.of_eq fun n ↦ ?_
  by_cases hn : n ∈ Set.range ι_M
  · obtain ⟨m, rfl⟩ := hn; simp [cf, cg]
  · simp [cf, hn]

theorem codedMapDeg_eq_bot_iff_computable {M N : Type*} [Primcodable M] [Primcodable N]
    (f : M → N) :
    codedMapDeg (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ)
      (⟨Encodable.encode, Encodable.encode_injective⟩ : N ↪ ℕ) f = ⊥ ↔ Computable f := by
  classical
  rw [codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
  constructor
  · intro hf
    refine Computable.encode_iff.mp <|
      (Primrec.pred.to_comp.comp (hf.comp (Computable.encode (α := M)))).of_eq fun m ↦ ?_
    have happly := @codedMapFun_apply M N ⟨Encodable.encode, Encodable.encode_injective⟩
      ⟨Encodable.encode, Encodable.encode_injective⟩ f m
    dsimp only [Function.Embedding.coeFn_mk] at happly
    simp [happly]
  · intro hf
    have hfun : Computable fun n : ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ) (decOne M n) 0
          (fun m ↦ Encodable.encode (f m) + 1) :=
      Computable.option_casesOn (primrec_decOne M).to_comp (Computable.const 0)
        (Computable.succ.comp (Computable.encode.comp (hf.comp Computable.snd))).to₂
    refine hfun.of_eq fun n ↦ ?_
    by_cases hn : n ∈ Set.range (Encodable.encode : M → ℕ)
    · obtain ⟨m, rfl⟩ := hn
      rw [decOne_encode]
      exact (@codedMapFun_apply M N ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Encodable.encode, Encodable.encode_injective⟩ f m).symm
    · have hnone : decOne M n = none := by
        cases hd : decOne M n with
        | none => rfl
        | some m =>
          simp only [decOne, Option.bind_eq_some_iff] at hd
          obtain ⟨m', _, hif⟩ := hd
          split_ifs at hif with heq
          · exact absurd ⟨m', heq⟩ hn
      rw [hnone]
      exact (@codedMapFun_of_notMem M N ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Encodable.encode, Encodable.encode_injective⟩ f n hn).symm

theorem codedMapDeg_le_ofPFun_iff {M N : Type*} [Primcodable M] [Primcodable N]
    (f : M → N) (O : ℕ →. ℕ) :
    codedMapDeg (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ)
      (⟨Encodable.encode, Encodable.encode_injective⟩ : N ↪ ℕ) f ≤ TuringDegree.ofPFun O ↔
      ComputableIn {O} f := by
  classical
  rw [codedMapDeg_def, TuringDegree.ofFun_le_ofPFun_iff]
  constructor
  · intro hf
    have h1 : ComputableIn {O} fun m : M ↦ Encodable.encode (f m) :=
      (ComputableIn.comp Primrec.pred.computableIn
        (ComputableIn.comp hf (Primrec.encode (α := M)).computableIn)).of_eq fun m ↦ by
        have happly := @codedMapFun_apply M N ⟨Encodable.encode, Encodable.encode_injective⟩
          ⟨Encodable.encode, Encodable.encode_injective⟩ f m
        dsimp only [Function.Embedding.coeFn_mk] at happly
        simp [happly]
    simpa only [ComputableIn, RecursiveIn, Part.map_some, encode_nat] using h1
  · intro hf
    have henc : ComputableIn {O} fun m : M ↦ Encodable.encode (f m) :=
      ComputableIn.comp Primrec.encode.computableIn hf
    refine (Nat.RecursiveIn.cond (computablePred_mem_range_encode M).decide.computableIn
      (henc.map_primrec Nat.Primrec.succ) Nat.Primrec.zero.recursiveIn).of_eq fun n ↦ ?_
    by_cases hn : n ∈ Set.range (Encodable.encode : M → ℕ)
    · obtain ⟨m, rfl⟩ := hn
      have hm : Encodable.encode m ∈ Set.range (Encodable.encode : M → ℕ) := ⟨m, rfl⟩
      simp only [decide_eq_true hm, Bool.cond_true, Encodable.encodek,
        Part.bind_some, Part.map_some, Encodable.decode_nat, Part.coe_some, encode_nat]
      exact congrArg Part.some (@codedMapFun_apply M N
        ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Encodable.encode, Encodable.encode_injective⟩ f m).symm
    · have hn' : n ∉ Set.range (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ) := hn
      simp only [decide_eq_false hn, Bool.cond_false, Encodable.decode_nat, Part.coe_some,
        Part.bind_some, Part.map_some, encode_nat]
      exact congrArg Part.some (@codedMapFun_of_notMem M N
        ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Encodable.encode, Encodable.encode_injective⟩ f n hn').symm

/-- Isomorphism Turing degree for `e : M ≃[L] N` between `Primcodable` carriers. -/
noncomputable def isoDeg {L : Language.{0, 0}} {M N : Type*} [Primcodable M] [Primcodable N]
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : TuringDegree :=
  codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
    ⟨Encodable.encode, Encodable.encode_injective⟩ e

theorem isoDeg_def {L : Language.{0, 0}} {M N : Type*} [Primcodable M] [Primcodable N]
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    isoDeg e = codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
      ⟨Encodable.encode, Encodable.encode_injective⟩ e := rfl

@[simp, grind =]
theorem isoDeg_symm {L : Language.{0, 0}} {M N : Type*} [Primcodable M] [Primcodable N]
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : isoDeg e.symm = isoDeg e :=
  codedMapDeg_symm e.toEquiv (computablePred_mem_range_encode M) (computablePred_mem_range_encode N)

@[simp, grind =]
theorem isoDeg_refl {L : Language.{0, 0}} (M : Type*) [Primcodable M] [L.Structure M] :
    isoDeg (Equiv.refl L M) = ⊥ :=
  codedMapDeg_id_of_computablePred (computablePred_mem_range_encode M)

theorem isoDeg_comp_le {L : Language.{0, 0}} {M N P : Type*}
    [Primcodable M] [Primcodable N] [Primcodable P]
    [L.Structure M] [L.Structure N] [L.Structure P]
    (g : N ≃[L] P) (f : M ≃[L] N) : isoDeg (g.comp f) ≤ isoDeg f ⊔ isoDeg g :=
  codedMapDeg_comp_le f g

theorem isoDeg_eq_bot_iff_computable {L : Language.{0, 0}} {M N : Type*}
    [Primcodable M] [Primcodable N] [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    isoDeg e = ⊥ ↔ Computable e := codedMapDeg_eq_bot_iff_computable e
end CodedMaps
/-! ### 3. Computable Copies and Countability -/
section ComputableCopies
/-- A bundled computable copy of an `L`-structure on a computable subset `carrier : Set ℕ`. -/
structure ComputableCopy (L : Language.{0, 0}) [ComputableLanguage L] : Type where
  /-- Underlying subset of `ℕ`. -/ carrier : Set ℕ
  /-- Computability of carrier membership. -/ carrier_computable : ComputablePred (· ∈ carrier)
  /-- First-order `L`-structure on `carrier`. -/ str : L.Structure carrier
  /-- Computability along `Subtype.val`. -/
  isComputable : @IsComputableOn L _ carrier ⟨Subtype.val, Subtype.val_injective⟩ str
namespace ComputableCopy
section
variable {L : Language.{0, 0}} [ComputableLanguage L]
instance instStructure (N : ComputableCopy L) : L.Structure N.carrier := N.str

/-- Coded atomic diagram of a computable copy along `Subtype.val`. -/
def diagram (N : ComputableCopy L) : Set ℕ :=
  @atomicDiagramOn L _ N.carrier ⟨Subtype.val, Subtype.val_injective⟩ N.str

theorem diagram_def (N : ComputableCopy L) :
    N.diagram = @atomicDiagramOn L _ N.carrier ⟨Subtype.val, Subtype.val_injective⟩ N.str := rfl

theorem computablePred_diagram (N : ComputableCopy L) : ComputablePred (· ∈ N.diagram) :=
  N.isComputable.2

private lemma eq_of_carrier_diagram {A B : ComputableCopy L}
    (hU : A.carrier = B.carrier) (hD : A.diagram = B.diagram) : A = B := by
  cases A with | mk U₁ hU₁ s₁ hs₁ => cases B with | mk U₂ hU₂ s₂ hs₂ =>
    dsimp only at hU; subst hU
    have hD' : @atomicDiagramOn L _ U₁ ⟨Subtype.val, Subtype.val_injective⟩ s₁ =
        @atomicDiagramOn L _ U₁ ⟨Subtype.val, Subtype.val_injective⟩ s₂ := hD
    have hstr : s₁ = s₂ := by
      let _ : L.Structure U₁ := s₂
      ext n f xs
      · have hin : funAtomCode n (ComputableLanguage.encodeFunc f)
            (List.ofFn fun i ↦ (xs i).val) (@Structure.funMap L U₁ s₁ n f xs).val ∈
            @atomicDiagramOn L _ U₁ ⟨Subtype.val, Subtype.val_injective⟩ s₁ :=
          (@funAtomCode_ofFn_mem_atomicDiagramOn_iff L _ U₁ ⟨Subtype.val,
            Subtype.val_injective⟩ s₁ n f xs (@Structure.funMap L U₁ s₁ n f xs)).mpr rfl
        rw [hD'] at hin
        exact congrArg Subtype.val ((@funAtomCode_ofFn_mem_atomicDiagramOn_iff L _ U₁
          ⟨Subtype.val, Subtype.val_injective⟩ s₂ n f xs
          (@Structure.funMap L U₁ s₁ n f xs)).mp hin).symm
      · have hiff := congrArg (relAtomCode n (ComputableLanguage.encodeRel f)
          (List.ofFn fun i ↦ (⟨Subtype.val, Subtype.val_injective⟩ : U₁ ↪ ℕ) (xs i)) ∈ ·) hD'
        have h1 := (@relAtomCode_ofFn_mem_atomicDiagramOn_iff L _ U₁
          ⟨Subtype.val, Subtype.val_injective⟩ s₁ n f xs).symm
        have h2 := (@relAtomCode_ofFn_mem_atomicDiagramOn_iff L _ U₁
          ⟨Subtype.val, Subtype.val_injective⟩ s₂ n f xs).symm
        exact h1.trans (hiff.to_iff.trans h2.symm)
    subst hstr; rfl

theorem ext_carrier_diagram {A B : ComputableCopy L}
    (hU : A.carrier = B.carrier) (hD : A.diagram = B.diagram) : A = B :=
  eq_of_carrier_diagram hU hD

/-- Construct a `ComputableCopy L` from a subset `U : Set ℕ` with `IsComputableOn`. -/
def ofIsComputableOn (U : Set ℕ) [L.Structure U]
    (hU : IsComputableOn L (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ ℕ)) : ComputableCopy L where
  carrier := U
  carrier_computable := by simpa using hU.1
  str := inferInstance
  isComputable := hU
end
/-- Canonical bijection between a `Primcodable` `M` and `Set.range (Encodable.encode : M → ℕ)`. -/
noncomputable def primcodableRangeEquiv (M : Type*) [Primcodable M] :
    M ≃ Set.range (Encodable.encode : M → ℕ) where
  toFun m := ⟨Encodable.encode m, m, rfl⟩
  invFun x := Classical.choose x.property
  left_inv m := Encodable.encode_injective
    (Classical.choose_spec (⟨m, rfl⟩ : ∃ x : M, Encodable.encode x = Encodable.encode m))
  right_inv x := Subtype.ext (Classical.choose_spec x.property)

/-- Lift a `Primcodable` computable `L`-structure `M` to a canonical `ComputableCopy L`. -/
noncomputable def ofPrimcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [hM : IsComputableStructure L M] :
    ComputableCopy L :=
  let e := primcodableRangeEquiv M
  let s : L.Structure (Set.range (Encodable.encode : M → ℕ)) := @Equiv.inducedStructure L M _ _ e
  let eqv : M ≃[L] _ := @Equiv.inducedStructureEquiv L M _ _ e
  have hD : @atomicDiagramOn L _ _ ⟨Subtype.val, Subtype.val_injective⟩ s = atomicDiagram L M :=
    @atomicDiagramOn_eq_of_equiv L _ M _ _ s
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ eqv
      fun _ ↦ rfl
  { carrier := Set.range (Encodable.encode : M → ℕ)
    carrier_computable := Primcodable.mem_range_encode.computablePred
    str := s
    isComputable := by
      rw [isComputableOn_iff_computablePred_atomicDiagramOn, hD]
      exact hM.computablePred_atomicDiagram }

/-- Canonical `L`-isomorphism between `M` and `(ComputableCopy.ofPrimcodable L M).carrier`. -/
noncomputable def equivOfPrimcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [IsComputableStructure L M] :
    M ≃[L] (ofPrimcodable L M).carrier :=
  @Equiv.inducedStructureEquiv L M _ _ (primcodableRangeEquiv M)
section
variable {L : Language.{0, 0}} [ComputableLanguage L]
@[simp, grind =]
theorem coe_equivOfPrimcodable_apply {M : Type*} [Primcodable M] [L.Structure M]
    [IsComputableStructure L M] (m : M) :
    (equivOfPrimcodable L M m : ℕ) = Encodable.encode m := rfl

theorem codedMapDeg_equivOfPrimcodable (M : Type*) [Primcodable M] [L.Structure M]
    [IsComputableStructure L M] :
    codedMapDeg (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ)
      ⟨Subtype.val, Subtype.val_injective⟩ (equivOfPrimcodable L M) = ⊥ := by
  classical
  rw [codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
  refine (ComputablePred.ite Computable.succ (Computable.const 0)
    (computablePred_mem_range_encode M)).of_eq fun n ↦ ?_
  by_cases hn : n ∈ Set.range (Encodable.encode : M → ℕ)
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h]
    exact (@codedMapFun_apply M (ofPrimcodable L M).carrier
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
      (equivOfPrimcodable L M) m).symm
  · have hn' : n ∉ Set.range (⟨Encodable.encode, Encodable.encode_injective⟩ : M ↪ ℕ) := hn
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact (@codedMapFun_of_notMem M (ofPrimcodable L M).carrier
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
      (equivOfPrimcodable L M) n hn').symm

/-- Isomorphism Turing degree between two computable copies `A` and `B`. -/
noncomputable def isoDeg {A B : ComputableCopy L} (e : A.carrier ≃[L] B.carrier) : TuringDegree :=
  FirstOrder.Language.codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
    ⟨Subtype.val, Subtype.val_injective⟩ e

theorem isoDeg_def {A B : ComputableCopy L} (e : A.carrier ≃[L] B.carrier) :
    A.isoDeg e = FirstOrder.Language.codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
      ⟨Subtype.val, Subtype.val_injective⟩ e := rfl

theorem isoDeg_isTotal {A B : ComputableCopy L} (e : A.carrier ≃[L] B.carrier) :
    (A.isoDeg e).IsTotal := codedMapDeg_isTotal _ _ _

@[simp, grind =]
theorem isoDeg_symm {A B : ComputableCopy L} (e : A.carrier ≃[L] B.carrier) :
    B.isoDeg e.symm = A.isoDeg e :=
  codedMapDeg_symm e.toEquiv (by simpa using A.carrier_computable)
    (by simpa using B.carrier_computable)

@[simp, grind =]
theorem isoDeg_refl (A : ComputableCopy L) :
    A.isoDeg (Equiv.refl L A.carrier) = ⊥ :=
  codedMapDeg_id_of_computablePred (by simpa using A.carrier_computable)

theorem isoDeg_comp_le {A B C : ComputableCopy L}
    (g : B.carrier ≃[L] C.carrier) (f : A.carrier ≃[L] B.carrier) :
    A.isoDeg (g.comp f) ≤ A.isoDeg f ⊔ B.isoDeg g := codedMapDeg_comp_le f g

private lemma countable_computablePred_setNat :
    Countable {S : Set ℕ // ComputablePred (· ∈ S)} := by
  classical
  let codeOf : {S : Set ℕ // ComputablePred (· ∈ S)} → Nat.Partrec.Code := fun S ↦
    (Nat.Partrec.Code.exists_code.mp
      (Partrec.nat_iff.mp (Computable.encode.comp S.property.decide).partrec)).choose
  have hinj : Function.Injective codeOf := by
    intro S₁ S₂ h; ext n
    have he₁ := (Nat.Partrec.Code.exists_code.mp
      (Partrec.nat_iff.mp (Computable.encode.comp S₁.property.decide).partrec)).choose_spec
    have he₂ := (Nat.Partrec.Code.exists_code.mp
      (Partrec.nat_iff.mp (Computable.encode.comp S₂.property.decide).partrec)).choose_spec
    change Nat.Partrec.Code.eval (codeOf S₁) = _ at he₁
    change Nat.Partrec.Code.eval (codeOf S₂) = _ at he₂
    rw [h] at he₁
    have hpt : Part.some (Encodable.encode (decide (n ∈ S₁.val))) =
        Part.some (Encodable.encode (decide (n ∈ S₂.val))) := congrFun (he₁.symm.trans he₂) n
    simpa only [decide_eq_decide] using Encodable.encode_injective (Part.some_inj.mp hpt)
  exact Function.Injective.countable hinj

/-- There are only countably many computable copies over any computable language `L`. -/
instance instCountable : Countable (ComputableCopy L) := by
  have : Countable {S : Set ℕ // ComputablePred (· ∈ S)} := countable_computablePred_setNat
  let toPair : ComputableCopy L →
      {S : Set ℕ // ComputablePred (· ∈ S)} × {D : Set ℕ // ComputablePred (· ∈ D)} :=
    fun N ↦ (⟨N.carrier, N.carrier_computable⟩, ⟨N.diagram, N.computablePred_diagram⟩)
  have hinj : Function.Injective toPair := fun A B h ↦ by
    obtain ⟨hU, hD⟩ := Prod.mk.inj h
    exact ext_carrier_diagram (congrArg Subtype.val hU) (congrArg Subtype.val hD)
  exact Function.Injective.countable hinj
end
end ComputableCopy
/-- The small type of computable copies of an arbitrary `L`-structure `M : Type*`. -/
def IsomorphicCopies (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Type :=
  { N : ComputableCopy L // Nonempty (M ≃[L] N.carrier) }

theorem isomorphicCopies_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    IsomorphicCopies L M = { N : ComputableCopy L // Nonempty (M ≃[L] N.carrier) } := rfl

instance instCountableIsomorphicCopies (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Countable (IsomorphicCopies L M) := Subtype.countable

theorem nonempty_isomorphicCopies_ofPrimcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [IsComputableStructure L M] :
    Nonempty (IsomorphicCopies L M) :=
  ⟨⟨ComputableCopy.ofPrimcodable L M, ⟨ComputableCopy.equivOfPrimcodable L M⟩⟩⟩

/-- Transport `IsomorphicCopies L M` along an `L`-isomorphism `e : M ≃[L] N`. -/
def isomorphicCopiesEquivOfEquiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsomorphicCopies L M ≃ IsomorphicCopies L N where
  toFun A := ⟨A.val, ⟨A.property.some.comp e.symm⟩⟩
  invFun B := ⟨B.val, ⟨B.property.some.comp e⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
end ComputableCopies
/-! ### 4. Uniformly Computable Families of Structures and Languages -/
section UniformFamilies
/-- Uniform computability of a family of `L`-structures along embeddings into `ℕ`. -/
def IsUniformlyComputableFamily (L : Language.{0, 0}) [ComputableLanguage L]
    {ι : Type*} [Primcodable ι] (M : ι → Type*) (ι_emb : ∀ i, M i ↪ ℕ)
    [∀ i, L.Structure (M i)] : Prop :=
  ComputablePred (fun p : ι × ℕ ↦ p.2 ∈ Set.range (ι_emb p.1)) ∧
  ComputablePred (fun p : ι × ℕ ↦ p.2 ∈ atomicDiagramOn L (ι_emb p.1))

theorem isUniformlyComputableFamily_def (L : Language.{0, 0}) [ComputableLanguage L]
    {ι : Type*} [Primcodable ι] (M : ι → Type*) (ι_emb : ∀ i, M i ↪ ℕ)
    [∀ i, L.Structure (M i)] :
    IsUniformlyComputableFamily L M ι_emb =
      (ComputablePred (fun p : ι × ℕ ↦ p.2 ∈ Set.range (ι_emb p.1)) ∧
        ComputablePred (fun p : ι × ℕ ↦ p.2 ∈ atomicDiagramOn L (ι_emb p.1))) := rfl

/-- Uniform computability for a family of `Primcodable` `L`-structures. -/
def IsUniformlyComputablePrimcodableFamily (L : Language.{0, 0}) [ComputableLanguage L]
    {ι : Type*} [Primcodable ι] (M : ι → Type*) [∀ i, Primcodable (M i)]
    [∀ i, L.Structure (M i)] : Prop :=
  IsUniformlyComputableFamily L M fun _ ↦ ⟨Encodable.encode, Encodable.encode_injective⟩

/-- Uniform computability of an `ℕ`-indexed family of `L`-structures on a computable set `I`. -/
def IsUniformlyComputableFamilyOn (L : Language.{0, 0}) [ComputableLanguage L]
    (I : Set ℕ) (M : ℕ → Type*) (ι_emb : ∀ i, M i ↪ ℕ) [∀ i, L.Structure (M i)] : Prop :=
  ComputablePred (· ∈ I) ∧
  ComputablePred (fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ Set.range (ι_emb p.1)) ∧
  ComputablePred (fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ atomicDiagramOn L (ι_emb p.1))

theorem isUniformlyComputableFamilyOn_def (L : Language.{0, 0}) [ComputableLanguage L]
    (I : Set ℕ) (M : ℕ → Type*) (ι_emb : ∀ i, M i ↪ ℕ) [∀ i, L.Structure (M i)] :
    IsUniformlyComputableFamilyOn L I M ι_emb =
      (ComputablePred (· ∈ I) ∧
        ComputablePred (fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ Set.range (ι_emb p.1)) ∧
        ComputablePred (fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ atomicDiagramOn L (ι_emb p.1))) := rfl

theorem IsUniformlyComputableFamilyOn.isComputableOn {L : Language.{0, 0}} [ComputableLanguage L]
    {I : Set ℕ} {M : ℕ → Type*} {ι_emb : ∀ i, M i ↪ ℕ} [∀ i, L.Structure (M i)]
    (h : IsUniformlyComputableFamilyOn L I M ι_emb) {i : ℕ} (hi : i ∈ I) :
    IsComputableOn L (ι_emb i) :=
  ⟨(computablePred_comp h.2.1 ((Computable.const i).pair Computable.id)).of_eq fun _ ↦ by simp [hi],
   (computablePred_comp h.2.2 ((Computable.const i).pair Computable.id)).of_eq fun _ ↦ by simp [hi]⟩

theorem isUniformlyComputableFamily_iff_on_univ (L : Language.{0, 0}) [ComputableLanguage L]
    (M : ℕ → Type*) (ι_emb : ∀ i, M i ↪ ℕ) [∀ i, L.Structure (M i)] :
    IsUniformlyComputableFamily L M ι_emb ↔ IsUniformlyComputableFamilyOn L Set.univ M ι_emb := by
  simp only [isUniformlyComputableFamily_def, isUniformlyComputableFamilyOn_def, Set.mem_univ,
    true_and]
  exact ⟨fun h ↦ ⟨PaperLib.ComputablePred.univ, h⟩, fun h ↦ h.2⟩

/-- $s$-$m$-$n$ characterization of `IsUniformlyComputableFamilyOn L I M ι_emb`. -/
theorem isUniformlyComputableFamilyOn_iff_exists_code {L : Language.{0, 0}}
    [ComputableLanguage L] (I : Set ℕ) (M : ℕ → Type*) (ι_emb : ∀ i, M i ↪ ℕ)
    [∀ i, L.Structure (M i)] :
    IsUniformlyComputableFamilyOn L I M ι_emb ↔
      ComputablePred (· ∈ I) ∧
      ∃ f : ℕ → Nat.Partrec.Code, Computable f ∧
        ∀ i ∈ I, ∀ c : ℕ,
          (f i).eval c = Part.some ((atomicDiagramOn L (ι_emb i)).indicator 1 c) := by
  classical
  constructor
  · rintro ⟨hI, _, hD⟩
    refine ⟨hI, ?_⟩
    let P : ℕ → ℕ → Prop := fun i c ↦ i ∈ I ∧ c ∈ atomicDiagramOn L (ι_emb i)
    let chi : ℕ → ℕ := fun z ↦ if P z.unpair.1 z.unpair.2 then 1 else 0
    have hchi : Computable chi := ComputablePred.ite (Computable.const 1) (Computable.const 0)
      (computablePred_comp hD Computable.unpair)
    obtain ⟨cD, hcD⟩ := Nat.Partrec.Code.exists_code.mp hchi.partrec
    refine ⟨cD.curry,
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cD) Primrec.id).to_comp,
      fun i hi c ↦ ?_⟩
    rw [Nat.Partrec.Code.eval_curry]
    have hspec : cD.eval (Nat.pair i c) = Part.some (chi (Nat.pair i c)) := by
      simpa [Encodable.decode_nat, encode_nat] using congrFun hcD (Nat.pair i c)
    rw [hspec]; dsimp only [chi]; rw [Nat.unpair_pair]
    split_ifs with hc
    · rw [Set.indicator_of_mem hc.2, Pi.one_apply]
    · have hc' : c ∉ atomicDiagramOn L (ι_emb i) := fun hmem ↦ hc ⟨hi, hmem⟩
      rw [Set.indicator_of_notMem hc']
  · rintro ⟨hI, f, hf, hfSpec⟩
    have hD : ComputablePred fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ atomicDiagramOn L (ι_emb p.1) := by
      let g : ℕ × ℕ →. ℕ := fun p ↦
        bif decide (p.1 ∈ I) then (f p.1).eval p.2 else Part.some 0
      have hg : Partrec g := Partrec.cond (hI.decide.comp Computable.fst)
        (Nat.Partrec.Code.eval_part.comp (hf.comp Computable.fst) Computable.snd)
        (Computable.const 0).partrec
      let gTot : ℕ × ℕ → ℕ := fun p ↦
        if p.1 ∈ I then (atomicDiagramOn L (ι_emb p.1)).indicator 1 p.2 else 0
      have hgTot : Computable gTot := hg.of_eq_tot fun p ↦ by
        by_cases hp : p.1 ∈ I <;> simp [g, gTot, hp, (fun h ↦ hfSpec p.1 h p.2)]
      refine (hgTot.computablePred_eq (Computable.const 1)).of_eq fun p ↦ ?_
      dsimp only [gTot]; by_cases hp : p.1 ∈ I <;> simp [hp, Set.indicator]
    have hU : ComputablePred fun p : ℕ × ℕ ↦ p.1 ∈ I ∧ p.2 ∈ Set.range (ι_emb p.1) :=
      (computablePred_comp hD (Computable.fst.pair
        (primrec₂_eqAtomCode.to_comp.comp Computable.snd Computable.snd))).of_eq fun _ ↦ by simp
    exact ⟨hI, hU, hD⟩

/-- Two-code $s$-$m$-$n$ equivalence for `IsUniformlyComputableFamilyOn`. -/
theorem isUniformlyComputableFamilyOn_iff_exists_pair_codes {L : Language.{0, 0}}
    [ComputableLanguage L] (I : Set ℕ) (M : ℕ → Type*) (ι_emb : ∀ i, M i ↪ ℕ)
    [∀ i, L.Structure (M i)] :
    IsUniformlyComputableFamilyOn L I M ι_emb ↔
      ComputablePred (· ∈ I) ∧
      ∃ fU fD : ℕ → Nat.Partrec.Code, Computable fU ∧ Computable fD ∧
        ∀ i ∈ I,
          (∀ x : ℕ, (fU i).eval x = Part.some ((Set.range (ι_emb i)).indicator 1 x)) ∧
          (∀ c : ℕ, (fD i).eval c = Part.some ((atomicDiagramOn L (ι_emb i)).indicator 1 c)) := by
  classical
  rw [isUniformlyComputableFamilyOn_iff_exists_code]
  refine and_congr_right fun hI ↦ ⟨?_, ?_⟩
  · rintro ⟨fD, hfD, hspec⟩
    let gU : ℕ →. ℕ := fun z ↦
      bif decide (z.unpair.1 ∈ I) then
        (fD z.unpair.1).eval (eqAtomCode z.unpair.2 z.unpair.2)
      else Part.some 0
    have hgU : Nat.Partrec gU := Partrec.nat_iff.mp <|
      Partrec.cond (hI.decide.comp (Computable.fst.comp Computable.unpair))
        (Nat.Partrec.Code.eval_part.comp (hfD.comp (Computable.fst.comp Computable.unpair))
          (primrec₂_eqAtomCode.to_comp.comp (Computable.snd.comp Computable.unpair)
            (Computable.snd.comp Computable.unpair)))
        (Computable.const 0).partrec
    obtain ⟨cU, hcU⟩ := Nat.Partrec.Code.exists_code.mp hgU
    refine ⟨cU.curry, fD,
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cU) Primrec.id).to_comp,
      hfD, fun i hi ↦ ⟨fun x ↦ ?_, fun c ↦ hspec i hi c⟩⟩
    rw [Nat.Partrec.Code.eval_curry]
    refine (congrFun hcU (Nat.pair i x)).trans ?_
    simp only [gU, Nat.unpair_pair, decide_eq_true hi, Bool.cond_true, hspec i hi]
    congr 1; by_cases hx : x ∈ Set.range (ι_emb i) <;> simp [hx]
  · rintro ⟨_, fD, _, hfD, hspec⟩
    exact ⟨fD, hfD, fun i hi c ↦ (hspec i hi).2 c⟩

/-- Disjoint indexed sum of a family of first-order languages `L_fam : ι → Language.{0, 0}`. -/
def indexedSumLanguage {ι : Type} (L_fam : ι → Language.{0, 0}) : Language.{0, 0} where
  Functions n := Σ i : ι, (L_fam i).Functions n
  Relations n := Σ i : ι, (L_fam i).Relations n

instance instIsRelationalIndexedSumLanguage {ι : Type} (L_fam : ι → Language.{0, 0})
    [h : ∀ i, (L_fam i).IsRelational] : (indexedSumLanguage L_fam).IsRelational :=
  fun n ↦ ⟨fun ⟨i, f⟩ ↦ @IsEmpty.false _ (h i n) f⟩

/-- A family `L_fam : ι → Language.{0, 0}` over `[Primcodable ι]` with uniformly computable
function/relation encodings and combined symbol ranges. -/
class ComputableLanguageFamily {ι : Type} [Primcodable ι] (L_fam : ι → Language.{0, 0}) where
  /-- Uniform function encoding at index `i`. -/
  encodeFunc : ∀ (i : ι) {n : ℕ}, (L_fam i).Functions n → ℕ
  /-- Injectivity of `encodeFunc`. -/
  encodeFunc_injective : ∀ (i : ι) {n : ℕ}, Function.Injective (encodeFunc i (n := n))
  /-- Uniform relation encoding at index `i`. -/
  encodeRel : ∀ (i : ι) {n : ℕ}, (L_fam i).Relations n → ℕ
  /-- Injectivity of `encodeRel`. -/
  encodeRel_injective : ∀ (i : ι) {n : ℕ}, Function.Injective (encodeRel i (n := n))
  /-- Computability of combined function code range. -/
  computablePred_funcRange :
    ComputablePred fun p : ι × ℕ × ℕ ↦ ∃ f : (L_fam p.1).Functions p.2.1, encodeFunc p.1 f = p.2.2
  /-- Computability of combined relation code range. -/
  computablePred_relRange :
    ComputablePred fun p : ι × ℕ × ℕ ↦ ∃ r : (L_fam p.1).Relations p.2.1, encodeRel p.1 r = p.2.2

@[no_expose]
instance instComputableLanguageFamilyConst {ι : Type} [Primcodable ι] (L : Language.{0, 0})
    [ComputableLanguage L] : ComputableLanguageFamily (fun _ : ι ↦ L) where
  encodeFunc _ := ComputableLanguage.encodeFunc
  encodeFunc_injective _ := @ComputableLanguage.encodeFunc_injective L _
  encodeRel _ := ComputableLanguage.encodeRel
  encodeRel_injective _ := @ComputableLanguage.encodeRel_injective L _
  computablePred_funcRange := computablePred_comp (computablePred_funcRange L) Computable.snd
  computablePred_relRange := computablePred_comp (computablePred_relRange L) Computable.snd

private lemma computablePred_indexedSumRange {ι : Type} [Primcodable ι]
    (F : ι → ℕ → Type) (enc : ∀ (i : ι) (n : ℕ), F i n → ℕ)
    (hrange : ComputablePred fun p : ι × ℕ × ℕ ↦ ∃ s : F p.1 p.2.1, enc p.1 p.2.1 s = p.2.2) :
    ComputablePred fun p : ℕ × ℕ ↦
      ∃ s : Σ i : ι, F i p.1, Nat.pair (Encodable.encode s.1) (enc s.1 p.1 s.2) = p.2 := by
  classical
  have hbody : ComputablePred fun q : (ℕ × ℕ) × ι ↦
      Encodable.encode q.2 = q.1.2.unpair.1 ∧
      ∃ s : F q.2 q.1.1, enc q.2 q.1.1 s = q.1.2.unpair.2 :=
    computablePred_and
      ((Computable.encode.comp Computable.snd).computablePred_eq
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))
      (computablePred_comp hrange (Computable.snd.pair ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))))
  let g : ℕ × ℕ → Bool := fun p ↦ Option.casesOn (Encodable.decode (α := ι) p.2.unpair.1)
    false fun i ↦ decide (Encodable.encode i = p.2.unpair.1 ∧
      ∃ s : F i p.1, enc i p.1 s = p.2.unpair.2)
  have hg : Computable g := Computable.option_casesOn
    (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    (Computable.const false) (hbody.decide.comp (Computable.fst.pair Computable.snd)).to₂
  refine (hg.computablePred_eq (Computable.const true)).of_eq fun p ↦ ?_
  dsimp only [g]
  cases hd : Encodable.decode (α := ι) p.2.unpair.1 with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro ⟨i, s⟩ hs
    have h1 : Encodable.encode i = p.2.unpair.1 := by simp [← hs]
    rw [← h1, Encodable.encodek] at hd; cases hd
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hi, s, hs⟩; exact ⟨⟨i, s⟩, by dsimp; rw [hi, hs, Nat.pair_unpair]⟩
    · rintro ⟨⟨j, s⟩, hj⟩
      have h1 : Encodable.encode j = p.2.unpair.1 := by simp [← hj]
      have h2 : enc j p.1 s = p.2.unpair.2 := by simp [← hj]
      rw [← h1, Encodable.encodek] at hd
      obtain rfl : j = i := Option.some.inj hd
      exact ⟨h1, s, h2⟩

@[no_expose]
instance instComputableLanguageIndexedSumLanguage {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [hFam : ComputableLanguageFamily L_fam] :
    ComputableLanguage (indexedSumLanguage L_fam) where
  encodeFunc {n} s := Nat.pair (Encodable.encode s.1) (hFam.encodeFunc s.1 s.2)
  encodeFunc_injective {n} := by
    rintro ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h; simp only [Nat.pair_eq_pair] at h
    obtain rfl : i₁ = i₂ := Encodable.encode_injective h.1
    exact congrArg (Sigma.mk i₁) (hFam.encodeFunc_injective i₁ h.2)
  encodeRel {n} s := Nat.pair (Encodable.encode s.1) (hFam.encodeRel s.1 s.2)
  encodeRel_injective {n} := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h; simp only [Nat.pair_eq_pair] at h
    obtain rfl : i₁ = i₂ := Encodable.encode_injective h.1
    exact congrArg (Sigma.mk i₁) (hFam.encodeRel_injective i₁ h.2)
  computablePred_funcRange :=
    computablePred_indexedSumRange (fun i n ↦ (L_fam i).Functions n)
      (fun i _ f ↦ hFam.encodeFunc i f) hFam.computablePred_funcRange
  computablePred_relRange :=
    computablePred_indexedSumRange (fun i n ↦ (L_fam i).Relations n)
      (fun i _ r ↦ hFam.encodeRel i r) hFam.computablePred_relRange

end UniformFamilies

end FirstOrder.Language

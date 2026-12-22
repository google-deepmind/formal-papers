module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap

/-!
# Multi-Sorted Directed Systems, Colimits, and Fragment Preservation

This module constructs directed systems (`IsMSDirectedSystem`) and directed colimits
(`MSDirectLimit`) of multi-sorted `L`-structures along `L`-embeddings over an arbitrary sort type
`S : Type w` (allowing empty sort carriers unconditionally), establishes the universal property and
back-and-forth `ℕ`-chain colimit isomorphism, proves the Tarski-Vaught elementary colimit theorem
(`MSDirectLimit.ofElementary`), and proves existential reflection and universal-existential
($\forall\exists$) cofinal and global preservation along directed colimits.

## Main declarations

- `FirstOrder.MSLanguage.IsMSDirectedSystem`, `FirstOrder.MSLanguage.natChainEmbedding`:
  directed system predicate for multi-sorted `L`-embeddings and `ℕ`-chain embeddings.
- `FirstOrder.MSLanguage.MSDirectLimit`, `FirstOrder.MSLanguage.MSDirectLimit.of`,
  `FirstOrder.MSLanguage.MSDirectLimit.lift`, `FirstOrder.MSLanguage.MSDirectLimit.lift_comp_of`,
  `FirstOrder.MSLanguage.MSDirectLimit.lift_unique`,
  `FirstOrder.MSLanguage.MSDirectLimit.intertwinedNatChainEquiv`: multi-sorted directed colimit
  structure, canonical stage embeddings, universal lift, and intertwined `ℕ`-chain isomorphism.
- `FirstOrder.MSLanguage.MSDirectLimit.ofElementary`: Tarski-Vaught elementary colimit theorem.
- `FirstOrder.MSLanguage.MSDirectLimit.realize_of_isExistential_iff`,
  `FirstOrder.MSLanguage.MSDirectLimit.realize_of_isUniversalExistential_of_cofinal`,
  `FirstOrder.MSLanguage.MSDirectLimit.realize_of_isUniversalExistential`: existential reflection
  and $\forall\exists$ preservation along directed colimits.
-/

@[expose] public section

section DirectedColimits

/- Explicit universe variables parameterize symbol, sort, index, and carrier universes. -/
universe u v w z₀ w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Compatibility predicate asserting that a family of multi-sorted `L`-embeddings
`f : ∀ i j, i ≤ j → G i ↪[L] G j` over a preordered index type `ι` forms a directed system
(identity on `i ≤ i` and functorial under composition `i ≤ j ≤ k`). -/
def IsMSDirectedSystem (L : MSLanguage.{u, v, w} S) {ι : Type z₀} [Preorder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) : Prop :=
  (∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
      f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x)

/-- Definitional characterization of `IsMSDirectedSystem`. -/
lemma isMSDirectedSystem_def {ι : Type z₀} [Preorder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) :
    IsMSDirectedSystem L G f ↔
      (∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
          f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x) := Iff.rfl

/-- `IsMSDirectedSystem` unfolds to reflexivity and transitivity of the transition embeddings. -/
@[grind =] lemma isMSDirectedSystem_iff {ι : Type z₀} [Preorder ι]
    {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i ↪[L] G j} :
    IsMSDirectedSystem L G f ↔
      (∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
          f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x) := Iff.rfl

/-- Canonical `ℕ`-chain transition embeddings built recursively from one-step embeddings
`step : ∀ n, G n ↪[L] G (n + 1)`. -/
def natChainEmbedding {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n ↪[L] G (n + 1)) (m n : ℕ) (h : m ≤ n) : G m ↪[L] G n :=
  Nat.leRecOn h (@fun k g ↦ (step k).comp g) (Embedding.refl L _)

/-- Definitional unfolding of `natChainEmbedding`. -/
lemma natChainEmbedding_def {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n ↪[L] G (n + 1)) (m n : ℕ) (h : m ≤ n) :
    natChainEmbedding step m n h =
      Nat.leRecOn h (@fun k g ↦ (step k).comp g) (Embedding.refl L _) := rfl

/-- The diagonal transition embedding `natChainEmbedding step n n` is `Embedding.refl`. -/
@[simp, grind =] lemma natChainEmbedding_refl {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n ↪[L] G (n + 1)) (n : ℕ) :
    natChainEmbedding step n n (le_refl n) = Embedding.refl L (G n) := by
  simp [natChainEmbedding, Nat.leRecOn_self]

/-- Advancing `natChainEmbedding step m n` by one step composes with `step n`. -/
@[simp] lemma natChainEmbedding_succ {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n ↪[L] G (n + 1)) {m n : ℕ} (h : m ≤ n) :
    natChainEmbedding step m (n + 1) (Nat.le_succ_of_le h) =
      (step n).comp (natChainEmbedding step m n h) := by
  simp [natChainEmbedding, Nat.leRecOn_succ h]

/-- `natChainEmbedding step` always forms a directed system over `ℕ`. -/
lemma isMSDirectedSystem_natChainEmbedding {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n ↪[L] G (n + 1)) :
    IsMSDirectedSystem L G (natChainEmbedding step) := by
  refine ⟨fun i hii s x ↦ by simp, fun i j k hij hjk s x ↦ ?_⟩
  induction hjk with
  | refl => simp
  | @step l hjl ih =>
    have hjl' : j ≤ l := hjl
    have htr : hij.trans (Nat.le_succ_of_le hjl') = Nat.le_succ_of_le (hij.trans hjl') := rfl
    rw [htr, natChainEmbedding_succ step hjl', natChainEmbedding_succ step (hij.trans hjl'),
      Embedding.comp_apply, Embedding.comp_apply, ih]

/-- Setoid gluing elements `(i, x)` and `(j, y)` of sort `s` along a directed system `(G, f)`. -/
@[instance_reducible]
def msDirectLimitSetoid {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f) (s : S) :
    Setoid (Σ i : ι, G i s) where
  r p q := ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), f p.1 k hpk s p.2 = f q.1 k hqk s q.2
  iseqv :=
    ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩,
      fun ⟨k, hpk, hqk, heq⟩ ↦ ⟨k, hqk, hpk, heq.symm⟩,
      fun {p q r} ⟨k₁, hpk₁, hqk₁, heq₁⟩ ⟨k₂, hqk₂, hrk₂, heq₂⟩ ↦ by
        obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) k₁ k₂
        refine ⟨k, hpk₁.trans hk₁, hrk₂.trans hk₂, ?_⟩
        rw [← hf.2 p.1 k₁ k hpk₁ hk₁, heq₁, hf.2 q.1 k₁ k hqk₁ hk₁,
          ← hf.2 q.1 k₂ k hqk₂ hk₂, heq₂, hf.2 r.1 k₂ k hrk₂ hk₂]⟩

/-- Definitional characterization of the equivalence relation in `msDirectLimitSetoid`. -/
lemma msDirectLimitSetoid_def {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f) (s : S)
    (p q : Σ i : ι, G i s) :
    (msDirectLimitSetoid G f hf s).r p q ↔
      ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), f p.1 k hpk s p.2 = f q.1 k hqk s q.2 := Iff.rfl

/-- Sort-indexed carrier family of the directed colimit of a multi-sorted directed system `(G, f)`
(allowing empty sort carriers unconditionally). -/
def MSDirectLimit {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f) (s : S) :
    Type (max z₀ w₁) :=
  Quotient (msDirectLimitSetoid G f hf s)

/-- Definitional unfolding of `MSDirectLimit`. -/
lemma msDirectLimit_def {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f) (s : S) :
    MSDirectLimit G f hf s = Quotient (msDirectLimitSetoid G f hf s) := rfl

namespace MSDirectLimit

variable {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
  {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
  {f : ∀ i j, i ≤ j → G i ↪[L] G j} (hf : IsMSDirectedSystem L G f)

/-- Raw stage map sending `x : G i s` to its equivalence class in `MSDirectLimit G f hf s`. -/
def ofStage (i : ι) (s : S) (x : G i s) : MSDirectLimit G f hf s :=
  Quotient.mk (msDirectLimitSetoid G f hf s) ⟨i, x⟩

/-- Definitional unfolding of `MSDirectLimit.ofStage`. -/
lemma ofStage_def (i : ι) (s : S) (x : G i s) :
    ofStage hf i s x = Quotient.mk (msDirectLimitSetoid G f hf s) ⟨i, x⟩ := rfl

/-- Transition embeddings commute with the raw stage maps `ofStage`. -/
@[simp, grind =] lemma ofStage_map {i j : ι} (hij : i ≤ j) (s : S) (x : G i s) :
    ofStage hf j s (f i j hij s x) = ofStage hf i s x :=
  Quotient.sound ⟨j, le_rfl, hij, hf.1 j le_rfl s _⟩

/-- Two elements from stages `i` and `j` agree in `MSDirectLimit` if and only if they have a common
image at some later stage `k`. -/
@[grind =] lemma ofStage_eq_ofStage_iff {i j : ι} {s : S} {x : G i s} {y : G j s} :
    ofStage hf i s x = ofStage hf j s y ↔
      ∃ (k : ι) (hik : i ≤ k) (hjk : j ≤ k), f i k hik s x = f j k hjk s y :=
  Quotient.eq

/-- Each stage map `ofStage hf i s` is injective. -/
lemma ofStage_injective (i : ι) (s : S) : Function.Injective (ofStage hf i s) := by
  intro x y hxy
  obtain ⟨k, hik₁, hik₂, heq⟩ := (ofStage_eq_ofStage_iff hf).mp hxy
  have hsame : f i k hik₁ s y = f i k hik₂ s y := rfl
  rw [← hsame] at heq
  exact (f i k hik₁).injective s heq

/-- Every element of `MSDirectLimit G f hf s` arises from some stage `i : ι`. -/
lemma exists_ofStage (s : S) (z : MSDirectLimit G f hf s) :
    ∃ (i : ι) (x : G i s), ofStage hf i s x = z := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨i, x, rfl⟩

/-- Any finite tuple of elements in `MSDirectLimit G f hf` over `[Nonempty ι]` comes from a common
stage `i : ι`. -/
theorem exists_common_stage_fin [Nonempty ι] :
    ∀ {n : ℕ} {σ : Fin n → S} (xs : ∀ l, MSDirectLimit G f hf (σ l)),
      ∃ (i : ι) (ys : ∀ l, G i (σ l)), ∀ l, ofStage hf i (σ l) (ys l) = xs l
  | 0, _, _ =>
    let ⟨i₀⟩ := ‹Nonempty ι›
    ⟨i₀, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
  | n + 1, σ, xs => by
    obtain ⟨i₀, y₀, hy₀⟩ := exists_ofStage hf (σ 0) (xs 0)
    obtain ⟨i₁, ys₁, hys₁⟩ := exists_common_stage_fin (σ := fun l ↦ σ l.succ) (fun l ↦ xs l.succ)
    obtain ⟨i, hi₀, hi₁⟩ := directed_of (· ≤ ·) i₀ i₁
    refine ⟨i, Fin.cases (f i₀ i hi₀ (σ 0) y₀) (fun l ↦ f i₁ i hi₁ (σ l.succ) (ys₁ l)),
      Fin.cases ?_ fun l ↦ ?_⟩
    · simp [hy₀]
    · simp [hys₁ l]

/-- Any valuation on `BVar Δ` in `MSDirectLimit G f hf` over `[Nonempty ι]` comes from a common
stage `i : ι`. -/
theorem exists_common_stage_bvar [Nonempty ι] :
    ∀ {Δ : List S} (xs : ∀ s, BVar Δ s → MSDirectLimit G f hf s),
      ∃ (i : ι) (ys : ∀ s, BVar Δ s → G i s), ∀ s u, ofStage hf i s (ys s u) = xs s u
  | [], _ =>
    let ⟨i₀⟩ := ‹Nonempty ι›
    Exists.intro i₀ (Exists.intro (fun _ u ↦ by cases u) (fun _ u ↦ by cases u))
  | s₀ :: Δ, xs => by
    obtain ⟨i₀, y₀, hy₀⟩ := exists_ofStage hf s₀ (xs s₀ .zero)
    obtain ⟨i₁, ys₁, hys₁⟩ := exists_common_stage_bvar (Δ := Δ) (fun s u ↦ xs s (.succ u))
    obtain ⟨i, hi₀, hi₁⟩ := directed_of (· ≤ ·) i₀ i₁
    refine ⟨i, fun s u ↦ match u with
      | .zero => f i₀ i hi₀ s₀ y₀
      | .succ w => f i₁ i hi₁ s (ys₁ s w), fun s u ↦ ?_⟩
    cases u with
    | zero => simp [hy₀]
    | succ w => simp [hys₁ s w]

/- Global `MSStructure` instance on `MSDirectLimit G f hf` over `[Nonempty ι]`. -/
/-- Canonical multi-sorted `L`-structure on the directed colimit `MSDirectLimit G f hf` of a
nonempty directed system `(G, f)`. -/
noncomputable instance instMSStructure [Nonempty ι] :
    L.MSStructure (MSDirectLimit G f hf) where
  funMap {n σ s} fn xs := by
    classical
    let st := Classical.choose (exists_common_stage_fin hf xs)
    let ys := Classical.choose (Classical.choose_spec (exists_common_stage_fin hf xs))
    exact ofStage hf st s (MSStructure.funMap fn ys)
  relMap {n σ} R :=
    { xs | ∃ (i : ι) (ys : ∀ l, G i (σ l)),
        (∀ l, ofStage hf i (σ l) (ys l) = xs l) ∧ ys ∈ MSStructure.relMap R }

private lemma exists_upper_bound_fin {n : ℕ} (st i : ι) (ks : Fin n → ι) :
    ∃ m : ι, st ≤ m ∧ i ≤ m ∧ ∀ l : Fin n, ks l ≤ m := by
  obtain ⟨m₀, hst₀, hi₀⟩ := directed_of (· ≤ ·) st i
  have hfin : ∀ L_fin : List (Fin n), ∃ m : ι, m₀ ≤ m ∧ ∀ l ∈ L_fin, ks l ≤ m := by
    intro L_fin
    induction L_fin with
    | nil => exact ⟨m₀, le_rfl, fun _ hl ↦ nomatch hl⟩
    | cons l₀ tail ih =>
      obtain ⟨m₁, hm₀₁, htail⟩ := ih
      obtain ⟨m₂, hm₁₂, hkl⟩ := directed_of (· ≤ ·) m₁ (ks l₀)
      exact ⟨m₂, hm₀₁.trans hm₁₂, fun l hl ↦
        (List.mem_cons.mp hl).elim (· ▸ hkl) fun ht ↦ (htail l ht).trans hm₁₂⟩
  obtain ⟨m, hm₀m, hall⟩ := hfin (List.finRange n)
  exact ⟨m, hst₀.trans hm₀m, hi₀.trans hm₀m, fun l ↦ hall l (List.mem_finRange l)⟩

/-- Interpreting a function symbol on stage-`i` elements in `MSDirectLimit` agrees with applying
`funMap` at stage `i`. -/
@[simp] lemma funMap_ofStage [Nonempty ι] (i : ι) {n : ℕ} {σ : Fin n → S} {s : S}
    (fn : L.Functions n σ s) (ys : ∀ l, G i (σ l)) :
    MSStructure.funMap (M := MSDirectLimit G f hf) fn (fun l ↦ ofStage hf i (σ l) (ys l)) =
      ofStage hf i s (MSStructure.funMap fn ys) := by
  classical
  let xs : ∀ l, MSDirectLimit G f hf (σ l) := fun l ↦ ofStage hf i (σ l) (ys l)
  let st := Classical.choose (exists_common_stage_fin hf xs)
  let zs := Classical.choose (Classical.choose_spec (exists_common_stage_fin hf xs))
  have hzs : ∀ l, ofStage hf st (σ l) (zs l) = ofStage hf i (σ l) (ys l) :=
    Classical.choose_spec (Classical.choose_spec (exists_common_stage_fin hf xs))
  dsimp only [MSStructure.funMap, instMSStructure]
  choose ks hstk hiks heqs using fun l ↦ (ofStage_eq_ofStage_iff hf).mp (hzs l)
  obtain ⟨m, hstm, him, hksm⟩ := exists_upper_bound_fin st i ks
  rw [← ofStage_map hf hstm, ← ofStage_map hf him, (f st m hstm).map_fun, (f i m him).map_fun]
  congr 1; congr 1; funext l
  rw [← hf.2 st (ks l) m (hstk l) (hksm l), heqs l, hf.2 i (ks l) m (hiks l) (hksm l)]

/-- A tuple of stage-`i` elements satisfies a relation symbol in `MSDirectLimit` if and only if it
satisfies that relation symbol at stage `i`. -/
@[simp] lemma relMap_ofStage_iff [Nonempty ι] (i : ι) {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) (ys : ∀ l, G i (σ l)) :
    (fun l ↦ ofStage hf i (σ l) (ys l)) ∈ MSStructure.relMap (M := MSDirectLimit G f hf) R ↔
      ys ∈ MSStructure.relMap R := by
  refine ⟨fun ⟨st, zs, hzs, hrm⟩ ↦ ?_, fun hrm ↦ ⟨i, ys, fun _ ↦ rfl, hrm⟩⟩
  choose ks hstk hiks heqs using fun l ↦ (ofStage_eq_ofStage_iff hf).mp (hzs l)
  obtain ⟨m, hstm, him, hksm⟩ := exists_upper_bound_fin st i ks
  have heq_m : (fun l ↦ f i m him (σ l) (ys l)) = (fun l ↦ f st m hstm (σ l) (zs l)) := by
    funext l
    rw [← hf.2 i (ks l) m (hiks l) (hksm l), ← heqs l, hf.2 st (ks l) m (hstk l) (hksm l)]
  rw [← (f i m him).map_rel R ys, heq_m, (f st m hstm).map_rel R zs]
  exact hrm

/-- Canonical multi-sorted `L`-embedding `G i ↪[L] MSDirectLimit G f hf` of stage `i`. -/
noncomputable def of [Nonempty ι] (i : ι) : G i ↪[L] MSDirectLimit G f hf where
  toEmbedding s := ⟨ofStage hf i s, ofStage_injective hf i s⟩
  map_fun' fn ys := (funMap_ofStage hf i fn ys).symm
  map_rel' R ys := relMap_ofStage_iff hf i R ys

/-- The underlying map of `MSDirectLimit.of hf i` is `ofStage hf i`. -/
lemma of_def [Nonempty ι] (i : ι) :
    (of hf i : ∀ s, G i s → MSDirectLimit G f hf s) = ofStage hf i := rfl

/-- Pointwise evaluation of `MSDirectLimit.of hf i`. -/
@[simp, grind =] lemma of_apply [Nonempty ι] (i : ι) (s : S) (x : G i s) :
    of hf i s x = ofStage hf i s x := rfl

/-- Transition embeddings commute with canonical colimit embeddings `MSDirectLimit.of`. -/
@[simp] lemma of_comp_map [Nonempty ι] {i j : ι} (hij : i ≤ j) :
    (of hf j).comp (f i j hij) = of hf i := by
  ext s x; exact ofStage_map hf hij s x

/-- One-step transition maps in an `ℕ`-chain commute with `ofStage`. -/
@[simp, grind =] lemma ofStage_natChainEmbedding_step {H : ℕ → S → Type w₁}
    [∀ n, L.MSStructure (H n)] (step : ∀ n : ℕ, H n ↪[L] H (n + 1))
    (n : ℕ) (s : S) (x : H n s) :
    ofStage (isMSDirectedSystem_natChainEmbedding step) (n + 1) s (step n s x) =
      ofStage (isMSDirectedSystem_natChainEmbedding step) n s x := by
  have hob : step n s x = natChainEmbedding step n (n + 1) (Nat.le_succ n) s x := by
    rw [natChainEmbedding_succ step (le_refl n), natChainEmbedding_refl]; rfl
  rw [hob, ofStage_map]

/-- Universal property of `MSDirectLimit`: compatible embeddings `g i : G i ↪[L] P` descend to a
unique `L`-embedding `MSDirectLimit G f hf ↪[L] P`. -/
noncomputable def lift [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x) :
    MSDirectLimit G f hf ↪[L] P where
  toEmbedding s :=
    { toFun := Quotient.lift (fun p : Σ i, G i s ↦ g p.1 s p.2)
        fun p q ⟨k, hpk, hqk, heq⟩ ↦ by
          rw [← hg p.1 k hpk s p.2, ← hg q.1 k hqk s q.2, heq]
      inj' := fun z₁ z₂ hz ↦ by
        obtain ⟨i₁, x₁, rfl⟩ := exists_ofStage hf s z₁
        obtain ⟨i₂, x₂, rfl⟩ := exists_ofStage hf s z₂
        obtain ⟨k, hi₁k, hi₂k⟩ := directed_of (· ≤ ·) i₁ i₂
        have hz' : g i₁ s x₁ = g i₂ s x₂ := hz
        rw [← hg i₁ k hi₁k s x₁, ← hg i₂ k hi₂k s x₂] at hz'
        exact (ofStage_eq_ofStage_iff hf).mpr ⟨k, hi₁k, hi₂k, (g k).injective s hz'⟩ }
  map_fun' {n σ s} fn xs := by
    obtain ⟨i, ys, hys⟩ := exists_common_stage_fin hf xs
    have hxs : xs = fun l ↦ of hf i (σ l) (ys l) := funext fun l ↦ (hys l).symm
    subst hxs
    rw [← (of hf i).map_fun fn ys]
    exact (g i).map_fun fn ys
  map_rel' {n σ} R xs := by
    obtain ⟨i, ys, hys⟩ := exists_common_stage_fin hf xs
    have hxs : xs = fun l ↦ of hf i (σ l) (ys l) := funext fun l ↦ (hys l).symm
    subst hxs
    exact ((g i).map_rel R ys).trans (relMap_ofStage_iff hf i R ys).symm

/-- Definitional unfolding of `MSDirectLimit.lift` on sort `s`. -/
lemma lift_def [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (s : S) :
    (lift hf g hg s : MSDirectLimit G f hf s → P s) =
      @Quotient.lift _ _ (msDirectLimitSetoid G f hf s) (fun p : Σ i, G i s ↦ g p.1 s p.2)
        (fun p q ⟨k, hpk, hqk, heq⟩ ↦ by
          rw [← hg p.1 k hpk s p.2, ← hg q.1 k hqk s q.2, heq]) := rfl

/-- Evaluating `lift hf g hg` on `ofStage hf i s x` returns `g i s x`. -/
@[simp, grind =] lemma lift_ofStage_apply [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) (s : S) (x : G i s) :
    lift hf g hg s (ofStage hf i s x) = g i s x := rfl

/-- Evaluating `lift hf g hg` on `of hf i s x` returns `g i s x`. -/
@[grind =] lemma lift_of_apply [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) (s : S) (x : G i s) :
    lift hf g hg s (of hf i s x) = g i s x := rfl

/-- Composing `lift hf g hg` with `of hf i` recovers `g i`. -/
@[simp, grind =] lemma lift_comp_of [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) :
    (lift hf g hg).comp (of hf i) = g i := by
  ext s x; rfl

/-- Two `L`-embeddings out of `MSDirectLimit G f hf` are equal whenever their compositions with
every canonical stage embedding `of hf i` agree. -/
theorem embedding_ext [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    {h₁ h₂ : MSDirectLimit G f hf ↪[L] P}
    (h : ∀ i, h₁.comp (of hf i) = h₂.comp (of hf i)) : h₁ = h₂ := by
  ext s z
  obtain ⟨i, x, rfl⟩ := exists_ofStage hf s z
  have hi : (h₁.comp (of hf i)) s x = (h₂.comp (of hf i)) s x := by rw [h i]
  exact hi

/-- Uniqueness in the universal property of `MSDirectLimit`: `lift hf g hg` is the unique
`L`-embedding out of `MSDirectLimit G f hf` factoring `g i` through `of hf i` for all `i`. -/
theorem lift_unique [Nonempty ι] {P : S → Type w₂} [L.MSStructure P]
    (g : ∀ i, G i ↪[L] P)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    {h : MSDirectLimit G f hf ↪[L] P}
    (hh : ∀ i, h.comp (of hf i) = g i) :
    h = lift hf g hg :=
  embedding_ext hf fun i ↦ (hh i).trans (lift_comp_of hf g hg i).symm

/-- Compatibility of the forward `ℕ`-chain embeddings `(of hfB n).comp (e n)` with
`natChainEmbedding fA`. -/
lemma intertwinedNatChain_fwd_comm
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (m n : ℕ) (hmn : m ≤ n) (s : S) (x : A m s) :
    ((of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n)) s
        (natChainEmbedding fA m n hmn s x) =
      ((of (isMSDirectedSystem_natChainEmbedding fB) m).comp (e m)) s x := by
  induction hmn with
  | refl => simp
  | @step k hmk ih =>
    have hmk' : m ≤ k := hmk
    have htr : Nat.le_succ_of_le hmk' = hmk.step := rfl
    rw [← htr, natChainEmbedding_succ fA hmk', Embedding.comp_apply, Embedding.comp_apply,
      ← hA k, Embedding.comp_apply, of_apply]
    have h1 : e (k + 1) s (g k s (e k s (natChainEmbedding fA m k hmk' s x))) =
        fB k s (e k s (natChainEmbedding fA m k hmk' s x)) := by
      rw [← hB k]; rfl
    rw [h1, ofStage_natChainEmbedding_step fB k s _, ← of_apply, ← Embedding.comp_apply, ih]

/-- Compatibility of the backward `ℕ`-chain embeddings `(of hfA (n + 1)).comp (g n)` with
`natChainEmbedding fB`. -/
lemma intertwinedNatChain_bwd_comm
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (m n : ℕ) (hmn : m ≤ n) (s : S) (y : B m s) :
    ((of (isMSDirectedSystem_natChainEmbedding fA) (n + 1)).comp (g n)) s
        (natChainEmbedding fB m n hmn s y) =
      ((of (isMSDirectedSystem_natChainEmbedding fA) (m + 1)).comp (g m)) s y := by
  induction hmn with
  | refl => simp
  | @step k hmk ih =>
    have hmk' : m ≤ k := hmk
    have htr : Nat.le_succ_of_le hmk' = hmk.step := rfl
    rw [← htr, natChainEmbedding_succ fB hmk', Embedding.comp_apply, Embedding.comp_apply,
      ← hB k, Embedding.comp_apply, of_apply]
    have h1 : g (k + 1) s (e (k + 1) s (g k s (natChainEmbedding fB m k hmk' s y))) =
        fA (k + 1) s (g k s (natChainEmbedding fB m k hmk' s y)) := by
      rw [← hA (k + 1)]; rfl
    rw [h1, ofStage_natChainEmbedding_step fA (k + 1) s _, ← of_apply, ← Embedding.comp_apply, ih]

/-- The backward lift is a left inverse to the forward lift on the colimit of `A`. -/
lemma intertwinedNatChain_left_inv
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (s : S) (z : MSDirectLimit A (natChainEmbedding fA)
      (isMSDirectedSystem_natChainEmbedding fA) s) :
    lift (isMSDirectedSystem_natChainEmbedding fB)
      (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fA) (n + 1)).comp (g n))
      (intertwinedNatChain_bwd_comm e g hA hB) s
      (lift (isMSDirectedSystem_natChainEmbedding fA)
        (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
        (intertwinedNatChain_fwd_comm e g hA hB) s z) = z := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage (isMSDirectedSystem_natChainEmbedding fA) s z
  rw [lift_ofStage_apply, Embedding.comp_apply, of_apply, lift_ofStage_apply,
    Embedding.comp_apply, of_apply]
  have h1 : g n s (e n s x) = fA n s x := by rw [← hA n]; rfl
  rw [h1, ofStage_natChainEmbedding_step fA n s x]

/-- The backward lift is a right inverse to the forward lift on the colimit of `B`. -/
lemma intertwinedNatChain_right_inv
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (s : S) (w : MSDirectLimit B (natChainEmbedding fB)
      (isMSDirectedSystem_natChainEmbedding fB) s) :
    lift (isMSDirectedSystem_natChainEmbedding fA)
      (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
      (intertwinedNatChain_fwd_comm e g hA hB) s
      (lift (isMSDirectedSystem_natChainEmbedding fB)
        (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fA) (n + 1)).comp (g n))
        (intertwinedNatChain_bwd_comm e g hA hB) s w) = w := by
  obtain ⟨n, y, rfl⟩ := exists_ofStage (isMSDirectedSystem_natChainEmbedding fB) s w
  rw [lift_ofStage_apply, Embedding.comp_apply, of_apply, lift_ofStage_apply,
    Embedding.comp_apply, of_apply]
  have h1 : e (n + 1) s (g n s y) = fB n s y := by rw [← hB n]; rfl
  rw [h1, ofStage_natChainEmbedding_step fB n s y]

/-- Intertwined isomorphism between colimits of two `ℕ`-chains connected by back-and-forth
`L`-embeddings `e n : A n ↪[L] B n` and `g n : B n ↪[L] A (n + 1)`, whose forward and inverse maps
are the universal lifts of `(of hfB n).comp (e n)` and `(of hfA (n + 1)).comp (g n)`. -/
noncomputable def intertwinedNatChainEquiv
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n)
    (hB : ∀ n, (e (n + 1)).comp (g n) = fB n) :
    MSDirectLimit A (natChainEmbedding fA) (isMSDirectedSystem_natChainEmbedding fA) ≃[L]
      MSDirectLimit B (natChainEmbedding fB) (isMSDirectedSystem_natChainEmbedding fB) where
  toEquiv s :=
    { toFun := lift (isMSDirectedSystem_natChainEmbedding fA)
        (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
        (intertwinedNatChain_fwd_comm e g hA hB) s
      invFun := lift (isMSDirectedSystem_natChainEmbedding fB)
        (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fA) (n + 1)).comp (g n))
        (intertwinedNatChain_bwd_comm e g hA hB) s
      left_inv := intertwinedNatChain_left_inv e g hA hB s
      right_inv := intertwinedNatChain_right_inv e g hA hB s }
  map_fun' := (lift (isMSDirectedSystem_natChainEmbedding fA)
    (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
    (intertwinedNatChain_fwd_comm e g hA hB)).map_fun'
  map_rel' := (lift (isMSDirectedSystem_natChainEmbedding fA)
    (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
    (intertwinedNatChain_fwd_comm e g hA hB)).map_rel'

/-- The underlying embedding of `intertwinedNatChainEquiv e g hA hB` equals the forward lift. -/
lemma intertwinedNatChainEquiv_def
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n) :
    (intertwinedNatChainEquiv e g hA hB).toEmbedding =
      lift (isMSDirectedSystem_natChainEmbedding fA)
        (fun n ↦ (of (isMSDirectedSystem_natChainEmbedding fB) n).comp (e n))
        (intertwinedNatChain_fwd_comm e g hA hB) := by
  ext s z; rfl

/-- Evaluating `intertwinedNatChainEquiv` at stage `n` via `ofStage` applies `e n`. -/
@[simp, grind =] lemma intertwinedNatChainEquiv_ofStage_apply
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (n : ℕ) (s : S) (x : A n s) :
    intertwinedNatChainEquiv e g hA hB s
        (ofStage (isMSDirectedSystem_natChainEmbedding fA) n s x) =
      ofStage (isMSDirectedSystem_natChainEmbedding fB) n s (e n s x) := rfl

/-- Evaluating `intertwinedNatChainEquiv` at stage `n` via `of` applies `e n`. -/
@[grind =] lemma intertwinedNatChainEquiv_of_apply
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (n : ℕ) (s : S) (x : A n s) :
    intertwinedNatChainEquiv e g hA hB s
        (of (isMSDirectedSystem_natChainEmbedding fA) n s x) =
      of (isMSDirectedSystem_natChainEmbedding fB) n s (e n s x) := rfl

/-- Evaluating the inverse of `intertwinedNatChainEquiv` at stage `n` via `ofStage` applies
`g n`. -/
@[simp, grind =] lemma intertwinedNatChainEquiv_symm_ofStage_apply
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (n : ℕ) (s : S) (y : B n s) :
    (intertwinedNatChainEquiv e g hA hB).symm s
        (ofStage (isMSDirectedSystem_natChainEmbedding fB) n s y) =
      ofStage (isMSDirectedSystem_natChainEmbedding fA) (n + 1) s (g n s y) := rfl

/-- Evaluating the inverse of `intertwinedNatChainEquiv` at stage `n` via `of` applies `g n`. -/
@[grind =] lemma intertwinedNatChainEquiv_symm_of_apply
    {A : ℕ → S → Type w₁} {B : ℕ → S → Type w₂}
    [∀ n, L.MSStructure (A n)] [∀ n, L.MSStructure (B n)]
    {fA : ∀ n : ℕ, A n ↪[L] A (n + 1)} {fB : ∀ n : ℕ, B n ↪[L] B (n + 1)}
    (e : ∀ n : ℕ, A n ↪[L] B n) (g : ∀ n : ℕ, B n ↪[L] A (n + 1))
    (hA : ∀ n, (g n).comp (e n) = fA n) (hB : ∀ n, (e (n + 1)).comp (g n) = fB n)
    (n : ℕ) (s : S) (y : B n s) :
    (intertwinedNatChainEquiv e g hA hB).symm s
        (of (isMSDirectedSystem_natChainEmbedding fB) n s y) =
      of (isMSDirectedSystem_natChainEmbedding fA) (n + 1) s (g n s y) := rfl

/-- **Tarski-Vaught Elementary Colimit Theorem**: if every transition embedding `f i j hij` in a
nonempty directed system `(G, f)` is elementary (preserves all formulas), then every canonical
colimit embedding `of hf i : G i ↪[L] MSDirectLimit G f hf` upgrades to an elementary embedding
`G i ↪ₑ[L] MSDirectLimit G f hf`. -/
noncomputable def ofElementary [Nonempty ι]
    (helem : ∀ i j (hij : i ≤ j) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → G i s),
      φ.Realize (fun s u ↦ f i j hij s (v s u)) ↔ φ.Realize v)
    (i : ι) : G i ↪ₑ[L] MSDirectLimit G f hf where
  toFun := of hf i
  map_formula' := by
    have hbd : ∀ {Δ Γ : List S} (φ : L.MSBoundedFormula (BVar Δ) Γ) (j : ι)
        (v : ∀ s, BVar Δ s → G j s) (xs : ∀ ⦃s⦄, BVar Γ s → G j s),
        φ.Realize (M := MSDirectLimit G f hf)
          (fun s u ↦ of hf j s (v s u)) (fun ⦃s⦄ u ↦ of hf j s (xs u)) ↔
        φ.Realize (M := G j) v xs := by
      intro Δ Γ φ
      induction φ with
      | falsum => intros; rfl
      | equal t₁ t₂ =>
        intro j v xs
        exact (of hf j).realize_of_isQF (MSBoundedFormula.isAtomic_equal t₁ t₂).isQF v xs
      | rel R ts =>
        intro j v xs
        exact (of hf j).realize_of_isQF (MSBoundedFormula.isAtomic_rel R ts).isQF v xs
      | imp _ _ ih₁ ih₂ =>
        intro j v xs
        exact imp_congr (ih₁ j v xs) (ih₂ j v xs)
      | @all Γ' s₀ θ ih =>
        intro j v xs
        simp only [MSBoundedFormula.realize_all]
        refine ⟨fun h a ↦ (ih j v (BVar.cons a xs)).mp ?_, fun h b_lim ↦ ?_⟩
        · rw [BVar.comp_cons (fun s x ↦ of hf j s x) a xs]; exact h (of hf j s₀ a)
        · obtain ⟨j_b, b₀, rfl⟩ := exists_ofStage hf s₀ b_lim
          obtain ⟨k, hjk, hj_bk⟩ := directed_of (· ≤ ·) j j_b
          let f_jk : G j ↪ₑ[L] G k := ⟨f j k hjk, fun ψ w ↦ helem j k hjk ψ w⟩
          have hk_all : (θ.all s₀).Realize (M := G k)
              (fun s u ↦ f j k hjk s (v s u)) (fun ⦃s⦄ u ↦ f j k hjk s (xs u)) :=
            (f_jk.map_boundedFormula (θ.all s₀) v xs).mpr h
          have hk_b := hk_all (f j_b k hj_bk s₀ b₀)
          have h_lim := (ih k (fun s u ↦ f j k hjk s (v s u))
            (BVar.cons (f j_b k hj_bk s₀ b₀) (fun ⦃s⦄ u ↦ f j k hjk s (xs u)))).mpr hk_b
          refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) h_lim
          · funext s u; exact ofStage_map hf hjk s (v s u)
          · funext s u; cases u with
            | zero => exact ofStage_map hf hj_bk s₀ b₀
            | succ w => exact ofStage_map hf hjk s (xs w)
    intro Δ φ v
    have h0 := hbd φ i v BVar.elimNil
    rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ of hf i s (BVar.elimNil u))] at h0

/-- The underlying map of `MSDirectLimit.ofElementary` is `of hf i`. -/
lemma ofElementary_def [Nonempty ι]
    (helem : ∀ i j (hij : i ≤ j) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → G i s),
      φ.Realize (fun s u ↦ f i j hij s (v s u)) ↔ φ.Realize v)
    (i : ι) :
    (ofElementary hf helem i : ∀ s, G i s → MSDirectLimit G f hf s) = of hf i := rfl

/-- Pointwise evaluation of `MSDirectLimit.ofElementary`. -/
@[simp, grind =] lemma ofElementary_apply [Nonempty ι]
    (helem : ∀ i j (hij : i ≤ j) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → G i s),
      φ.Realize (fun s u ↦ f i j hij s (v s u)) ↔ φ.Realize v)
    (i : ι) (s : S) (x : G i s) :
    ofElementary hf helem i s x = of hf i s x := rfl

/-- **Existential Reflection along Directed Colimits**: an existential bounded formula `φ` holds in
`MSDirectLimit G f hf` at parameters from stage `i` if and only if it holds in some stage
`j ≥ i`. -/
theorem realize_of_isExistential_iff [Nonempty ι] {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsExistential) (i : ι)
    (v : ∀ s, α s → G i s) (xs : ∀ ⦃s⦄, BVar Γ s → G i s) :
    φ.Realize (M := MSDirectLimit G f hf)
        (fun s a ↦ of hf i s (v s a)) (fun ⦃s⦄ u ↦ of hf i s (xs u)) ↔
      ∃ (j : ι) (hij : i ≤ j),
        φ.Realize (M := G j) (fun s a ↦ f i j hij s (v s a)) (fun ⦃s⦄ u ↦ f i j hij s (xs u)) := by
  refine ⟨?_, fun ⟨j, hij, hj⟩ ↦ ?_⟩
  · induction hφ generalizing i with
    | of_isQF hq =>
      intro h
      exact ⟨i, le_rfl, by
        simpa [hf.1 i le_rfl] using ((of hf i).realize_of_isQF hq v xs).mp h⟩
    | bot => intro h; exact False.elim h
    | top => intro _; exact ⟨i, le_rfl, by simp⟩
    | inf h₁ h₂ ih₁ ih₂ =>
      intro hr
      rw [MSBoundedFormula.realize_inf] at hr
      obtain ⟨j₁, hij₁, hj₁⟩ := ih₁ i v xs hr.1
      obtain ⟨j₂, hij₂, hj₂⟩ := ih₂ i v xs hr.2
      obtain ⟨k, hj₁k, hj₂k⟩ := directed_of (· ≤ ·) j₁ j₂
      refine ⟨k, hij₁.trans hj₁k, ?_⟩
      rw [MSBoundedFormula.realize_inf]
      refine ⟨?_, ?_⟩
      · have h' := (f j₁ k hj₁k).realize_of_isExistential h₁ _ _ hj₁
        simpa [hf.2 i j₁ k hij₁ hj₁k] using h'
      · have h' := (f j₂ k hj₂k).realize_of_isExistential h₂ _ _ hj₂
        simpa [hf.2 i j₂ k hij₂ hj₂k] using h'
    | sup _ _ ih₁ ih₂ =>
      intro hr
      rw [MSBoundedFormula.realize_sup] at hr
      rcases hr with hr₁ | hr₂
      · obtain ⟨j, hij, hj⟩ := ih₁ i v xs hr₁
        exact ⟨j, hij, MSBoundedFormula.realize_sup.mpr (Or.inl hj)⟩
      · obtain ⟨j, hij, hj⟩ := ih₂ i v xs hr₂
        exact ⟨j, hij, MSBoundedFormula.realize_sup.mpr (Or.inr hj)⟩
    | @ex Γ' s₀ θ _ ih =>
      intro hr
      rw [MSBoundedFormula.realize_ex] at hr
      obtain ⟨a_lim, ha_lim⟩ := hr
      obtain ⟨i_a, a₀, rfl⟩ := exists_ofStage hf s₀ a_lim
      obtain ⟨k, hik, hi_ak⟩ := directed_of (· ≤ ·) i i_a
      let v_k : ∀ s, α s → G k s := fun s a ↦ f i k hik s (v s a)
      let xs_k : ∀ ⦃s⦄, BVar (s₀ :: Γ') s → G k s :=
        BVar.cons (f i_a k hi_ak s₀ a₀) (fun ⦃s⦄ u ↦ f i k hik s (xs u))
      have ha_k : θ.Realize (M := MSDirectLimit G f hf)
          (fun s a ↦ of hf k s (v_k s a)) (fun ⦃s⦄ u ↦ of hf k s (xs_k u)) := by
        refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) ha_lim
        · funext s a; exact (ofStage_map hf hik s (v s a)).symm
        · funext s u; cases u with
          | zero => exact (ofStage_map hf hi_ak s₀ a₀).symm
          | succ w => exact (ofStage_map hf hik s (xs w)).symm
      obtain ⟨j, hkj, hj⟩ := ih k v_k xs_k ha_k
      refine ⟨j, hik.trans hkj, MSBoundedFormula.realize_ex.mpr
        ⟨f k j hkj s₀ (f i_a k hi_ak s₀ a₀), ?_⟩⟩
      refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) hj
      · funext s a; exact hf.2 i k j hik hkj s (v s a)
      · funext s u; cases u with
        | zero => rfl
        | succ w => exact hf.2 i k j hik hkj s (xs w)
  · have h' := (of hf j).realize_of_isExistential hφ _ _ hj
    refine Eq.mp (congrArg₂ φ.Realize ?_ ?_) h'
    · funext s a; exact ofStage_map hf hij s (v s a)
    · funext s u; exact ofStage_map hf hij s (xs u)

/-- **Cofinal Preservation of $\forall\exists$ Formulas along Directed Colimits**: if a
universal-existential bounded formula `φ` holds cofinally above stage `i`, then `φ` holds in
`MSDirectLimit G f hf` at stage-`i` parameters. -/
theorem realize_of_isUniversalExistential_of_cofinal [Nonempty ι] {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversalExistential) :
    ∀ (i : ι) (v : ∀ s, α s → G i s) (xs : ∀ ⦃s⦄, BVar Γ s → G i s),
      (∀ (k : ι) (hik : i ≤ k), ∃ (j : ι) (hkj : k ≤ j),
        φ.Realize (M := G j)
          (fun s a ↦ f i j (hik.trans hkj) s (v s a))
          (fun ⦃s⦄ u ↦ f i j (hik.trans hkj) s (xs u))) →
      φ.Realize (M := MSDirectLimit G f hf)
        (fun s a ↦ of hf i s (v s a)) (fun ⦃s⦄ u ↦ of hf i s (xs u)) := by
  induction hφ with
  | of_isExistential hE =>
    intro i v xs hcof
    obtain ⟨j, hij, hj⟩ := hcof i le_rfl
    exact (realize_of_isExistential_iff hf hE i v xs).mpr ⟨j, hij, hj⟩
  | bot =>
    intro i _ _ hcof
    obtain ⟨_, _, hj⟩ := hcof i le_rfl
    exact False.elim hj
  | top => intros; simp
  | inf _ _ ih₁ ih₂ =>
    intro i v xs hcof
    rw [MSBoundedFormula.realize_inf]
    exact ⟨ih₁ i v xs fun k hik ↦
        let ⟨j, hkj, hj⟩ := hcof k hik; ⟨j, hkj, (MSBoundedFormula.realize_inf.mp hj).1⟩,
      ih₂ i v xs fun k hik ↦
        let ⟨j, hkj, hj⟩ := hcof k hik; ⟨j, hkj, (MSBoundedFormula.realize_inf.mp hj).2⟩⟩
  | sup _ _ ih₁ ih₂ =>
    intro i v xs hcof
    by_contra hnot
    rw [MSBoundedFormula.realize_sup, not_or] at hnot
    have hnc₁ : ¬ ∀ (k : ι) (hik : i ≤ k), ∃ (j : ι) (hkj : k ≤ j), _ :=
      fun hc₁ ↦ hnot.1 (ih₁ i v xs hc₁)
    have hnc₂ : ¬ ∀ (k : ι) (hik : i ≤ k), ∃ (j : ι) (hkj : k ≤ j), _ :=
      fun hc₂ ↦ hnot.2 (ih₂ i v xs hc₂)
    push Not at hnc₁ hnc₂
    obtain ⟨k₁, hik₁, hall₁⟩ := hnc₁
    obtain ⟨k₂, hik₂, hall₂⟩ := hnc₂
    obtain ⟨k, hk₁k, hk₂k⟩ := directed_of (· ≤ ·) k₁ k₂
    obtain ⟨j, hkj, hj⟩ := hcof k (hik₁.trans hk₁k)
    rcases MSBoundedFormula.realize_sup.mp hj with hj₁ | hj₂
    · exact hall₁ j (hk₁k.trans hkj) hj₁
    · exact hall₂ j (hk₂k.trans hkj) hj₂
  | @all Γ' s₀ θ _ ih =>
    intro i v xs hcof a_lim
    obtain ⟨i_a, a₀, rfl⟩ := exists_ofStage hf s₀ a_lim
    obtain ⟨i', hii', hi_ai'⟩ := directed_of (· ≤ ·) i i_a
    let v' : ∀ s, α s → G i' s := fun s a ↦ f i i' hii' s (v s a)
    let xs' : ∀ ⦃s⦄, BVar (s₀ :: Γ') s → G i' s :=
      BVar.cons (f i_a i' hi_ai' s₀ a₀) (fun ⦃s⦄ u ↦ f i i' hii' s (xs u))
    have hres := ih i' v' xs' fun k hi'k ↦ by
      obtain ⟨j, hkj, hj_all⟩ := hcof k (hii'.trans hi'k)
      refine ⟨j, hkj, ?_⟩
      have hj_inst := hj_all (f i' j (hi'k.trans hkj) s₀ (f i_a i' hi_ai' s₀ a₀))
      refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) hj_inst
      · funext s a; exact (hf.2 i i' j hii' (hi'k.trans hkj) s (v s a)).symm
      · funext s w; cases w with
        | zero => rfl
        | succ z => exact (hf.2 i i' j hii' (hi'k.trans hkj) s (xs z)).symm
    refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) hres
    · funext s a; exact ofStage_map hf hii' s (v s a)
    · funext s w; cases w with
      | zero => exact ofStage_map hf hi_ai' s₀ a₀
      | succ z => exact ofStage_map hf hii' s (xs z)

/-- **Preservation of $\forall\exists$ Sentences along Directed Colimits**: if a
universal-existential sentence `φ` holds in `G i` for every `i : ι`, then `φ` holds in
`MSDirectLimit G f hf`. -/
theorem realize_of_isUniversalExistential [Nonempty ι] {φ : L.MSSentence}
    (hφ : φ.IsUniversalExistential) (hG : ∀ i : ι, G i ⊨ φ) :
    MSDirectLimit G f hf ⊨ φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr := realize_of_isUniversalExistential_of_cofinal hf hφ i₀
    (fun _ e ↦ e.elim) BVar.elimNil fun k hik ↦ ⟨k, le_rfl, ?_⟩
  · have hv : (fun s (a : Empty) ↦ of hf i₀ s (a.elim)) = fun _ ↦ Empty.elim :=
      funext fun _ ↦ funext fun a ↦ a.elim
    rw [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ of hf i₀ s (BVar.elimNil u))] at hr
    exact hr
  · have hv : (fun s (a : Empty) ↦ f i₀ k (hik.trans le_rfl) s (a.elim)) = fun _ ↦ Empty.elim :=
      funext fun _ ↦ funext fun a ↦ a.elim
    rw [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f i₀ k (hik.trans le_rfl) s (BVar.elimNil u))]
    exact hG k

end MSDirectLimit

@[instance_reducible] private def instBinRelFinLt (S₀ : Type w) (n : ℕ) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} (Fin (n + 2))) where
  funMap fn _ := fn.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down.val < (xs (hm ▸ 1)).down.val else False }

@[instance_reducible] private def instBinRelNatLt (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) where
  funMap fn _ := fn.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down < (xs (hm ▸ 1)).down else False }

attribute [local instance] instBinRelFinLt in
/-- Positive witness for `IsMSDirectedSystem`: the strictly growing `ℕ`-chain of finite linear
orders `ULift (Fin (n + 2))` under `<` with `Fin.castSucc` embeddings. -/
theorem exists_isMSDirectedSystem :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (G : ℕ → S → Type w₁) (_ : ∀ n s, Nontrivial (G n s)) (inst : ∀ n, L.MSStructure (G n))
      (f : ∀ m n, m ≤ n → @Embedding S L (G m) (G n) (inst m) (inst n))
      (_ : ∀ n s, ¬ Function.Surjective (f n (n + 1) (Nat.le_succ n) s)),
      @IsMSDirectedSystem S L ℕ _ G inst f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let G₀ : ℕ → S₀ → Type w₁ := fun n _ ↦ ULift.{w₁} (Fin (n + 2))
  have hntG : ∀ n s, Nontrivial (G₀ n s) := fun n _ ↦
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ by
      have h' := Fin.ext_iff.mp (ULift.up.inj h)
      simp at h'⟩⟩
  let step : ∀ n : ℕ, G₀ n ↪[L₀] G₀ (n + 1) := fun n ↦
    { toEmbedding := fun _ ↦
        ⟨fun x ↦ ULift.up x.down.castSucc, fun x y h ↦
          ULift.ext (Fin.castSucc_injective _ (ULift.up.inj h))⟩
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun {m _} _ xs ↦ by
        dsimp only [MSStructure.relMap, instBinRelFinLt]
        rw [Set.mem_ofPred, Set.mem_ofPred]
        split_ifs with hm
        · subst hm; rfl
        · rfl }
  have hnsurj : ∀ n s,
      ¬ Function.Surjective (natChainEmbedding step n (n + 1) (Nat.le_succ n) s) := by
    intro n s hsurj
    obtain ⟨x, hx⟩ := hsurj (ULift.up (Fin.last (n + 2)))
    rw [natChainEmbedding_succ step (le_refl n), natChainEmbedding_refl,
      Embedding.comp_apply] at hx
    have hx' : ULift.up x.down.castSucc = ULift.up (Fin.last (n + 2)) := hx
    have hlt : x.down.val < n + 2 := x.down.isLt
    have heq : x.down.val = n + 2 := congrArg (fun z : ULift (Fin (n + 3)) ↦ z.down.val) hx'
    omega
  exact ⟨S₀, nontrivial_ulift_nat, L₀, G₀, hntG, instBinRelFinLt S₀, natChainEmbedding step,
    hnsurj, isMSDirectedSystem_natChainEmbedding step⟩

attribute [local instance] instBinRelNatLt in
/-- Negative witness for `IsMSDirectedSystem`: the strict successor embedding `x ↦ x + 1` on
`(ULift ℕ, <)` fails reflexivity on `0 ≤ 0`. -/
theorem exists_not_isMSDirectedSystem :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (G : ℕ → S → Type w₁) (_ : ∀ n s, Nontrivial (G n s)) (inst : ∀ n, L.MSStructure (G n))
      (f : ∀ m n, m ≤ n → @Embedding S L (G m) (G n) (inst m) (inst n)),
      ¬ @IsMSDirectedSystem S L ℕ _ G inst f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let shiftEmb : M₀ ↪[L₀] M₀ :=
    { toEmbedding := fun _ ↦
        ⟨fun x ↦ ULift.up (x.down + 1), fun x y h ↦
          ULift.ext (Nat.succ.inj (ULift.up.inj h))⟩
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun {m _} _ xs ↦ by
        dsimp only [MSStructure.relMap, instBinRelNatLt]
        rw [Set.mem_ofPred, Set.mem_ofPred]
        split_ifs with hm
        · subst hm; exact Nat.add_lt_add_iff_right
        · rfl }
  refine ⟨S₀, nontrivial_ulift_nat, L₀, fun _ ↦ M₀, fun _ _ ↦ nontrivial_ulift_nat,
    fun _ ↦ instBinRelNatLt S₀, fun _ _ _ ↦ shiftEmb, fun hf ↦ ?_⟩
  have h : ULift.up ((0 : ℕ) + 1) = ULift.up 0 := hf.1 0 le_rfl (ULift.up 0) (ULift.up 0)
  exact Nat.succ_ne_zero 0 (ULift.up.inj h)

end FirstOrder.MSLanguage

end DirectedColimits

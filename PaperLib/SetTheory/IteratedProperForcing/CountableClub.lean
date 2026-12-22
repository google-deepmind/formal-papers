module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.Filter.CountableInter

/-!
# Countable Club Combinatorics on $[X]^{\le\omega}$ and Jech's Pressing-Down Theorem

This module develops Jech's combinatorial theory of closed unbounded ($\omega$-chain closed and
cofinal) families, the countably complete club filter, stationary families, diagonal intersections,
choice-regressive pressing-down, Kueker's finitary Skolem hull characterization, and trace
projection and lifting on the partially ordered set $[X]^{\le\omega}$ (`Set.CountableSubset X`) of
countable subsets of an arbitrary type $X$.

## Main declarations

- `Set.CountableSubset`: the poset $[X]^{\le\omega}$ of countable subsets of $X$ ordered by
  inclusion (`SetLike`, `PartialOrder`, `OrderBot`, `SemilatticeSup`, `omegaSup`, `singleton`,
  `ofList`, `comap`, `map`).
- `Set.CountableSubset.IsOmegaChainClosed`, `Set.CountableSubset.IsClub`: $\omega$-chain closure and
  Jech clubs (`IsOmegaChainClosed ∧ IsCofinal`), closed under countable intersections.
- `Set.CountableSubset.clubFilter`, `Set.CountableSubset.IsStationary`: the proper countably
  complete club filter (`NeBot`, `CountableInterFilter`), stationary duality, countable union
  splitting, and punctured stationarity.
- `Set.CountableSubset.diagInter`, `Set.CountableSubset.IsClub.diagInter`,
  `Set.CountableSubset.IsChoiceRegressiveOn`,
  `Set.CountableSubset.exists_isStationary_fiber_of_isChoiceRegressiveOn`: diagonal intersections of
  clubs and Jech's pressing-down theorem.
- `Set.CountableSubset.skolemClosedSet`, `Set.CountableSubset.skolemClosure`,
  `Set.CountableSubset.isClub_skolemClosedSet`, `Set.CountableSubset.isClub_forall_nat_mem`,
  `Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub`: finitary Skolem hulls, locality,
  and Kueker's club theorem.
- `Set.CountableSubset.IsClub.preimage_comap`,
  `Set.CountableSubset.IsClub.exists_isClub_subset_image_comap`,
  `Set.CountableSubset.isStationary_preimage_comap_iff`,
  `Set.CountableSubset.IsStationary.image_comap`: club and stationary trace projection and lifting.
-/

@[expose] public section

universe u v

namespace Set

/-- The partially ordered set $[X]^{\le\omega}$ of countable subsets of a type `X`, ordered by
subset inclusion. -/
structure CountableSubset (X : Type u) : Type u where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Countability of `carrier`. -/
  countable' : carrier.Countable

namespace CountableSubset

section Basic

variable {X : Type u} {Y : Type v}

/-- `SetLike` structure identifying each `a : CountableSubset X` with its underlying subset. -/
instance instSetLike (X : Type u) : SetLike (CountableSubset X) X where
  coe := carrier
  coe_injective a b h := by cases a; cases b; congr

@[simp, grind =]
theorem carrier_eq_coe (a : CountableSubset X) : a.carrier = (a : Set X) := rfl

@[simp, norm_cast, grind =]
theorem coe_mk (s : Set X) (hs : s.Countable) : ((⟨s, hs⟩ : CountableSubset X) : Set X) = s := rfl

@[simp, grind =]
theorem mem_mk {s : Set X} {hs : s.Countable} {x : X} :
    x ∈ (⟨s, hs⟩ : CountableSubset X) ↔ x ∈ s := Iff.rfl

/-- Two countable subsets of `X` are equal if and only if they have the same elements. -/
@[ext]
theorem ext {a b : CountableSubset X} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := SetLike.ext h

/-- Coercion of `a : CountableSubset X` to `Set X` is countable. -/
@[simp]
theorem countable_coe (a : CountableSubset X) : (a : Set X).Countable := a.countable'

/-- The subtype of elements of any `a : CountableSubset X` is countable. -/
instance instCountableElem (a : CountableSubset X) : Countable a := (countable_coe a).to_subtype

/-- Partial order on `CountableSubset X` induced by subset inclusion `⊆`. -/
instance instPartialOrder (X : Type u) : PartialOrder (CountableSubset X) :=
  .ofSetLike (CountableSubset X)

/-- Least element `⊥ = ∅` of `CountableSubset X`. -/
instance instOrderBot (X : Type u) : OrderBot (CountableSubset X) where
  bot := ⟨∅, Set.countable_empty⟩
  bot_le _ _ hx := False.elim hx

@[simp, norm_cast, grind =]
theorem coe_bot (X : Type u) : ((⊥ : CountableSubset X) : Set X) = ∅ := rfl

@[simp]
theorem notMem_bot {x : X} : x ∉ (⊥ : CountableSubset X) := id

/-- Nonemptiness of `(a : Set X)` is equivalent to `a ≠ ⊥`. -/
theorem nonempty_iff_ne_bot {a : CountableSubset X} : (a : Set X).Nonempty ↔ a ≠ ⊥ := by
  rw [← Set.ne_empty_iff_nonempty, Ne, ← coe_bot X, SetLike.coe_set_eq]

/-- Join-semilattice structure on `CountableSubset X` given by binary union. -/
instance instSemilatticeSup (X : Type u) : SemilatticeSup (CountableSubset X) where
  sup a b := ⟨(a : Set X) ∪ (b : Set X), (countable_coe a).union (countable_coe b)⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

@[simp, norm_cast, grind =]
theorem coe_sup (a b : CountableSubset X) : ↑(a ⊔ b) = (a : Set X) ∪ (b : Set X) := rfl

@[simp, grind =]
theorem mem_sup_iff {a b : CountableSubset X} {x : X} : x ∈ a ⊔ b ↔ x ∈ a ∨ x ∈ b := Iff.rfl

/-- Countable indexed supremum $\bigcup_{n \in \mathbb{N}} f(n)$ in `CountableSubset X`. -/
def omegaSup (f : ℕ → CountableSubset X) : CountableSubset X :=
  ⟨⋃ n, (f n : Set X), Set.countable_iUnion fun n ↦ countable_coe (f n)⟩

theorem omegaSup_def (f : ℕ → CountableSubset X) :
    omegaSup f = ⟨⋃ n, (f n : Set X), Set.countable_iUnion fun n ↦ countable_coe (f n)⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_omegaSup (f : ℕ → CountableSubset X) : ↑(omegaSup f) = ⋃ n, (f n : Set X) := rfl

@[simp, grind =]
theorem mem_omegaSup_iff {f : ℕ → CountableSubset X} {x : X} : x ∈ omegaSup f ↔ ∃ n, x ∈ f n :=
  Set.mem_iUnion

/-- Every term `f n` lies below `omegaSup f`. -/
theorem le_omegaSup (f : ℕ → CountableSubset X) (n : ℕ) : f n ≤ omegaSup f :=
  fun _ hx ↦ mem_omegaSup_iff.mpr ⟨n, hx⟩

@[simp, grind =]
theorem omegaSup_le_iff {f : ℕ → CountableSubset X} {b : CountableSubset X} :
    omegaSup f ≤ b ↔ ∀ n, f n ≤ b :=
  ⟨fun h n ↦ (le_omegaSup f n).trans h, fun h _ hx ↦ let ⟨n, hn⟩ := mem_omegaSup_iff.mp hx; h n hn⟩

/-- `omegaSup f` is the least upper bound of `Set.range f` in `CountableSubset X`. -/
theorem isLUB_omegaSup (f : ℕ → CountableSubset X) : IsLUB (Set.range f) (omegaSup f) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact le_omegaSup f n,
    fun _ hb ↦ omegaSup_le_iff.mpr fun n ↦ hb (Set.mem_range_self n)⟩

@[simp]
theorem omegaSup_const (a : CountableSubset X) : omegaSup (fun _ ↦ a) = a := by ext; simp

/-- Precomposing a monotone sequence with a strictly monotone map preserves `omegaSup`. -/
theorem omegaSup_comp_strictMono {f : ℕ → CountableSubset X} (hf : Monotone f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : omegaSup (f ∘ φ) = omegaSup f :=
  le_antisymm (omegaSup_le_iff.mpr fun j ↦ le_omegaSup f (φ j))
    (omegaSup_le_iff.mpr fun m ↦ (hf (hφ.id_le m)).trans (le_omegaSup (f ∘ φ) m))

private lemma omegaSup_add_right {f : ℕ → CountableSubset X} (hf : Monotone f) (k : ℕ) :
    omegaSup (fun n ↦ f (n + k)) = omegaSup f :=
  omegaSup_comp_strictMono hf fun _ _ h ↦ Nat.add_lt_add_right h k

/-- The singleton `{x}` as an element of `CountableSubset X`. -/
def singleton (x : X) : CountableSubset X := ⟨{x}, Set.countable_singleton x⟩

theorem singleton_def (x : X) : singleton x = ⟨{x}, Set.countable_singleton x⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_singleton (x : X) : ((singleton x : CountableSubset X) : Set X) = {x} := rfl

@[simp, grind =]
theorem mem_singleton_iff {x y : X} : y ∈ singleton x ↔ y = x := Set.mem_singleton_iff

@[simp, grind =]
theorem singleton_le_iff {x : X} {a : CountableSubset X} : singleton x ≤ a ↔ x ∈ a :=
  Set.singleton_subset_iff

@[simp]
theorem singleton_ne_bot (x : X) : singleton x ≠ ⊥ :=
  fun h ↦ notMem_bot (h ▸ mem_singleton_iff.mpr rfl)

/-- When `X` is nonempty, `CountableSubset X` is nontrivial, witnessed by `⊥` and `singleton x`. -/
instance instNontrivial [Nonempty X] : Nontrivial (CountableSubset X) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨⟨⊥, singleton x, (singleton_ne_bot x).symm⟩⟩

/-- For every `u : List X`, `{x : X | x ∈ u}` is finite. -/
theorem finite_setOf_mem_list (u : List X) : {x : X | x ∈ u}.Finite := by
  induction u with | nil => simp | cons x _ ih => convert ih.insert x using 1; ext; simp

/-- The countable (finite) subset of `X` consisting of the entries of a list `u : List X`. -/
def ofList (u : List X) : CountableSubset X :=
  ⟨{x : X | x ∈ u}, (finite_setOf_mem_list u).countable⟩

theorem ofList_def (u : List X) :
    ofList u = ⟨{x : X | x ∈ u}, (finite_setOf_mem_list u).countable⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_ofList (u : List X) : ↑(ofList u) = {x : X | x ∈ u} := rfl

@[simp, grind =]
theorem mem_ofList_iff {u : List X} {x : X} : x ∈ ofList u ↔ x ∈ u := Iff.rfl

@[simp, grind =]
theorem ofList_nil : ofList ([] : List X) = ⊥ := by ext; simp

@[simp, grind =]
theorem ofList_cons (x : X) (u : List X) : ofList (x :: u) = singleton x ⊔ ofList u := by ext; simp

@[simp, grind =]
theorem ofList_append (u v : List X) : ofList (u ++ v) = ofList u ⊔ ofList v := by ext; simp

@[simp, grind =]
theorem ofList_le_iff {u : List X} {a : CountableSubset X} : ofList u ≤ a ↔ ∀ x ∈ u, x ∈ a :=
  ⟨fun h _ hx ↦ h (mem_ofList_iff.mpr hx), fun h x hx ↦ h x (mem_ofList_iff.mp hx)⟩

/-- Trace pullback $\pi^*(a) = \pi^{-1}(a)$ along an injective map `π : Y → X`. -/
def comap (π : Y → X) (hπ : Function.Injective π) (a : CountableSubset X) : CountableSubset Y :=
  ⟨π ⁻¹' (a : Set X), (countable_coe a).preimage hπ⟩

theorem comap_def (π : Y → X) (hπ : Function.Injective π) (a : CountableSubset X) :
    comap π hπ a = ⟨π ⁻¹' (a : Set X), (countable_coe a).preimage hπ⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_comap (π : Y → X) (hπ : Function.Injective π) (a : CountableSubset X) :
    ↑(comap π hπ a) = π ⁻¹' (a : Set X) := rfl

@[simp, grind =]
theorem mem_comap_iff {π : Y → X} {hπ : Function.Injective π} {a : CountableSubset X} {y : Y} :
    y ∈ comap π hπ a ↔ π y ∈ a := Iff.rfl

/-- `comap π hπ` is monotone with respect to inclusion. -/
theorem comap_mono {π : Y → X} (hπ : Function.Injective π) : Monotone (comap π hπ) :=
  fun _ _ hab _ hy ↦ hab hy

@[simp, grind =]
theorem comap_sup {π : Y → X} (hπ : Function.Injective π) (a b : CountableSubset X) :
    comap π hπ (a ⊔ b) = comap π hπ a ⊔ comap π hπ b := by ext; simp

@[simp, grind =]
theorem comap_omegaSup {π : Y → X} (hπ : Function.Injective π) (f : ℕ → CountableSubset X) :
    comap π hπ (omegaSup f) = omegaSup (fun n ↦ comap π hπ (f n)) := by ext; simp

/-- Direct image $f(a)$ of a countable subset along a map `f : Y → X`. -/
def map (f : Y → X) (a : CountableSubset Y) : CountableSubset X :=
  ⟨f '' (a : Set Y), (countable_coe a).image f⟩

theorem map_def (f : Y → X) (a : CountableSubset Y) :
    map f a = ⟨f '' (a : Set Y), (countable_coe a).image f⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_map (f : Y → X) (a : CountableSubset Y) : ↑(map f a) = f '' (a : Set Y) := rfl

@[simp, grind =]
theorem mem_map_iff {f : Y → X} {a : CountableSubset Y} {x : X} :
    x ∈ map f a ↔ ∃ y ∈ a, f y = x := Set.mem_image f a x

/-- `map f` is monotone with respect to inclusion. -/
theorem map_mono (f : Y → X) : Monotone (map f) := fun _ _ hab ↦ Set.image_mono hab

@[simp, grind =]
theorem map_ofList (f : Y → X) (w : List Y) : map f (ofList w) = ofList (w.map f) := by ext; simp

@[simp, grind =]
theorem map_omegaSup (f : Y → X) (g : ℕ → CountableSubset Y) :
    map f (omegaSup g) = omegaSup (fun n ↦ map f (g n)) := by
  apply SetLike.coe_injective; simp [Set.image_iUnion]

/-- Galois connection law `map π d ≤ a ↔ d ≤ comap π hπ a`. -/
theorem map_le_comap_iff {π : Y → X} (hπ : Function.Injective π) {d : CountableSubset Y}
    {a : CountableSubset X} : map π d ≤ a ↔ d ≤ comap π hπ a := Set.image_subset_iff

@[simp, grind =]
theorem comap_map {π : Y → X} (hπ : Function.Injective π) (d : CountableSubset Y) :
    comap π hπ (map π d) = d := by ext; simp [hπ.eq_iff]

end Basic

section ClubAndStationary

variable {X : Type u}

/-- A family `𝒞 : Set (CountableSubset X)` is *$\omega$-chain closed* if `omegaSup f ∈ 𝒞` for every
monotone sequence `f : ℕ → CountableSubset X` with values in `𝒞`. -/
def IsOmegaChainClosed (𝒞 : Set (CountableSubset X)) : Prop :=
  ∀ f : ℕ → CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) → omegaSup f ∈ 𝒞

theorem isOmegaChainClosed_def (𝒞 : Set (CountableSubset X)) : IsOmegaChainClosed 𝒞 =
    (∀ f : ℕ → CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) → omegaSup f ∈ 𝒞) := rfl

@[simp, grind =]
theorem isOmegaChainClosed_iff {𝒞 : Set (CountableSubset X)} : IsOmegaChainClosed 𝒞 ↔
    ∀ f : ℕ → CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) → omegaSup f ∈ 𝒞 := Iff.rfl

/-- `Set.univ` is $\omega$-chain closed in `CountableSubset X`. -/
protected theorem IsOmegaChainClosed.univ :
    IsOmegaChainClosed (Set.univ : Set (CountableSubset X)) := fun _ _ _ ↦ trivial

/-- Every singleton `{a}` in `CountableSubset X` is $\omega$-chain closed. -/
theorem isOmegaChainClosed_singleton (a : CountableSubset X) :
    IsOmegaChainClosed ({a} : Set (CountableSubset X)) := by
  intro f _ hf; rw [(funext hf : f = fun _ ↦ a), omegaSup_const]; rfl

/-- Every principal upper cone `Set.Ici a` in `CountableSubset X` is $\omega$-chain closed. -/
theorem isOmegaChainClosed_Ici (a : CountableSubset X) : IsOmegaChainClosed (Set.Ici a) :=
  fun f _ hf ↦ (hf 0).trans (le_omegaSup f 0)

/-- Arbitrary indexed intersections preserve $\omega$-chain closedness. -/
protected theorem IsOmegaChainClosed.iInter {ι : Sort*} {C : ι → Set (CountableSubset X)}
    (hC : ∀ i, IsOmegaChainClosed (C i)) : IsOmegaChainClosed (⋂ i, C i) :=
  fun f hmono hf ↦ Set.mem_iInter.mpr fun i ↦ hC i f hmono fun n ↦ Set.mem_iInter.mp (hf n) i

/-- A family `𝒞 : Set (CountableSubset X)` is a *club* in $[X]^{\le\omega}$ if it is both
$\omega$-chain closed and cofinal (`IsCofinal 𝒞`). -/
def IsClub (𝒞 : Set (CountableSubset X)) : Prop := IsOmegaChainClosed 𝒞 ∧ IsCofinal 𝒞

theorem isClub_def (𝒞 : Set (CountableSubset X)) :
    IsClub 𝒞 = (IsOmegaChainClosed 𝒞 ∧ IsCofinal 𝒞) := rfl

@[simp, grind =]
theorem isClub_iff {𝒞 : Set (CountableSubset X)} : IsClub 𝒞 ↔ IsOmegaChainClosed 𝒞 ∧ IsCofinal 𝒞 :=
  Iff.rfl

/-- Every club in `CountableSubset X` is $\omega$-chain closed. -/
theorem IsClub.isOmegaChainClosed {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) :
    IsOmegaChainClosed 𝒞 := h𝒞.1

/-- Every club in `CountableSubset X` is cofinal. -/
theorem IsClub.isCofinal {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) : IsCofinal 𝒞 := h𝒞.2

/-- Every club in `CountableSubset X` is nonempty, witnessed above `⊥`. -/
protected theorem IsClub.nonempty {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) : 𝒞.Nonempty :=
  let ⟨b, hb, _⟩ := h𝒞.isCofinal ⊥; ⟨b, hb⟩

/-- The whole poset `Set.univ` is a club in `CountableSubset X`. -/
protected theorem IsClub.univ : IsClub (Set.univ : Set (CountableSubset X)) :=
  ⟨IsOmegaChainClosed.univ, IsCofinal.univ⟩

/-- Every principal upper cone `Set.Ici a` is a club in `CountableSubset X`. -/
theorem isClub_Ici (a : CountableSubset X) : IsClub (Set.Ici a) :=
  ⟨isOmegaChainClosed_Ici a, IsCofinal.Ici a⟩

private def pairHitSeq (k : ℕ) : ℕ → ℕ
  | 0 => Nat.pair k 0
  | j + 1 => Nat.pair k (pairHitSeq k j + 1)

private lemma unpair_fst_pairHitSeq (k : ℕ) : ∀ j : ℕ, (Nat.unpair (pairHitSeq k j)).1 = k
  | 0 | _ + 1 => by simp [pairHitSeq]

private lemma strictMono_pairHitSeq (k : ℕ) : StrictMono (pairHitSeq k) :=
  strictMono_nat_of_lt_succ fun j ↦
    (Nat.lt_succ_self _).trans_le (Nat.right_le_pair k (pairHitSeq k j + 1))

/-- The intersection $\bigcap_{n \in \mathbb{N}} C_n$ of a sequence of clubs in `CountableSubset X`
is a club in `CountableSubset X`. -/
protected theorem IsClub.iInter_nat {C : ℕ → Set (CountableSubset X)}
    (hC : ∀ n : ℕ, IsClub (C n)) : IsClub (⋂ n, C n) := by
  refine ⟨IsOmegaChainClosed.iInter fun n ↦ (hC n).isOmegaChainClosed, fun a ↦ ?_⟩
  choose step hstep_mem hstep_le using fun (n : ℕ) (b : CountableSubset X) ↦ (hC n).isCofinal b
  let b : ℕ → CountableSubset X := Nat.rec a fun m bm ↦ step (Nat.unpair m).1 bm
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun m ↦ hstep_le (Nat.unpair m).1 (b m)
  refine ⟨omegaSup b, Set.mem_iInter.mpr fun k ↦ ?_, le_omegaSup b 0⟩
  let φ : ℕ → ℕ := fun j ↦ pairHitSeq k j + 1
  have hφ : StrictMono φ := fun _ _ hij ↦ Nat.add_lt_add_right (strictMono_pairHitSeq k hij) 1
  rw [← omegaSup_comp_strictMono hb_mono hφ]
  refine (hC k).isOmegaChainClosed (b ∘ φ) (hb_mono.comp hφ.monotone) fun j ↦ ?_
  dsimp [φ, b]; rw [unpair_fst_pairHitSeq k j]; exact hstep_mem k (b (pairHitSeq k j))

/-- Binary intersection of two clubs in `CountableSubset X` is a club. -/
protected theorem IsClub.inter {𝒞₁ 𝒞₂ : Set (CountableSubset X)} (h₁ : IsClub 𝒞₁)
    (h₂ : IsClub 𝒞₂) : IsClub (𝒞₁ ∩ 𝒞₂) := by
  have heq : 𝒞₁ ∩ 𝒞₂ = ⋂ n : ℕ, if n = 0 then 𝒞₁ else 𝒞₂ := by
    ext a
    refine ⟨fun ⟨ha₁, ha₂⟩ ↦ Set.mem_iInter.mpr fun n ↦ ?_,
      fun ha ↦ ⟨by simpa using Set.mem_iInter.mp ha 0, by simpa using Set.mem_iInter.mp ha 1⟩⟩
    split_ifs <;> assumption
  exact heq ▸ IsClub.iInter_nat fun n ↦ by split_ifs <;> assumption

/-- Countable indexed intersections of clubs in `CountableSubset X` are clubs. -/
protected theorem IsClub.iInter_countable {ι : Sort*} [Countable ι]
    {C : ι → Set (CountableSubset X)} (hC : ∀ i, IsClub (C i)) : IsClub (⋂ i, C i) := by
  cases isEmpty_or_nonempty (PLift ι) with
  | inl hEmpty =>
    have : IsEmpty ι := ⟨fun i ↦ hEmpty.false ⟨i⟩⟩
    rw [Set.iInter_of_empty]; exact IsClub.univ
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat (PLift ι)
    have heq : (⋂ i, C i) = ⋂ n : ℕ, C (e n).down := by
      ext a; simp only [Set.mem_iInter]
      refine ⟨fun h n ↦ h (e n).down, fun h i ↦ ?_⟩
      rcases he ⟨i⟩ with ⟨n, hn⟩
      have hni : (e n).down = i := congrArg PLift.down hn
      exact hni ▸ h n
    exact heq ▸ IsClub.iInter_nat fun n ↦ hC (e n).down

/-- Set intersections of countable collections of clubs in `CountableSubset X` are clubs. -/
protected theorem IsClub.sInter_countable {S : Set (Set (CountableSubset X))} (hS : S.Countable)
    (hC : ∀ 𝒞 ∈ S, IsClub 𝒞) : IsClub (⋂₀ S) := by
  rw [Set.sInter_eq_biInter, Set.biInter_eq_iInter]
  have : Countable S := hS.to_subtype
  exact IsClub.iInter_countable fun x ↦ hC x.val x.property

/-- The countable club filter $\mathrm{Club}([X]^{\le\omega})$ consisting of all families
containing a club in `CountableSubset X`. -/
def clubFilter (X : Type u) : Filter (CountableSubset X) where
  sets := {ℱ | ∃ 𝒞, IsClub 𝒞 ∧ 𝒞 ⊆ ℱ}
  univ_sets := ⟨Set.univ, IsClub.univ, Set.Subset.rfl⟩
  sets_of_superset := fun ⟨𝒞, h𝒞, hsub⟩ hℱ ↦ ⟨𝒞, h𝒞, hsub.trans hℱ⟩
  inter_sets := fun ⟨𝒞₁, h₁, hsub₁⟩ ⟨𝒞₂, h₂, hsub₂⟩ ↦
    ⟨𝒞₁ ∩ 𝒞₂, h₁.inter h₂, Set.inter_subset_inter hsub₁ hsub₂⟩

theorem clubFilter_sets (X : Type u) : (clubFilter X).sets = {ℱ | ∃ 𝒞, IsClub 𝒞 ∧ 𝒞 ⊆ ℱ} := rfl

@[simp, grind =]
theorem mem_clubFilter_iff {ℱ : Set (CountableSubset X)} :
    ℱ ∈ clubFilter X ↔ ∃ 𝒞, IsClub 𝒞 ∧ 𝒞 ⊆ ℱ := Iff.rfl

/-- `clubFilter X` is a proper (`NeBot`) filter for every type `X`. -/
instance instNeBotClubFilter (X : Type u) : (clubFilter X).NeBot :=
  Filter.forall_mem_nonempty_iff_neBot.mp fun _ ⟨_, h𝒞, hsub⟩ ↦ h𝒞.nonempty.mono hsub

/-- `clubFilter X` has the countable intersection property (`CountableInterFilter`). -/
instance instCountableInterFilterClubFilter (X : Type u) :
    CountableInterFilter (clubFilter X) where
  countable_sInter_mem S hSc hS := by
    choose C hC_club hC_sub using fun s : S ↦ mem_clubFilter_iff.mp (hS s.val s.property)
    have : Countable S := hSc.to_subtype
    refine ⟨⋂ s : S, C s, IsClub.iInter_countable hC_club, fun a ha s hs ↦ ?_⟩
    exact hC_sub ⟨s, hs⟩ (Set.mem_iInter.mp ha ⟨s, hs⟩)

/-- A family `𝒮 : Set (CountableSubset X)` is *stationary* in $[X]^{\le\omega}$ if it meets every
club in `CountableSubset X`. -/
def IsStationary (𝒮 : Set (CountableSubset X)) : Prop :=
  ∀ 𝒞, IsClub 𝒞 → (𝒮 ∩ 𝒞).Nonempty

theorem isStationary_def (𝒮 : Set (CountableSubset X)) :
    IsStationary 𝒮 = (∀ 𝒞, IsClub 𝒞 → (𝒮 ∩ 𝒞).Nonempty) := rfl

@[simp, grind =]
theorem isStationary_iff {𝒮 : Set (CountableSubset X)} :
    IsStationary 𝒮 ↔ ∀ 𝒞, IsClub 𝒞 → (𝒮 ∩ 𝒞).Nonempty := Iff.rfl

/-- Disjointness characterization of non-stationarity in `CountableSubset X`. -/
theorem not_isStationary_iff {𝒮 : Set (CountableSubset X)} :
    ¬ IsStationary 𝒮 ↔ ∃ 𝒞, IsClub 𝒞 ∧ Disjoint 𝒮 𝒞 := by
  simp only [isStationary_iff, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  push Not; rfl

/-- Stationary duality: `𝒮` is stationary in `CountableSubset X` iff `𝒮ᶜ ∉ clubFilter X`. -/
theorem isStationary_iff_compl_notMem_clubFilter {𝒮 : Set (CountableSubset X)} :
    IsStationary 𝒮 ↔ 𝒮ᶜ ∉ clubFilter X := by
  rw [isStationary_iff, mem_clubFilter_iff]; push Not
  refine forall₂_congr fun 𝒞 _ ↦ ?_
  rw [Set.subset_compl_comm, Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
    ← Set.ne_empty_iff_nonempty]

/-- Every club in `CountableSubset X` is stationary. -/
theorem IsClub.isStationary {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) : IsStationary 𝒞 :=
  fun _ h𝒟 ↦ (h𝒞.inter h𝒟).nonempty

/-- Every stationary family in `CountableSubset X` is nonempty. -/
protected theorem IsStationary.nonempty {𝒮 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮) :
    𝒮.Nonempty := let ⟨a, ha, _⟩ := h𝒮 Set.univ IsClub.univ; ⟨a, ha⟩

/-- Every stationary family in `CountableSubset X` is cofinal. -/
theorem IsStationary.isCofinal {𝒮 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮) :
    IsCofinal 𝒮 :=
  fun a ↦ let ⟨b, hb𝒮, hab⟩ := h𝒮 (Set.Ici a) (isClub_Ici a); ⟨b, hb𝒮, hab⟩

/-- Upward monotonicity of stationarity in `CountableSubset X`. -/
@[gcongr]
theorem IsStationary.mono {𝒮 𝒯 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮) (h : 𝒮 ⊆ 𝒯) :
    IsStationary 𝒯 :=
  fun 𝒞 h𝒞 ↦ (h𝒮 𝒞 h𝒞).mono (Set.inter_subset_inter_left 𝒞 h)

/-- Intersecting a stationary family with a club preserves stationarity. -/
theorem IsStationary.inter_isClub {𝒮 𝒞 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮)
    (h𝒞 : IsClub 𝒞) : IsStationary (𝒮 ∩ 𝒞) :=
  fun 𝒟 h𝒟 ↦ Set.inter_assoc 𝒮 𝒞 𝒟 ▸ h𝒮 (𝒞 ∩ 𝒟) (h𝒞.inter h𝒟)

/-- A countable union $\bigcup_{n \in \mathbb{N}} S_n$ is stationary in `CountableSubset X` iff
some `S n` is stationary. -/
theorem isStationary_iUnion_nat_iff {S : ℕ → Set (CountableSubset X)} :
    IsStationary (⋃ n : ℕ, S n) ↔ ∃ n : ℕ, IsStationary (S n) := by
  refine ⟨fun hU ↦ ?_, fun ⟨n, hn⟩ ↦ hn.mono (Set.subset_iUnion S n)⟩
  by_contra! hnot
  have hmem : (⋂ n, (S n)ᶜ) ∈ clubFilter X :=
    countable_iInter_mem.mpr fun n ↦
      Classical.not_not.mp (isStationary_iff_compl_notMem_clubFilter.not.mp (hnot n))
  exact isStationary_iff_compl_notMem_clubFilter.mp hU (Set.compl_iUnion S ▸ hmem)

/-- When `X` is nonempty, puncturing a stationary family `𝒮` at `⊥` preserves stationarity. -/
theorem IsStationary.diff_singleton_bot [Nonempty X] {𝒮 : Set (CountableSubset X)}
    (h𝒮 : IsStationary 𝒮) : IsStationary (𝒮 \ {⊥}) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine (h𝒮.inter_isClub (isClub_Ici (singleton x₀))).mono fun a ⟨ha𝒮, hx₀⟩ ↦ ⟨ha𝒮, fun habot ↦ ?_⟩
  exact notMem_bot (Set.mem_singleton_iff.mp habot ▸ singleton_le_iff.mp hx₀)

end ClubAndStationary

section DiagonalAndPressingDown

variable {X : Type u}

/-- Diagonal intersection $\triangle_{x \in X} C_x = \{a \in [X]^{\le\omega} \mid \forall x \in a,
a \in C_x\}$ of an `X`-indexed family of subsets of `CountableSubset X`. -/
def diagInter (C : X → Set (CountableSubset X)) : Set (CountableSubset X) :=
  {a | ∀ x ∈ a, a ∈ C x}

theorem diagInter_def (C : X → Set (CountableSubset X)) :
    diagInter C = {a | ∀ x ∈ a, a ∈ C x} := rfl

@[simp, grind =]
theorem mem_diagInter_iff {C : X → Set (CountableSubset X)} {a : CountableSubset X} :
    a ∈ diagInter C ↔ ∀ x ∈ a, a ∈ C x := Iff.rfl

/-- Pointwise monotonicity of `diagInter`. -/
@[gcongr]
theorem diagInter_mono {C D : X → Set (CountableSubset X)} (h : ∀ x, C x ⊆ D x) :
    diagInter C ⊆ diagInter D :=
  fun _ ha x hxa ↦ h x (ha x hxa)

/-- Diagonal intersections preserve $\omega$-chain closedness. -/
protected theorem IsOmegaChainClosed.diagInter {C : X → Set (CountableSubset X)}
    (hC : ∀ x, IsOmegaChainClosed (C x)) : IsOmegaChainClosed (diagInter C) := by
  intro f hf hmem x hx
  rcases mem_omegaSup_iff.mp hx with ⟨N, hxN⟩
  rw [← omegaSup_add_right hf N]
  exact hC x (fun k ↦ f (k + N)) (fun _ _ hij ↦ hf (Nat.add_le_add_right hij N)) fun k ↦
    hmem (k + N) x (hf (Nat.le_add_left N k) hxN)

/-- Diagonal Intersection Theorem: for any `X`-indexed family of clubs `C x` in `CountableSubset X`,
the diagonal intersection `diagInter C` is a club in `CountableSubset X`. -/
protected theorem IsClub.diagInter {C : X → Set (CountableSubset X)} (hC : ∀ x, IsClub (C x)) :
    IsClub (diagInter C) := by
  refine ⟨IsOmegaChainClosed.diagInter fun x ↦ (hC x).isOmegaChainClosed, fun a ↦ ?_⟩
  have hstep : ∀ b : CountableSubset X, ∃ c : CountableSubset X, (∀ x ∈ b, c ∈ C x) ∧ b ≤ c := by
    intro b
    have : Countable b := inferInstance
    rcases (IsClub.iInter_countable fun x : b ↦ hC x.val).isCofinal b with ⟨c, hc, hbc⟩
    exact ⟨c, fun x hxb ↦ Set.mem_iInter.mp hc ⟨x, hxb⟩, hbc⟩
  choose next hnext_mem hnext_le using hstep
  let b : ℕ → CountableSubset X := fun n ↦ next^[n] a
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    simpa only [b, Function.iterate_succ_apply'] using hnext_le (b n)
  refine ⟨omegaSup b, fun x hx ↦ ?_, le_omegaSup b 0⟩
  rcases mem_omegaSup_iff.mp hx with ⟨N, hxN⟩
  rw [← omegaSup_add_right hb_mono (N + 1)]
  refine (hC x).isOmegaChainClosed (fun k ↦ b (k + (N + 1)))
    (fun _ _ hij ↦ hb_mono (Nat.add_le_add_right hij (N + 1))) fun k ↦ ?_
  have hsucc : b (k + (N + 1)) = next (b (k + N)) := by
    change next^[k + N + 1] a = next (next^[k + N] a)
    exact Function.iterate_succ_apply' next (k + N) a
  exact hsucc ▸ hnext_mem (b (k + N)) x (hb_mono (Nat.le_add_left N k) hxN)

/-- `clubFilter X` is closed under diagonal intersections indexed by `X`. -/
theorem diagInter_mem_clubFilter {C : X → Set (CountableSubset X)}
    (hC : ∀ x, C x ∈ clubFilter X) : diagInter C ∈ clubFilter X := by
  choose D hD_club hD_sub using fun x ↦ mem_clubFilter_iff.mp (hC x)
  exact ⟨diagInter D, IsClub.diagInter hD_club, diagInter_mono hD_sub⟩

/-- A map `f : CountableSubset X → X` is *choice-regressive* on `𝒮 : Set (CountableSubset X)` if
`f a ∈ a` for every `a ∈ 𝒮`. -/
def IsChoiceRegressiveOn (f : CountableSubset X → X) (𝒮 : Set (CountableSubset X)) : Prop :=
  ∀ a ∈ 𝒮, f a ∈ a

theorem isChoiceRegressiveOn_def (f : CountableSubset X → X) (𝒮 : Set (CountableSubset X)) :
    IsChoiceRegressiveOn f 𝒮 = (∀ a ∈ 𝒮, f a ∈ a) := rfl

@[simp, grind =]
theorem isChoiceRegressiveOn_iff {f : CountableSubset X → X} {𝒮 : Set (CountableSubset X)} :
    IsChoiceRegressiveOn f 𝒮 ↔ ∀ a ∈ 𝒮, f a ∈ a := Iff.rfl

/-- No family admitting a choice-regressive map can contain `⊥`. -/
theorem IsChoiceRegressiveOn.bot_notMem {f : CountableSubset X → X}
    {𝒮 : Set (CountableSubset X)} (hf : IsChoiceRegressiveOn f 𝒮) : ⊥ ∉ 𝒮 :=
  fun hbot ↦ hf ⊥ hbot

/-- Jech's Pressing-Down Theorem: every choice-regressive map `f : CountableSubset X → X` on a
stationary family `𝒮` in `CountableSubset X` is constant on a stationary subfamily of `𝒮`. -/
theorem exists_isStationary_fiber_of_isChoiceRegressiveOn {𝒮 : Set (CountableSubset X)}
    {f : CountableSubset X → X} (h𝒮 : IsStationary 𝒮) (hf : IsChoiceRegressiveOn f 𝒮) :
    ∃ x₀ : X, IsStationary {a ∈ 𝒮 | f a = x₀} := by
  by_contra! hnot
  choose C hC_club hC_disj using fun x ↦ not_isStationary_iff.mp (hnot x)
  rcases h𝒮 (diagInter C) (IsClub.diagInter hC_club) with ⟨a, ha𝒮, ha_diag⟩
  exact Set.disjoint_left.mp (hC_disj (f a)) ⟨ha𝒮, rfl⟩ (ha_diag (f a) (hf a ha𝒮))

end DiagonalAndPressingDown

section SkolemAndProjection

variable {X : Type u} {Y : Type v}

/-- The family $\mathcal{C}_h = \{a \in [X]^{\le\omega} \mid \forall u \in a^{<\omega},
h(u) \subseteq a\}$ of countable subsets closed under a finitary Skolem operation
`h : List X → CountableSubset X`. -/
def skolemClosedSet (h : List X → CountableSubset X) : Set (CountableSubset X) :=
  {a | ∀ u : List X, (∀ x ∈ u, x ∈ a) → h u ≤ a}

theorem skolemClosedSet_def (h : List X → CountableSubset X) :
    skolemClosedSet h = {a | ∀ u : List X, (∀ x ∈ u, x ∈ a) → h u ≤ a} := rfl

@[simp, grind =]
theorem mem_skolemClosedSet_iff {h : List X → CountableSubset X} {a : CountableSubset X} :
    a ∈ skolemClosedSet h ↔ ∀ u : List X, (∀ x ∈ u, x ∈ a) → h u ≤ a := Iff.rfl

private lemma lift_list_mem_set {s : Set X} :
    ∀ u : List X, (∀ x ∈ u, x ∈ s) → ∃ v : List s, v.map Subtype.val = u
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hu => by
    obtain ⟨v, hv⟩ := lift_list_mem_set xs fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    exact ⟨⟨x, hu x List.mem_cons_self⟩ :: v, congrArg (x :: ·) hv⟩

/-- The set of finite lists with entries in `b : CountableSubset X` is countable. -/
theorem countable_tuples_in (b : CountableSubset X) :
    {u : List X | ∀ x ∈ u, x ∈ b}.Countable :=
  (Set.countable_range (List.map (Subtype.val : b → X))).mono fun u hu ↦ lift_list_mem_set u hu

/-- One-step finitary Skolem expansion $b \mapsto b \cup \bigcup_{u \in b^{<\omega}} h(u)$ on
`CountableSubset X`. -/
def skolemStep (h : List X → CountableSubset X) (b : CountableSubset X) : CountableSubset X :=
  ⟨(b : Set X) ∪ ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ b), (h u : Set X),
    (countable_coe b).union ((countable_tuples_in b).biUnion fun u _ ↦ countable_coe (h u))⟩

theorem skolemStep_def (h : List X → CountableSubset X) (b : CountableSubset X) :
    skolemStep h b = ⟨(b : Set X) ∪ ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ b), (h u : Set X),
      (countable_coe b).union
        ((countable_tuples_in b).biUnion fun u _ ↦ countable_coe (h u))⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_skolemStep (h : List X → CountableSubset X) (b : CountableSubset X) :
    ↑(skolemStep h b) = (b : Set X) ∪ ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ b), (h u : Set X) := rfl

@[simp, grind =]
theorem mem_skolemStep_iff {h : List X → CountableSubset X} {b : CountableSubset X} {x : X} :
    x ∈ skolemStep h b ↔ x ∈ b ∨ ∃ u : List X, (∀ y ∈ u, y ∈ b) ∧ x ∈ h u := by
  change x ∈ (b : Set X) ∪ ⋃ (u : List X) (_ : ∀ y ∈ u, y ∈ b), (h u : Set X) ↔ _
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]; rfl

private lemma le_skolemStep (h : List X → CountableSubset X) (b : CountableSubset X) :
    b ≤ skolemStep h b := Set.subset_union_left

/-- Finitary Skolem closure $\mathrm{cl}_h(a) = \bigcup_{n \in \mathbb{N}} b_n$ of
`a : CountableSubset X` under `h : List X → CountableSubset X` (`b_0 = a`,
`b_{n+1} = skolemStep h b_n`). -/
def skolemClosure (h : List X → CountableSubset X) (a : CountableSubset X) : CountableSubset X :=
  omegaSup fun n ↦ (skolemStep h)^[n] a

theorem skolemClosure_def (h : List X → CountableSubset X) (a : CountableSubset X) :
    skolemClosure h a = omegaSup fun n ↦ (skolemStep h)^[n] a := rfl

/-- Every `a : CountableSubset X` is contained in its Skolem closure `skolemClosure h a`. -/
theorem le_skolemClosure (h : List X → CountableSubset X) (a : CountableSubset X) :
    a ≤ skolemClosure h a :=
  le_omegaSup (fun n ↦ (skolemStep h)^[n] a) 0

private lemma exists_index_forall_mem_of_monotone {f : ℕ → CountableSubset X} (hf : Monotone f) :
    ∀ u : List X, (∀ x ∈ u, x ∈ omegaSup f) → ∃ N : ℕ, ∀ x ∈ u, x ∈ f N
  | [], _ => ⟨0, by simp⟩
  | x :: xs, hu => by
    rcases mem_omegaSup_iff.mp (hu x List.mem_cons_self) with ⟨N₁, hx⟩
    rcases exists_index_forall_mem_of_monotone hf xs
      (fun y hy ↦ hu y (List.mem_cons_of_mem x hy)) with ⟨N₂, hxs⟩
    refine ⟨max N₁ N₂, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hf (le_max_left _ _) hx)
      fun hyxs ↦ hf (le_max_right _ _) (hxs y hyxs)⟩

private lemma isOmegaChainClosed_skolemClosedSet (h : List X → CountableSubset X) :
    IsOmegaChainClosed (skolemClosedSet h) := fun f hf hmem u hu ↦ by
  rcases exists_index_forall_mem_of_monotone hf u hu with ⟨N, huN⟩
  exact (hmem N u huN).trans (le_omegaSup f N)

/-- For every `a : CountableSubset X`, `skolemClosure h a` belongs to `skolemClosedSet h`. -/
theorem skolemClosure_mem_skolemClosedSet (h : List X → CountableSubset X)
    (a : CountableSubset X) : skolemClosure h a ∈ skolemClosedSet h := by
  have hb_mono : Monotone (fun n ↦ (skolemStep h)^[n] a) :=
    monotone_nat_of_le_succ fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using le_skolemStep h ((skolemStep h)^[n] a)
  intro u hu
  rcases exists_index_forall_mem_of_monotone hb_mono u hu with ⟨N, huN⟩
  have hle_step : h u ≤ (skolemStep h)^[N + 1] a := by
    rw [Function.iterate_succ_apply']
    exact fun x hx ↦ mem_skolemStep_iff.mpr (Or.inr ⟨u, huN, hx⟩)
  exact hle_step.trans (le_omegaSup (fun n ↦ (skolemStep h)^[n] a) (N + 1))

/-- `skolemClosure h a` is the least `h`-closed countable subset containing `a`. -/
theorem skolemClosure_le_of_mem_skolemClosedSet {h : List X → CountableSubset X}
    {a c : CountableSubset X} (hc : c ∈ skolemClosedSet h) (hac : a ≤ c) :
    skolemClosure h a ≤ c := by
  refine omegaSup_le_iff.mpr fun n ↦ ?_
  induction n with
  | zero => exact hac
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun x hx ↦ (mem_skolemStep_iff.mp hx).elim (fun hxb ↦ ih hxb)
      fun ⟨u, hu, hxu⟩ ↦ hc u (fun y hy ↦ ih (hu y hy)) hxu

@[simp, grind =]
theorem skolemClosure_idem (h : List X → CountableSubset X) (a : CountableSubset X) :
    skolemClosure h (skolemClosure h a) = skolemClosure h a :=
  le_antisymm
    (skolemClosure_le_of_mem_skolemClosedSet (skolemClosure_mem_skolemClosedSet h a) le_rfl)
    (le_skolemClosure h (skolemClosure h a))

/-- `skolemClosure h` is monotone with respect to inclusion. -/
theorem skolemClosure_mono (h : List X → CountableSubset X) : Monotone (skolemClosure h) :=
  fun _ b hab ↦
    skolemClosure_le_of_mem_skolemClosedSet (skolemClosure_mem_skolemClosedSet h b)
      (hab.trans (le_skolemClosure h b))

/-- Finitary locality formula for `skolemClosure`:
$\mathrm{cl}_h(a) = a \cup \bigcup_{u \in a^{<\omega}} \mathrm{cl}_h(u)$. -/
theorem coe_skolemClosure (h : List X → CountableSubset X) (a : CountableSubset X) :
    (skolemClosure h a : Set X) =
      (a : Set X) ∪ ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ a), (skolemClosure h (ofList u) : Set X) := by
  let R : CountableSubset X :=
    ⟨(a : Set X) ∪ ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ a), (skolemClosure h (ofList u) : Set X),
      (countable_coe a).union
        ((countable_tuples_in a).biUnion fun u _ ↦ countable_coe (skolemClosure h (ofList u)))⟩
  suffices skolemClosure h a = R from congrArg SetLike.coe this
  refine le_antisymm (skolemClosure_le_of_mem_skolemClosedSet ?_ Set.subset_union_left)
    (Set.union_subset (le_skolemClosure h a)
      (Set.iUnion₂_subset fun u hu ↦ skolemClosure_mono h (ofList_le_iff.mpr hu)))
  intro v hv
  have hex : ∃ u : List X, (∀ x ∈ u, x ∈ a) ∧ ∀ y ∈ v, y ∈ skolemClosure h (ofList u) := by
    induction v with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons y vs ih =>
      have hy_loc : ∃ u₁ : List X, (∀ x ∈ u₁, x ∈ a) ∧ y ∈ skolemClosure h (ofList u₁) := by
        rcases hv y List.mem_cons_self with hya | hyU
        · exact ⟨[y], by simpa using hya, le_skolemClosure h (ofList [y]) (by simp)⟩
        · rcases Set.mem_iUnion₂.mp hyU with ⟨u₁, hu₁, hyu₁⟩; exact ⟨u₁, hu₁, hyu₁⟩
      rcases hy_loc with ⟨u₁, hu₁, hyu₁⟩
      rcases ih (fun z hz ↦ hv z (List.mem_cons_of_mem y hz)) with ⟨u₂, hu₂, hvs⟩
      refine ⟨u₁ ++ u₂, fun x hx ↦ (List.mem_append.mp hx).elim (hu₁ x) (hu₂ x), fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzvs
      · exact skolemClosure_mono h (fun _ hx ↦ List.mem_append_left u₂ hx) hyu₁
      · exact skolemClosure_mono h (fun _ hx ↦ List.mem_append_right u₁ hx) (hvs z hzvs)
  rcases hex with ⟨u, hu, hvu⟩
  exact (skolemClosure_mem_skolemClosedSet h (ofList u) v hvu).trans fun x hx ↦
    Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨u, hu, hx⟩)

/-- Elementwise locality characterization of `x ∈ skolemClosure h a`. -/
theorem mem_skolemClosure_iff {h : List X → CountableSubset X} {a : CountableSubset X} {x : X} :
    x ∈ skolemClosure h a ↔
      x ∈ a ∨ ∃ u : List X, (∀ y ∈ u, y ∈ a) ∧ x ∈ skolemClosure h (ofList u) := by
  change x ∈ (skolemClosure h a : Set X) ↔ _
  rw [coe_skolemClosure]; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]; rfl

/-- For every finitary Skolem map `h : List X → CountableSubset X`, `skolemClosedSet h` is a club in
`CountableSubset X`. -/
theorem isClub_skolemClosedSet (h : List X → CountableSubset X) : IsClub (skolemClosedSet h) :=
  ⟨isOmegaChainClosed_skolemClosedSet h,
    fun a ↦ ⟨skolemClosure h a, skolemClosure_mem_skolemClosedSet h a, le_skolemClosure h a⟩⟩

/-- For any unary map `g : X → CountableSubset X`, the family `{a | ∀ x ∈ a, g x ≤ a}` is a club in
`CountableSubset X`. -/
theorem isClub_forall_mem (g : X → CountableSubset X) :
    IsClub {a : CountableSubset X | ∀ x ∈ a, g x ≤ a} := by
  let h : List X → CountableSubset X | [] => ⊥ | x :: _ => g x
  have heq : {a : CountableSubset X | ∀ x ∈ a, g x ≤ a} = skolemClosedSet h := by
    ext a
    refine ⟨fun ha u hu ↦ ?_, fun ha x hx ↦ ha [x] (by simpa using hx)⟩
    cases u with | nil => exact bot_le | cons x _ => exact ha x (hu x List.mem_cons_self)
  exact heq ▸ isClub_skolemClosedSet h

/-- For any countable sequence of unary maps `g : ℕ → X → CountableSubset X`, the family
`{a | ∀ n : ℕ, ∀ x ∈ a, g n x ≤ a}` is a club in `CountableSubset X`. -/
theorem isClub_forall_nat_mem (g : ℕ → X → CountableSubset X) :
    IsClub {a : CountableSubset X | ∀ n : ℕ, ∀ x ∈ a, g n x ≤ a} := by
  have heq : {a : CountableSubset X | ∀ n : ℕ, ∀ x ∈ a, g n x ≤ a} =
      ⋂ n : ℕ, {a : CountableSubset X | ∀ x ∈ a, g n x ≤ a} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact heq ▸ IsClub.iInter_nat fun n ↦ isClub_forall_mem (g n)

private def seqsOfLen : ℕ → List X → List (List X)
  | 0, _ => [[]]
  | k + 1, u => u.flatMap fun x ↦ (seqsOfLen k u).map (x :: ·)

private lemma mem_seqsOfLen_iff {u : List X} :
    ∀ {k : ℕ} {v : List X}, v ∈ seqsOfLen k u ↔ v.length = k ∧ ∀ x ∈ v, x ∈ u
  | 0, [] | 0, _ :: _ | _ + 1, [] => by simp [seqsOfLen]
  | k + 1, x :: w => by
    simp only [seqsOfLen, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
      Nat.add_right_cancel_iff, List.forall_mem_cons]
    exact ⟨fun ⟨_, hyu, _, hz, rfl, rfl⟩ ↦ ⟨(mem_seqsOfLen_iff.mp hz).1, hyu,
        (mem_seqsOfLen_iff.mp hz).2⟩,
      fun ⟨hlen, hxu, hwu⟩ ↦ ⟨x, hxu, w, mem_seqsOfLen_iff.mpr ⟨hlen, hwu⟩, rfl, rfl⟩⟩

private lemma le_foldr_sup_of_mem {b : CountableSubset X} :
    ∀ {L : List (CountableSubset X)}, b ∈ L → b ≤ L.foldr (· ⊔ ·) ⊥
  | [], hb => by simp at hb
  | _ :: _, hb => (List.mem_cons.mp hb).elim (fun h ↦ h ▸ le_sup_left)
      fun hbcs ↦ (le_foldr_sup_of_mem hbcs).trans le_sup_right

/-- Kueker's Theorem: every club `𝒞` in `CountableSubset X` contains `skolemClosedSet h` for some
finitary Skolem map `h : List X → CountableSubset X`. -/
theorem exists_skolemClosedSet_subset_of_isClub {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) :
    ∃ h : List X → CountableSubset X, skolemClosedSet h ⊆ 𝒞 := by
  choose pick hpick_mem hpick_le using fun b : CountableSubset X ↦ h𝒞.isCofinal b
  let kuekerLayer : ℕ → List X → CountableSubset X :=
    Nat.rec (fun u ↦ pick (ofList u)) fun n prev u ↦
      pick (ofList u ⊔ ((seqsOfLen n u).map prev).foldr (· ⊔ ·) ⊥)
  let h : List X → CountableSubset X := fun u ↦ kuekerLayer u.length u
  have hh_mem : ∀ u : List X, h u ∈ 𝒞 := fun u ↦ by cases u <;> exact hpick_mem _
  have hofList_le : ∀ u : List X, ofList u ≤ h u := fun u ↦ by
    cases u with | nil => exact hpick_le _ | cons _ _ => exact le_sup_left.trans (hpick_le _)
  have hstep_le : ∀ {v u : List X}, v.length + 1 = u.length → (∀ x ∈ v, x ∈ u) → h v ≤ h u := by
    intro v u hlen hvu
    cases u with
    | nil => simp at hlen
    | cons x xs =>
      have hvlen : v.length = xs.length := Nat.succ.inj hlen
      have hfold : kuekerLayer xs.length v ≤
          ((seqsOfLen xs.length (x :: xs)).map (kuekerLayer xs.length)).foldr (· ⊔ ·) ⊥ :=
        le_foldr_sup_of_mem (List.mem_map_of_mem (mem_seqsOfLen_iff.mpr ⟨hvlen, hvu⟩))
      have heq_hv : h v = kuekerLayer xs.length v := by simp [h, hvlen]
      exact heq_hv ▸ (hfold.trans le_sup_right).trans (hpick_le _)
  refine ⟨h, fun a ha ↦ ?_⟩
  by_cases habot : a = ⊥
  · subst habot; exact le_bot_iff.mp (ha [] (by simp)) ▸ hh_mem []
  · obtain ⟨e, he⟩ := (countable_coe a).exists_eq_range (nonempty_iff_ne_bot.mpr habot)
    let u : ℕ → List X := fun m ↦ (List.range (m + 1)).map e
    have hu_mem_a : ∀ m, ∀ x ∈ u m, x ∈ a := fun m x hx ↦ by
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      change e k ∈ (a : Set X); rw [he]; exact Set.mem_range_self k
    have hf_mono : Monotone (fun m ↦ h (u m)) :=
      monotone_nat_of_le_succ fun m ↦ hstep_le (by simp [u]) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hk)),
          rfl⟩
    have hsup_eq : omegaSup (fun m ↦ h (u m)) = a := by
      refine le_antisymm (omegaSup_le_iff.mpr fun m ↦ ha (u m) (hu_mem_a m)) fun x hx ↦ ?_
      rcases (he ▸ hx : x ∈ Set.range e) with ⟨m, rfl⟩
      exact le_omegaSup (fun n ↦ h (u n)) m (hofList_le (u m)
        (mem_ofList_iff.mpr (List.mem_map.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_self m), rfl⟩)))
    exact hsup_eq ▸ h𝒞.isOmegaChainClosed (fun m ↦ h (u m)) hf_mono fun m ↦ hh_mem (u m)

/-- Pulling back a club `𝒟` in `CountableSubset Y` along `comap π hπ` yields a club in
`CountableSubset X`. -/
theorem IsClub.preimage_comap {π : Y → X} (hπ : Function.Injective π)
    {𝒟 : Set (CountableSubset Y)} (h𝒟 : IsClub 𝒟) : IsClub (comap π hπ ⁻¹' 𝒟) := by
  refine ⟨fun f hf hmem ↦ ?_, fun a ↦ ?_⟩
  · change comap π hπ (omegaSup f) ∈ 𝒟
    rw [comap_omegaSup]
    exact h𝒟.isOmegaChainClosed (fun n ↦ comap π hπ (f n)) ((comap_mono hπ).comp hf) hmem
  · rcases h𝒟.isCofinal (comap π hπ a) with ⟨d, hd𝒟, had⟩
    refine ⟨a ⊔ map π d, ?_, le_sup_left⟩
    change comap π hπ (a ⊔ map π d) ∈ 𝒟
    rw [comap_sup, comap_map, sup_eq_right.mpr had]; exact hd𝒟

private lemma exists_list_map_eq_of_forall_mem_map {π : Y → X} {d : CountableSubset Y} :
    ∀ u : List X, (∀ x ∈ u, x ∈ map π d) → ∃ w : List Y, (∀ z ∈ w, z ∈ d) ∧ w.map π = u
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: xs, hu => by
    rcases mem_map_iff.mp (hu x List.mem_cons_self) with ⟨y, hyd, rfl⟩
    rcases exists_list_map_eq_of_forall_mem_map xs
      (fun z hz ↦ hu z (List.mem_cons_of_mem (π y) hz)) with ⟨w, hwd, hwmap⟩
    exact ⟨y :: w, List.forall_mem_cons.mpr ⟨hyd, hwd⟩, congrArg (π y :: ·) hwmap⟩

/-- Pushing forward a club `𝒞` in `CountableSubset X` along the trace map `comap π hπ` contains a
club in `CountableSubset Y`. -/
theorem IsClub.exists_isClub_subset_image_comap {π : Y → X} (hπ : Function.Injective π)
    {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) :
    ∃ 𝒟 : Set (CountableSubset Y), IsClub 𝒟 ∧ 𝒟 ⊆ comap π hπ '' 𝒞 := by
  rcases exists_skolemClosedSet_subset_of_isClub h𝒞 with ⟨h, hh𝒞⟩
  let g : List Y → CountableSubset Y := fun w ↦ comap π hπ (skolemClosure h (ofList (w.map π)))
  refine ⟨skolemClosedSet g, isClub_skolemClosedSet g, fun d hd ↦
    ⟨skolemClosure h (map π d), hh𝒞 (skolemClosure_mem_skolemClosedSet h (map π d)), ?_⟩⟩
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · rcases mem_skolemClosure_iff.mp (mem_comap_iff.mp hy) with hy_map | ⟨u, hu, hyu⟩
    · have hy_cm : y ∈ comap π hπ (map π d) := mem_comap_iff.mpr hy_map
      rwa [comap_map] at hy_cm
    · rcases exists_list_map_eq_of_forall_mem_map u hu with ⟨w, hwd, rfl⟩
      exact hd w hwd (mem_comap_iff.mpr hyu)
  · exact (map_le_comap_iff hπ).mp (le_skolemClosure h (map π d))

/-- The trace image `comap π hπ '' 𝒞` of any club `𝒞` in `CountableSubset X` belongs to
`clubFilter Y`. -/
theorem IsClub.image_comap_mem_clubFilter {π : Y → X} (hπ : Function.Injective π)
    {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) : comap π hπ '' 𝒞 ∈ clubFilter Y :=
  let ⟨𝒟, h𝒟, hsub⟩ := h𝒞.exists_isClub_subset_image_comap hπ; ⟨𝒟, h𝒟, hsub⟩

/-- Pushing forward a stationary family `𝒮` in `CountableSubset X` along `comap π hπ` yields a
stationary family in `CountableSubset Y`. -/
theorem IsStationary.image_comap {π : Y → X} (hπ : Function.Injective π)
    {𝒮 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮) :
    IsStationary (comap π hπ '' 𝒮) := fun 𝒟 h𝒟 ↦ by
  rcases h𝒮 (comap π hπ ⁻¹' 𝒟) (h𝒟.preimage_comap hπ) with ⟨a, ha𝒮, ha𝒟⟩
  exact ⟨comap π hπ a, Set.mem_image_of_mem (comap π hπ) ha𝒮, ha𝒟⟩

/-- Stationary lifting and projection equivalence: `comap π hπ ⁻¹' 𝒯` is stationary in
`CountableSubset X` if and only if `𝒯` is stationary in `CountableSubset Y`. -/
theorem isStationary_preimage_comap_iff {π : Y → X} (hπ : Function.Injective π)
    {𝒯 : Set (CountableSubset Y)} :
    IsStationary (comap π hπ ⁻¹' 𝒯) ↔ IsStationary 𝒯 := by
  refine ⟨fun h ↦ (h.image_comap hπ).mono (Set.image_preimage_subset _ _), fun h𝒯 𝒞 h𝒞 ↦ ?_⟩
  rcases h𝒞.exists_isClub_subset_image_comap hπ with ⟨𝒟, h𝒟, h𝒟sub⟩
  rcases h𝒯 𝒟 h𝒟 with ⟨d, hd𝒯, hd𝒟⟩
  rcases h𝒟sub hd𝒟 with ⟨a, ha𝒞, rfl⟩
  exact ⟨a, hd𝒯, ha𝒞⟩

end SkolemAndProjection

section Witnesses

/-- Concrete `[Nontrivial]` positive club witness: `Set.Ici (singleton ∅)` is a club in
`CountableSubset (Set ℕ)`. -/
theorem isClub_Ici_singleton_empty_set_nat :
    IsClub (Set.Ici (singleton (∅ : Set ℕ))) := isClub_Ici (singleton (∅ : Set ℕ))

/-- Concrete `[Nontrivial]` positive stationary witness: `Set.Ici (singleton ∅)` is stationary in
`CountableSubset (Set ℕ)`. -/
theorem isStationary_Ici_singleton_empty_set_nat :
    IsStationary (Set.Ici (singleton (∅ : Set ℕ))) :=
  isClub_Ici_singleton_empty_set_nat.isStationary

/-- `{⊥}` is $\omega$-chain closed in `CountableSubset (Set ℕ)`. -/
theorem isOmegaChainClosed_singleton_bot_set_nat :
    IsOmegaChainClosed ({⊥} : Set (CountableSubset (Set ℕ))) := isOmegaChainClosed_singleton ⊥

/-- `{⊥}` is not cofinal in `CountableSubset (Set ℕ)`. -/
theorem not_isCofinal_singleton_bot_set_nat :
    ¬ IsCofinal ({⊥} : Set (CountableSubset (Set ℕ))) := fun hcof ↦ by
  rcases hcof (singleton (∅ : Set ℕ)) with ⟨b, rfl, hle⟩
  exact notMem_bot (singleton_le_iff.mp hle)

/-- `{⊥}` is not a club in `CountableSubset (Set ℕ)` (separating `IsOmegaChainClosed` from
`IsClub`). -/
theorem not_isClub_singleton_bot_set_nat :
    ¬ IsClub ({⊥} : Set (CountableSubset (Set ℕ))) :=
  fun h ↦ not_isCofinal_singleton_bot_set_nat h.isCofinal

/-- `{⊥}` is not stationary in `CountableSubset (Set ℕ)`. -/
theorem not_isStationary_singleton_bot_set_nat :
    ¬ IsStationary ({⊥} : Set (CountableSubset (Set ℕ))) :=
  fun h ↦ not_isCofinal_singleton_bot_set_nat h.isCofinal

/-- The family of finite subsets `{a : CountableSubset (Set ℕ) | (a : Set (Set ℕ)).Finite}` is not
$\omega$-chain closed in `CountableSubset (Set ℕ)`. -/
theorem not_isOmegaChainClosed_finite_set_nat :
    ¬ IsOmegaChainClosed {a : CountableSubset (Set ℕ) | (a : Set (Set ℕ)).Finite} := by
  intro hclosed
  let f : ℕ → CountableSubset (Set ℕ) :=
    fun n ↦ ofList ((List.range n).map fun k : ℕ ↦ ({k} : Set ℕ))
  have hf_mono : Monotone f := fun m n hmn s hs ↦ by
    rcases List.mem_map.mp (mem_ofList_iff.mp hs) with ⟨k, hk, rfl⟩
    exact mem_ofList_iff.mpr (List.mem_map.mpr ⟨k,
      List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hmn), rfl⟩)
  have hsup_fin : (omegaSup f : Set (Set ℕ)).Finite :=
    hclosed f hf_mono fun _ ↦ finite_setOf_mem_list _
  refine Set.infinite_range_of_injective Set.singleton_injective (hsup_fin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_omegaSup_iff.mpr ⟨k + 1, mem_ofList_iff.mpr
    (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)⟩

/-- The family of finite subsets `{a : CountableSubset (Set ℕ) | (a : Set (Set ℕ)).Finite}` is not
cofinal in `CountableSubset (Set ℕ)`. -/
theorem not_isCofinal_finite_set_nat :
    ¬ IsCofinal {a : CountableSubset (Set ℕ) | (a : Set (Set ℕ)).Finite} := by
  intro hcof
  rcases hcof ⟨Set.range fun k : ℕ ↦ ({k} : Set ℕ), Set.countable_range _⟩ with ⟨_, hb_fin, hle⟩
  exact Set.infinite_range_of_injective Set.singleton_injective (hb_fin.subset hle)

end Witnesses

end CountableSubset

end Set

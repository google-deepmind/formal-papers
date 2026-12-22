module

public import PaperLib.SetTheory.FineStructureDeterminacy.Delta0Formulas
public import PaperLib.SetTheory.FineStructureDeterminacy.RelConstructible

/-!
# Cylindric Coding of Relativized Definable Powersets

This module implements a 6-tag cylindric semantic coding of
`ZFSet.relDefinablePowerset (a : ZFClass) t`:

1. **Finite-tuple spaces**: `zfNat`, `mkFnNat`, `pairFst`, `pairSnd`, `quad`, `tuplePower t n`,
   `tupleOfFn`, `powSeq t`.
2. **6-tag cylindric hierarchy**: `termsSet t`, `IsTerm`, `TermEval`, `defCodeBase a t`,
   `defCodeStep t D`, `defCodeLevel a t k`, `defCodeSeq a t`, `defCodeAll a t`.
3. **Characterization theorem**: `mem_relDefinablePowerset_iff_exists_defCodeAll`.

## Main declarations
* `ZFSet.zfNat`, `ZFSet.pairFst`, `ZFSet.pairSnd`, `ZFSet.mkFnNat`, `ZFSet.mkFnPrefix`,
  `ZFSet.quad`, `ZFSet.tuplePower`, `ZFSet.tupleOfFn`, `ZFSet.powSeq`.
* `ZFSet.termsSet`, `ZFSet.IsTerm`, `ZFSet.TermEval`, `ZFSet.termCode`, `ZFSet.defCodeBase`,
  `ZFSet.IsBaseEntry`, `ZFSet.defCodeStep`, `ZFSet.IsStepEntry`, `ZFSet.defCodeLevel`,
  `ZFSet.defCodeSeq`, `ZFSet.defCodeAll`, `ZFSet.defCodeLevel_functional`,
  `ZFSet.defCodeAll_functional`.
* `ZFSet.mem_relDefinablePowerset_iff_exists_defCodeAll`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace ZFSet

universe u

/-! ### Finite von Neumann ordinals, `ω`-sequences, and tuple spaces -/

/-- The finite von Neumann ordinal `k` as a `ZFSet.{u}`. -/
noncomputable def zfNat (k : ℕ) : ZFSet.{u} :=
  (k : Ordinal.{u}).toZFSet

@[simp] lemma zfNat_zero : zfNat.{u} 0 = ∅ := by
  simp [zfNat]

lemma zfNat_succ (k : ℕ) : zfNat.{u} (k + 1) = insert (zfNat.{u} k) (zfNat.{u} k) := by
  rw [zfNat, Nat.cast_succ, Ordinal.toZFSet_add_one, zfNat]

lemma zfNat_injective : Function.Injective zfNat.{u} := fun _ _ h ↦
  Nat.cast_injective (Ordinal.toZFSet_injective h)

@[simp] lemma zfNat_inj {i j : ℕ} : zfNat.{u} i = zfNat.{u} j ↔ i = j :=
  zfNat_injective.eq_iff

lemma zfNat_mem_zfNat_iff {i j : ℕ} : zfNat.{u} i ∈ zfNat.{u} j ↔ i < j := by
  simp [zfNat, Ordinal.toZFSet_mem_toZFSet_iff]

lemma zfNat_mem_omega (k : ℕ) : zfNat.{u} k ∈ (ZFSet.omega : ZFSet.{u}) := by
  rw [omega_eq_toZFSet_omega0, zfNat, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 k

lemma rank_zfNat (k : ℕ) : (zfNat.{u} k).rank = (k : Ordinal.{u}) :=
  Ordinal.rank_toZFSet (k : Ordinal.{u})

lemma mem_omega_iff_exists_zfNat {x : ZFSet.{u}} :
    x ∈ (ZFSet.omega : ZFSet.{u}) ↔ ∃ k : ℕ, x = zfNat.{u} k := by
  rw [omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Ordinal.natCast_lt_omega0 k, rfl⟩

lemma mem_zfNat_iff {n : ℕ} {x : ZFSet.{u}} :
    x ∈ zfNat.{u} n ↔ ∃ i < n, x = zfNat.{u} i := by
  rw [zfNat, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨i, by simpa using hβ, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩

lemma pair_ne_empty (a b : ZFSet.{u}) : pair a b ≠ ∅ := by
  intro h
  exact notMem_empty {a} (h ▸ mem_insert_iff.mpr (Or.inl rfl))

/-- First projection of a Kuratowski pair (returns `∅` on non-pairs). -/
noncomputable def pairFst (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ a b : ZFSet.{u}, p = pair a b then Classical.choose h else ∅

/-- Second projection of a Kuratowski pair (returns `∅` on non-pairs). -/
noncomputable def pairSnd (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ a b : ZFSet.{u}, p = pair a b then
    Classical.choose (Classical.choose_spec h) else ∅

@[simp] lemma pairFst_pair (a b : ZFSet.{u}) : pairFst (pair a b) = a := by
  classical
  have h : ∃ x y : ZFSet.{u}, pair a b = pair x y := ⟨a, b, rfl⟩
  simp only [pairFst, h, ↓reduceDIte]
  exact (pair_inj.mp (Classical.choose_spec (Classical.choose_spec h))).1.symm

@[simp] lemma pairSnd_pair (a b : ZFSet.{u}) : pairSnd (pair a b) = b := by
  classical
  have h : ∃ x y : ZFSet.{u}, pair a b = pair x y := ⟨a, b, rfl⟩
  simp only [pairSnd, h, ↓reduceDIte]
  exact (pair_inj.mp (Classical.choose_spec (Classical.choose_spec h))).2.symm

/-- Build a `ZFSet` function with domain `ZFSet.omega` from a Lean sequence `g : ℕ → ZFSet`. -/
noncomputable def mkFnNat (g : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun n : ℕ ↦ pair (zfNat.{u} n) (g n)

lemma mem_mkFnNat_iff {g : ℕ → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ mkFnNat g ↔ ∃ n : ℕ, p = pair (zfNat.{u} n) (g n) := by
  simp only [mkFnNat, mem_range, eq_comm]

lemma pair_mem_mkFnNat_iff {g : ℕ → ZFSet.{u}} {n : ℕ} {y : ZFSet.{u}} :
    pair (zfNat.{u} n) y ∈ mkFnNat g ↔ y = g n := by
  rw [mem_mkFnNat_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hnm, hy⟩ := pair_inj.mp hm
    obtain rfl := zfNat_injective hnm
    exact hy
  · rintro rfl
    exact ⟨n, rfl⟩

lemma isFn_mkFnNat (g : ℕ → ZFSet.{u}) : IsFn (mkFnNat g) ZFSet.omega := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, rfl⟩ := mem_mkFnNat_iff.mp hp
    exact ⟨zfNat n, zfNat_mem_omega n, g n, rfl⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx
    exact ⟨g n, pair_mem_mkFnNat_iff.mpr rfl⟩
  · intro x hx y1 y2 h1 h2
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx
    rw [pair_mem_mkFnNat_iff.mp h1, pair_mem_mkFnNat_iff.mp h2]

/-- Build a finite-prefix `ZFSet` function with domain `zfNat m` from `g : ℕ → ZFSet`. -/
noncomputable def mkFnPrefix (m : ℕ) (g : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Fin m ↦ pair (zfNat.{u} i.val) (g i.val)

lemma mem_mkFnPrefix_iff {m : ℕ} {g : ℕ → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ mkFnPrefix m g ↔ ∃ i < m, p = pair (zfNat.{u} i) (g i) := by
  simp only [mkFnPrefix, mem_range, Fin.exists_iff, exists_prop, eq_comm]

lemma pair_mem_mkFnPrefix_iff {m i : ℕ} {g : ℕ → ZFSet.{u}} {y : ZFSet.{u}} :
    pair (zfNat.{u} i) y ∈ mkFnPrefix m g ↔ i < m ∧ y = g i := by
  rw [mem_mkFnPrefix_iff]
  constructor
  · rintro ⟨j, hj, hp⟩
    obtain ⟨hij, hy⟩ := pair_inj.mp hp
    obtain rfl := zfNat_injective hij
    exact ⟨hj, hy⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

lemma isFn_mkFnPrefix (m : ℕ) (g : ℕ → ZFSet.{u}) : IsFn (mkFnPrefix m g) (zfNat.{u} m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_mkFnPrefix_iff.mp hp
    exact ⟨zfNat i, zfNat_mem_zfNat_iff.mpr hi, g i, rfl⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_zfNat_iff.mp hx
    exact ⟨g i, pair_mem_mkFnPrefix_iff.mpr ⟨hi, rfl⟩⟩
  · intro x hx y1 y2 h1 h2
    obtain ⟨i, _, rfl⟩ := mem_zfNat_iff.mp hx
    rw [(pair_mem_mkFnPrefix_iff.mp h1).2, (pair_mem_mkFnPrefix_iff.mp h2).2]

/-- Kuratowski quadruple `(a, (b, (c, d)))`. -/
def quad (a b c d : ZFSet.{u}) : ZFSet.{u} :=
  pair a (pair b (pair c d))

lemma quad_inj {a b c d a' b' c' d' : ZFSet.{u}} :
    quad a b c d = quad a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [quad, pair_inj]

lemma quad_ne_empty (a b c d : ZFSet.{u}) : quad a b c d ≠ ∅ :=
  pair_ne_empty a _

/-- `tuplePower t n` is the `ZFSet` of Kuratowski-encoded `n`-tuples `n → t`. -/
noncomputable def tuplePower (t : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => {∅}
  | n + 1 =>
    ZFSet.range fun p : (tuplePower t n × t) ↦
      insert (pair (zfNat.{u} n) p.2.val) p.1.val

lemma mem_tuplePower_zero {t s : ZFSet.{u}} :
    s ∈ tuplePower t 0 ↔ s = ∅ := by
  simp [tuplePower]

lemma mem_tuplePower_succ {t s : ZFSet.{u}} {n : ℕ} :
    s ∈ tuplePower t (n + 1) ↔
      ∃ s' ∈ tuplePower t n, ∃ y ∈ t, s = insert (pair (zfNat.{u} n) y) s' := by
  simp only [tuplePower, mem_range, Prod.exists, Subtype.exists, exists_prop, eq_comm]

/-- Canonical `ZFSet` encoding of `xs : Fin n → (t : Set ZFSet)` as a function `n → t`. -/
noncomputable def tupleOfFn {t : ZFSet.{u}} :
    {n : ℕ} → (Fin n → (t : Set ZFSet.{u})) → ZFSet.{u}
  | 0, _ => ∅
  | n + 1, xs =>
    insert (pair (zfNat.{u} n) (xs (Fin.last n)).val)
      (tupleOfFn fun i : Fin n ↦ xs i.castSucc)

lemma tupleOfFn_snoc {t : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → (t : Set ZFSet.{u})) (y : (t : Set ZFSet.{u})) :
    tupleOfFn (Fin.snoc xs y) = insert (pair (zfNat.{u} n) y.val) (tupleOfFn xs) := by
  simp [tupleOfFn]

lemma tupleOfFn_finOne {t : ZFSet.{u}} (z : (t : Set ZFSet.{u})) :
    tupleOfFn ![z] = {pair ∅ z.val} := by
  simp [tupleOfFn]

lemma tupleOfFn_mem_tuplePower {t : ZFSet.{u}} :
    ∀ {n : ℕ} (xs : Fin n → (t : Set ZFSet.{u})), tupleOfFn xs ∈ tuplePower t n
  | 0, _ => mem_tuplePower_zero.mpr rfl
  | n + 1, xs =>
    mem_tuplePower_succ.mpr
      ⟨tupleOfFn fun i ↦ xs i.castSucc, tupleOfFn_mem_tuplePower _,
        (xs (Fin.last n)).val, (xs (Fin.last n)).property, rfl⟩

lemma mem_tuplePower_iff_exists_tupleOfFn {t s : ZFSet.{u}} {n : ℕ} :
    s ∈ tuplePower t n ↔ ∃ xs : Fin n → (t : Set ZFSet.{u}), s = tupleOfFn xs := by
  induction n generalizing s with
  | zero =>
    rw [mem_tuplePower_zero]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ n ih =>
    rw [mem_tuplePower_succ]
    constructor
    · rintro ⟨s', hs', y, hy, rfl⟩
      obtain ⟨xs, rfl⟩ := ih.mp hs'
      exact ⟨Fin.snoc xs ⟨y, hy⟩, (tupleOfFn_snoc xs ⟨y, hy⟩).symm⟩
    · rintro ⟨xs, rfl⟩
      exact ⟨tupleOfFn fun i ↦ xs i.castSucc, tupleOfFn_mem_tuplePower _,
        (xs (Fin.last n)).val, (xs (Fin.last n)).property, rfl⟩

lemma pair_mem_tupleOfFn_iff {t : ZFSet.{u}} :
    ∀ {n : ℕ} (xs : Fin n → (t : Set ZFSet.{u})) (i : ℕ) (y : ZFSet.{u}),
      pair (zfNat.{u} i) y ∈ tupleOfFn xs ↔ ∃ hi : i < n, y = (xs ⟨i, hi⟩).val
  | 0, _, _, _ => by simp [tupleOfFn]
  | n + 1, xs, i, y => by
    rw [tupleOfFn, mem_insert_iff, pair_inj, zfNat_inj, pair_mem_tupleOfFn_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hi, rfl⟩)
      · exact ⟨Nat.lt_succ_self _, rfl⟩
      · exact ⟨Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨hlt, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

/-- The `ZFSet` function `ω → ZFSet` mapping `n ↦ tuplePower t n`. -/
noncomputable def powSeq (t : ZFSet.{u}) : ZFSet.{u} :=
  mkFnNat (tuplePower t)

lemma isFn_powSeq (t : ZFSet.{u}) : IsFn (powSeq t) ZFSet.omega :=
  isFn_mkFnNat _

lemma pair_mem_powSeq_iff {t y : ZFSet.{u}} {n : ℕ} :
    pair (zfNat.{u} n) y ∈ powSeq t ↔ y = tuplePower t n :=
  pair_mem_mkFnNat_iff

/-! ### Terms and 6-tag cylindric semantic hierarchy -/

/-- The set of all valid term codes over `t`: variable tags `(0, k)` for `k ∈ ω` and parameter
tags `(1, p)` for `p ∈ t`. -/
noncomputable def termsSet (t : ZFSet.{u}) : ZFSet.{u} :=
  prod {zfNat.{u} 0} ZFSet.omega ∪ prod {zfNat.{u} 1} t

lemma mem_termsSet_iff {t u : ZFSet.{u}} :
    u ∈ termsSet t ↔
      (∃ k : ℕ, u = pair (zfNat.{u} 0) (zfNat.{u} k)) ∨
      (∃ p ∈ t, u = pair (zfNat.{u} 1) p) := by
  rw [termsSet, mem_union, mem_prod, mem_prod]
  constructor
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [mem_singleton] at ha
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hb
      exact Or.inl ⟨k, ha ▸ rfl⟩
    · rw [mem_singleton] at ha
      exact Or.inr ⟨b, hb, ha ▸ rfl⟩
  · rintro (⟨k, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨zfNat 0, mem_singleton.mpr rfl, zfNat k, zfNat_mem_omega k, rfl⟩
    · exact Or.inr ⟨zfNat 1, mem_singleton.mpr rfl, p, hp, rfl⟩

/-- `u` is a valid term code for arity `n` and parameter domain `t`. -/
def IsTerm (n t u : ZFSet.{u}) : Prop :=
  (∃ i ∈ n, u = pair (zfNat.{u} 0) i) ∨ (∃ p ∈ t, u = pair (zfNat.{u} 1) p)

/-- Semantic evaluation of a term code `u` under tuple `s` yields value `v`. -/
def TermEval (n t s u v : ZFSet.{u}) : Prop :=
  (∃ i ∈ n, u = pair (zfNat.{u} 0) i ∧ pair i v ∈ s) ∨
  (∃ p ∈ t, u = pair (zfNat.{u} 1) p ∧ v = p)

/-- Encode a `Fin n ⊕ t` variable/parameter as a term code. -/
noncomputable def termCode {n : ℕ} {t : ZFSet.{u}} :
    (Fin n ⊕ (t : Set ZFSet.{u})) → ZFSet.{u}
  | Sum.inl i => pair (zfNat.{u} 0) (zfNat.{u} i.val)
  | Sum.inr p => pair (zfNat.{u} 1) p.val

lemma termCode_isTerm {n : ℕ} {t : ZFSet.{u}} (e : Fin n ⊕ (t : Set ZFSet.{u})) :
    IsTerm (zfNat.{u} n) t (termCode e) := by
  cases e with
  | inl i => exact Or.inl ⟨zfNat i.val, zfNat_mem_zfNat_iff.mpr i.isLt, rfl⟩
  | inr p => exact Or.inr ⟨p.val, p.property, rfl⟩

lemma isTerm_zfNat_iff {n : ℕ} {t u : ZFSet.{u}} :
    IsTerm (zfNat.{u} n) t u ↔ ∃ e : Fin n ⊕ (t : Set ZFSet.{u}), u = termCode e := by
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hi
      exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p, hp⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact termCode_isTerm e

lemma isTerm_mem_termsSet {n : ℕ} {t u : ZFSet.{u}} (hu : IsTerm (zfNat.{u} n) t u) :
    u ∈ termsSet t := by
  obtain ⟨e, rfl⟩ := isTerm_zfNat_iff.mp hu
  cases e with
  | inl i => exact mem_termsSet_iff.mpr (Or.inl ⟨i.val, rfl⟩)
  | inr p => exact mem_termsSet_iff.mpr (Or.inr ⟨p.val, p.property, rfl⟩)

lemma termEval_tupleOfFn_termCode {n : ℕ} {t : ZFSet.{u}}
    (xs : Fin n → (t : Set ZFSet.{u})) (e : Fin n ⊕ (t : Set ZFSet.{u})) (v : ZFSet.{u}) :
    TermEval (zfNat.{u} n) t (tupleOfFn xs) (termCode e) v ↔
      v = (Sum.elim xs id e).val := by
  cases e with
  | inl i =>
    simp only [TermEval, termCode, Sum.elim_inl]
    constructor
    · rintro (⟨j, _, hpair, hmem⟩ | ⟨p, _, hpair, _⟩)
      · obtain ⟨_, rfl⟩ := pair_inj.mp hpair
        obtain ⟨_, rfl⟩ := (pair_mem_tupleOfFn_iff xs i.val v).mp hmem
        rfl
      · exfalso
        exact Nat.zero_ne_one (zfNat_injective (pair_inj.mp hpair).1)
    · rintro rfl
      exact Or.inl ⟨zfNat i.val, zfNat_mem_zfNat_iff.mpr i.isLt, rfl,
        (pair_mem_tupleOfFn_iff xs i.val _).mpr ⟨i.isLt, rfl⟩⟩
  | inr p =>
    simp only [TermEval, termCode, Sum.elim_inr, id_eq]
    constructor
    · rintro (⟨j, _, hpair, _⟩ | ⟨q, _, hpair, rfl⟩)
      · exfalso
        exact Nat.one_ne_zero (zfNat_injective (pair_inj.mp hpair).1)
      · exact (pair_inj.mp hpair).2.symm
    · rintro rfl
      exact Or.inr ⟨p.val, p.property, rfl, rfl⟩

/-- Base cylindric relations `D_0(a, t)` for tags 0 (`falsum`), 1 (`equal`), 2 (`mem`), and
3 (`pred`). -/
noncomputable def defCodeBase (a t : ZFSet.{u}) : ZFSet.{u} :=
  let s0 := ZFSet.range fun n : ℕ ↦
    pair (quad (zfNat.{u} 0) (zfNat.{u} n) ∅ ∅) ∅
  let s1 := ZFSet.range fun x : (n : ℕ) × (Fin n ⊕ t) × (Fin n ⊕ t) ↦
    let u1 := termCode x.2.1
    let u2 := termCode x.2.2
    let R := (tuplePower t x.1).sep fun s ↦
      ∃ v ∈ t, TermEval (zfNat.{u} x.1) t s u1 v ∧ TermEval (zfNat.{u} x.1) t s u2 v
    pair (quad (zfNat.{u} 1) (zfNat.{u} x.1) u1 u2) R
  let s2 := ZFSet.range fun x : (n : ℕ) × (Fin n ⊕ t) × (Fin n ⊕ t) ↦
    let u1 := termCode x.2.1
    let u2 := termCode x.2.2
    let R := (tuplePower t x.1).sep fun s ↦
      ∃ v1 ∈ t, ∃ v2 ∈ t,
        TermEval (zfNat.{u} x.1) t s u1 v1 ∧ TermEval (zfNat.{u} x.1) t s u2 v2 ∧ v1 ∈ v2
    pair (quad (zfNat.{u} 2) (zfNat.{u} x.1) u1 u2) R
  let s3 := ZFSet.range fun x : (n : ℕ) × (Fin n ⊕ t) ↦
    let u1 := termCode x.2
    let R := (tuplePower t x.1).sep fun s ↦
      ∃ v ∈ t, TermEval (zfNat.{u} x.1) t s u1 v ∧ v ∈ a
    pair (quad (zfNat.{u} 3) (zfNat.{u} x.1) u1 ∅) R
  ((s0 ∪ s1) ∪ s2) ∪ s3

/-- Specification of membership in `defCodeBase a t`. -/
def IsBaseEntry (a t p : ZFSet.{u}) : Prop :=
  ∃ n : ℕ, ∃ c R : ZFSet.{u}, p = pair c R ∧ R ⊆ tuplePower t n ∧
    ((c = quad (zfNat.{u} 0) (zfNat.{u} n) ∅ ∅ ∧ R = ∅) ∨
     (∃ u1 u2 : ZFSet.{u}, IsTerm (zfNat.{u} n) t u1 ∧ IsTerm (zfNat.{u} n) t u2 ∧
        c = quad (zfNat.{u} 1) (zfNat.{u} n) u1 u2 ∧
        ∀ s ∈ tuplePower t n, s ∈ R ↔
          ∃ v ∈ t, TermEval (zfNat.{u} n) t s u1 v ∧ TermEval (zfNat.{u} n) t s u2 v) ∨
     (∃ u1 u2 : ZFSet.{u}, IsTerm (zfNat.{u} n) t u1 ∧ IsTerm (zfNat.{u} n) t u2 ∧
        c = quad (zfNat.{u} 2) (zfNat.{u} n) u1 u2 ∧
        ∀ s ∈ tuplePower t n, s ∈ R ↔
          ∃ v1 ∈ t, ∃ v2 ∈ t,
            TermEval (zfNat.{u} n) t s u1 v1 ∧ TermEval (zfNat.{u} n) t s u2 v2 ∧ v1 ∈ v2) ∨
     (∃ u1 : ZFSet.{u}, IsTerm (zfNat.{u} n) t u1 ∧
        c = quad (zfNat.{u} 3) (zfNat.{u} n) u1 ∅ ∧
        ∀ s ∈ tuplePower t n, s ∈ R ↔
          ∃ v ∈ t, TermEval (zfNat.{u} n) t s u1 v ∧ v ∈ a))

lemma mem_defCodeBase_iff {a t p : ZFSet.{u}} :
    p ∈ defCodeBase a t ↔ IsBaseEntry a t p := by
  constructor
  · intro hp
    simp only [defCodeBase, mem_union, mem_range] at hp
    rcases hp with ((⟨n, rfl⟩ | ⟨⟨n, e1, e2⟩, rfl⟩) | ⟨⟨n, e1, e2⟩, rfl⟩) | ⟨⟨n, e1⟩, rfl⟩
    · exact ⟨n, _, ∅, rfl, empty_subset _, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨n, _, _, rfl, sep_subset,
        Or.inr (Or.inl ⟨_, _, termCode_isTerm e1, termCode_isTerm e2, rfl,
          fun s hs ↦ by simp [hs]⟩)⟩
    · exact ⟨n, _, _, rfl, sep_subset,
        Or.inr (Or.inr (Or.inl ⟨_, _, termCode_isTerm e1, termCode_isTerm e2, rfl,
          fun s hs ↦ by simp [hs]⟩))⟩
    · exact ⟨n, _, _, rfl, sep_subset,
        Or.inr (Or.inr (Or.inr ⟨_, termCode_isTerm e1, rfl,
          fun s hs ↦ by simp [hs]⟩))⟩
  · rintro ⟨n, c, R, rfl, hRsub, hcase⟩
    simp only [defCodeBase, mem_union, mem_range]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨u1, u2, h1, h2, rfl, hR⟩ |
      ⟨u1, u2, h1, h2, rfl, hR⟩ | ⟨u1, h1, rfl, hR⟩
    · exact Or.inl (Or.inl (Or.inl ⟨n, rfl⟩))
    · obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      obtain ⟨e2, rfl⟩ := isTerm_zfNat_iff.mp h2
      refine Or.inl (Or.inl (Or.inr ⟨⟨n, e1, e2⟩, congrArg (pair _) ?_⟩))
      ext s; rw [mem_sep]
      exact ⟨fun ⟨hs, h⟩ ↦ (hR s hs).mpr h, fun hs ↦ ⟨hRsub hs, (hR s (hRsub hs)).mp hs⟩⟩
    · obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      obtain ⟨e2, rfl⟩ := isTerm_zfNat_iff.mp h2
      refine Or.inl (Or.inr ⟨⟨n, e1, e2⟩, congrArg (pair _) ?_⟩)
      ext s; rw [mem_sep]
      exact ⟨fun ⟨hs, h⟩ ↦ (hR s hs).mpr h, fun hs ↦ ⟨hRsub hs, (hR s (hRsub hs)).mp hs⟩⟩
    · obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      refine Or.inr ⟨⟨n, e1⟩, congrArg (pair _) ?_⟩
      ext s; rw [mem_sep]
      exact ⟨fun ⟨hs, h⟩ ↦ (hR s hs).mpr h, fun hs ↦ ⟨hRsub hs, (hR s (hRsub hs)).mp hs⟩⟩

/-- Inductive cylindric step `D_{k+1}` from `D_k`, adding tag 4 (`imp`) and tag 5 (`all`). -/
noncomputable def defCodeStep (t D : ZFSet.{u}) : ZFSet.{u} :=
  let s4 := ZFSet.range fun x :
      {q : ℕ × D × D //
        ∃ t1 a1 b1 R1 t2 a2 b2 R2 : ZFSet.{u},
          q.2.1.val = pair (quad t1 (zfNat.{u} q.1) a1 b1) R1 ∧
          q.2.2.val = pair (quad t2 (zfNat.{u} q.1) a2 b2) R2} ↦
    pair (quad (zfNat.{u} 4) (zfNat.{u} x.val.1) (pairFst x.val.2.1.val) (pairFst x.val.2.2.val))
      ((tuplePower t x.val.1 \ pairSnd x.val.2.1.val) ∪ pairSnd x.val.2.2.val)
  let s5 := ZFSet.range fun x :
      {q : ℕ × D //
        ∃ t1 a1 b1 R1 : ZFSet.{u},
          q.2.val = pair (quad t1 (zfNat.{u} (q.1 + 1)) a1 b1) R1} ↦
    let R := (tuplePower t x.val.1).sep fun s ↦
      ∀ y ∈ t, insert (pair (zfNat.{u} x.val.1) y) s ∈ pairSnd x.val.2.val
    pair (quad (zfNat.{u} 5) (zfNat.{u} x.val.1) (pairFst x.val.2.val) ∅) R
  (D ∪ s4) ∪ s5

/-- Specification of membership in `defCodeStep t D`. -/
def IsStepEntry (t D p : ZFSet.{u}) : Prop :=
  p ∈ D ∨
  (∃ n : ℕ, ∃ t1 a1 b1 R1 t2 a2 b2 R2 : ZFSet.{u},
    let c1 := quad t1 (zfNat.{u} n) a1 b1
    let c2 := quad t2 (zfNat.{u} n) a2 b2
    pair c1 R1 ∈ D ∧ pair c2 R2 ∈ D ∧
    p = pair (quad (zfNat.{u} 4) (zfNat.{u} n) c1 c2) ((tuplePower t n \ R1) ∪ R2)) ∨
  (∃ n : ℕ, ∃ t1 a1 b1 R1 : ZFSet.{u},
    let c1 := quad t1 (zfNat.{u} (n + 1)) a1 b1
    pair c1 R1 ∈ D ∧
    p = pair (quad (zfNat.{u} 5) (zfNat.{u} n) c1 ∅)
      ((tuplePower t n).sep fun s ↦ ∀ y ∈ t, insert (pair (zfNat.{u} n) y) s ∈ R1))

lemma mem_defCodeStep_iff {t D p : ZFSet.{u}} :
    p ∈ defCodeStep t D ↔ IsStepEntry t D p := by
  constructor
  · intro hp
    simp only [defCodeStep, mem_union, mem_range] at hp
    rcases hp with (hD | ⟨⟨⟨n, ⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hx⟩, rfl⟩) |
        ⟨⟨⟨n, ⟨p1, hp1⟩⟩, hx⟩, rfl⟩
    · exact Or.inl hD
    · refine Or.inr (Or.inl ?_)
      rcases hx with ⟨t1, a1, b1, R1, t2, a2, b2, R2, h1, h2⟩
      dsimp only at h1 h2 ⊢
      rw [h1, h2, pairFst_pair, pairFst_pair, pairSnd_pair, pairSnd_pair]
      exact ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, h1 ▸ hp1, h2 ▸ hp2, rfl⟩
    · refine Or.inr (Or.inr ?_)
      rcases hx with ⟨t1, a1, b1, R1, h1⟩
      dsimp only at h1 ⊢
      rw [h1, pairFst_pair, pairSnd_pair]
      exact ⟨n, t1, a1, b1, R1, h1 ▸ hp1, rfl⟩
  · rintro (hD | ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, h1, h2, rfl⟩ |
      ⟨n, t1, a1, b1, R1, h1, rfl⟩)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hD)))
    · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_range.mpr ?_))))
      refine ⟨⟨⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩,
        ⟨t1, a1, b1, R1, t2, a2, b2, R2, rfl, rfl⟩⟩, ?_⟩
      simp only [pairFst_pair, pairSnd_pair]
    · refine mem_union.mpr (Or.inr (mem_range.mpr ?_))
      refine ⟨⟨⟨_, ⟨_, h1⟩⟩, ⟨t1, a1, b1, R1, rfl⟩⟩, ?_⟩
      simp only [pairFst_pair, pairSnd_pair]

/-- The `k`-th cylindric level `D_k(a, t)`. -/
noncomputable def defCodeLevel (a t : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => defCodeBase a t
  | k + 1 => defCodeStep t (defCodeLevel a t k)

/-- The `ZFSet` sequence `ω → ZFSet` sending `k ↦ defCodeLevel a t k`. -/
noncomputable def defCodeSeq (a t : ZFSet.{u}) : ZFSet.{u} :=
  mkFnNat (defCodeLevel a t)

/-- The union `⋃_{k < ω} D_k(a, t)` of all cylindric coded relations over `(a, t)`. -/
noncomputable def defCodeAll (a t : ZFSet.{u}) : ZFSet.{u} :=
  iUnion fun k : ℕ ↦ defCodeLevel a t k

lemma defCodeLevel_subset_succ (a t : ZFSet.{u}) (k : ℕ) :
    defCodeLevel a t k ⊆ defCodeLevel a t (k + 1) :=
  fun _ hp ↦ mem_defCodeStep_iff.mpr (Or.inl hp)

lemma defCodeLevel_mono (a t : ZFSet.{u}) {k l : ℕ} (h : k ≤ l) :
    defCodeLevel a t k ⊆ defCodeLevel a t l := by
  induction l with
  | zero =>
    obtain rfl := Nat.le_zero.mp h
    exact subset_rfl
  | succ l ih =>
    rcases Nat.le_succ_iff.mp h with hkl | rfl
    · exact (ih hkl).trans (defCodeLevel_subset_succ a t l)
    · exact subset_rfl

lemma isFn_defCodeSeq (a t : ZFSet.{u}) : IsFn (defCodeSeq a t) ZFSet.omega :=
  isFn_mkFnNat _

lemma pair_mem_defCodeSeq_iff {a t y : ZFSet.{u}} {k : ℕ} :
    pair (zfNat.{u} k) y ∈ defCodeSeq a t ↔ y = defCodeLevel a t k :=
  pair_mem_mkFnNat_iff

lemma mem_defCodeAll_iff {a t p : ZFSet.{u}} :
    p ∈ defCodeAll a t ↔ ∃ k : ℕ, p ∈ defCodeLevel a t k := by
  simp [defCodeAll]

lemma defCodeLevel_shape {a t p : ZFSet.{u}} {k : ℕ} (hp : p ∈ defCodeLevel a t k) :
    ∃ tag < 6, ∃ n : ℕ, ∃ a1 a2 R : ZFSet.{u},
      p = pair (quad (zfNat.{u} tag) (zfNat.{u} n) a1 a2) R ∧ R ⊆ tuplePower t n := by
  induction k generalizing p with
  | zero =>
    obtain ⟨n, c, R, rfl, hRsub, hcase⟩ := mem_defCodeBase_iff.mp hp
    rcases hcase with ⟨rfl, rfl⟩ | ⟨u1, u2, _, _, rfl, _⟩ |
      ⟨u1, u2, _, _, rfl, _⟩ | ⟨u1, _, rfl, _⟩
    · exact ⟨0, by omega, n, ∅, ∅, ∅, rfl, hRsub⟩
    · exact ⟨1, by omega, n, u1, u2, R, rfl, hRsub⟩
    · exact ⟨2, by omega, n, u1, u2, R, rfl, hRsub⟩
    · exact ⟨3, by omega, n, u1, ∅, R, rfl, hRsub⟩
  | succ k ih =>
    rcases mem_defCodeStep_iff.mp hp with hp' |
      ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, _, h2, rfl⟩ |
      ⟨n, t1, a1, b1, R1, _, rfl⟩
    · exact ih hp'
    · obtain ⟨_, _, n2, _, _, _, heq2, hR2⟩ := ih h2
      obtain ⟨hquad, hR2eq⟩ := pair_inj.mp heq2
      obtain ⟨_, hn2, _, _⟩ := quad_inj.mp hquad
      have hn : n = n2 := zfNat_injective hn2
      refine ⟨4, by omega, n, _, _, _, rfl, fun s hs ↦ ?_⟩
      rcases mem_union.mp hs with hsd | hr2
      · exact (mem_sdiff.mp hsd).1
      · exact hn ▸ hR2 (hR2eq ▸ hr2)
    · exact ⟨5, by omega, n, _, ∅, _, rfl, sep_subset⟩

/-- Each cylindric level `defCodeLevel a t k` is single-valued: every formula code `c` determines
at most one relation `R`. -/
lemma defCodeLevel_functional {a t : ZFSet.{u}} :
    ∀ {k : ℕ} {c R1 R2 : ZFSet.{u}},
      pair c R1 ∈ defCodeLevel a t k → pair c R2 ∈ defCodeLevel a t k → R1 = R2 := by
  intro k
  induction k with
  | zero =>
    intro c R1 R2 h1 h2
    obtain ⟨n1, c1, R1', hp1, hsub1, hc1⟩ := mem_defCodeBase_iff.mp h1
    obtain ⟨n2, c2, R2', hp2, hsub2, hc2⟩ := mem_defCodeBase_iff.mp h2
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hp1
    obtain ⟨hce, rfl⟩ := pair_inj.mp hp2
    rcases hc1 with ⟨h1q, rfl⟩ | ⟨u1, u2, _, _, h1q, hR1⟩ |
      ⟨u1, u2, _, _, h1q, hR1⟩ | ⟨u1, _, h1q, hR1⟩
    · rcases hc2 with ⟨_, rfl⟩ | ⟨_, _, _, _, h2q, _⟩ |
        ⟨_, _, _, _, h2q, _⟩ | ⟨_, _, h2q, _⟩
      · rfl
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
    · rcases hc2 with ⟨h2q, _⟩ | ⟨v1, v2, _, _, h2q, hR2⟩ |
        ⟨_, _, _, _, h2q, _⟩ | ⟨_, _, h2q, _⟩
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · obtain ⟨_, hn, hu1, hu2⟩ := quad_inj.mp (h1q.symm.trans (hce.trans h2q))
        obtain rfl := zfNat_injective hn; subst hu1; subst hu2
        ext s
        exact ⟨fun hs ↦ (hR2 s (hsub1 hs)).mpr ((hR1 s (hsub1 hs)).mp hs),
               fun hs ↦ (hR1 s (hsub2 hs)).mpr ((hR2 s (hsub2 hs)).mp hs)⟩
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
    · rcases hc2 with ⟨h2q, _⟩ | ⟨_, _, _, _, h2q, _⟩ |
        ⟨v1, v2, _, _, h2q, hR2⟩ | ⟨_, _, h2q, _⟩
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · obtain ⟨_, hn, hu1, hu2⟩ := quad_inj.mp (h1q.symm.trans (hce.trans h2q))
        obtain rfl := zfNat_injective hn; subst hu1; subst hu2
        ext s
        exact ⟨fun hs ↦ (hR2 s (hsub1 hs)).mpr ((hR1 s (hsub1 hs)).mp hs),
               fun hs ↦ (hR1 s (hsub2 hs)).mpr ((hR2 s (hsub2 hs)).mp hs)⟩
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
    · rcases hc2 with ⟨h2q, _⟩ | ⟨_, _, _, _, h2q, _⟩ |
        ⟨_, _, _, _, h2q, _⟩ | ⟨v1, _, h2q, hR2⟩
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · exact absurd (zfNat_injective (quad_inj.mp (h1q.symm.trans (hce.trans h2q))).1) (by omega)
      · obtain ⟨_, hn, hu1, _⟩ := quad_inj.mp (h1q.symm.trans (hce.trans h2q))
        obtain rfl := zfNat_injective hn; subst hu1
        ext s
        exact ⟨fun hs ↦ (hR2 s (hsub1 hs)).mpr ((hR1 s (hsub1 hs)).mp hs),
               fun hs ↦ (hR1 s (hsub2 hs)).mpr ((hR2 s (hsub2 hs)).mp hs)⟩
  | succ k ih =>
    have hstep : ∀ {c R : ZFSet.{u}}, pair c R ∈ defCodeLevel a t (k + 1) →
        pair c R ∈ defCodeLevel a t k ∨
        (∃ n c1 c2 R1 R2, c = quad (zfNat.{u} 4) (zfNat.{u} n) c1 c2 ∧
          pair c1 R1 ∈ defCodeLevel a t k ∧ pair c2 R2 ∈ defCodeLevel a t k ∧
          R = (tuplePower t n \ R1) ∪ R2) ∨
        (∃ n c1 R1, c = quad (zfNat.{u} 5) (zfNat.{u} n) c1 ∅ ∧
          pair c1 R1 ∈ defCodeLevel a t k ∧
          R = (tuplePower t n).sep fun s ↦ ∀ y ∈ t, insert (pair (zfNat.{u} n) y) s ∈ R1) := by
      intro c R hp
      rcases mem_defCodeStep_iff.mp hp with hD |
        ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, h1, h2, hpe⟩ |
        ⟨n, t1, a1, b1, R1, h1, hpe⟩
      · exact Or.inl hD
      · obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
        exact Or.inr (Or.inl ⟨n, _, _, R1, R2, rfl, h1, h2, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
        exact Or.inr (Or.inr ⟨n, _, R1, rfl, h1, rfl⟩)
    have h4_inv : ∀ {m : ℕ} {n : ℕ} {c1 c2 R : ZFSet.{u}},
        pair (quad (zfNat.{u} 4) (zfNat.{u} n) c1 c2) R ∈ defCodeLevel a t m →
        ∃ R1 R2, pair c1 R1 ∈ defCodeLevel a t m ∧ pair c2 R2 ∈ defCodeLevel a t m ∧
          R = (tuplePower t n \ R1) ∪ R2 := by
      intro m
      induction m with
      | zero =>
        intro n c1 c2 R hp
        obtain ⟨_, _, _, hpe, _, hcase⟩ := mem_defCodeBase_iff.mp hp
        obtain ⟨hce, _⟩ := pair_inj.mp hpe
        rcases hcase with ⟨hq, _⟩ | ⟨_, _, _, _, hq, _⟩ |
          ⟨_, _, _, _, hq, _⟩ | ⟨_, _, hq, _⟩ <;>
          exact absurd (zfNat_injective (quad_inj.mp (hce.trans hq)).1) (by omega)
      | succ m ihm =>
        intro n c1 c2 R hp
        rcases mem_defCodeStep_iff.mp hp with hD |
          ⟨n', t1, a1, b1, R1, t2, a2, b2, R2, h1, h2, hpe⟩ |
          ⟨_, _, _, _, _, _, hpe⟩
        · obtain ⟨R1, R2, h1, h2, hR⟩ := ihm hD
          exact ⟨R1, R2, defCodeLevel_subset_succ a t m h1,
            defCodeLevel_subset_succ a t m h2, hR⟩
        · obtain ⟨hce, rfl⟩ := pair_inj.mp hpe
          obtain ⟨_, hn, hc1, hc2⟩ := quad_inj.mp hce
          obtain rfl := zfNat_injective hn; subst hc1; subst hc2
          exact ⟨R1, R2, defCodeLevel_subset_succ a t m h1,
            defCodeLevel_subset_succ a t m h2, rfl⟩
        · obtain ⟨hce, _⟩ := pair_inj.mp hpe
          exact absurd (zfNat_injective (quad_inj.mp hce).1) (by omega)
    have h5_inv : ∀ {m : ℕ} {n : ℕ} {c1 a2 R : ZFSet.{u}},
        pair (quad (zfNat.{u} 5) (zfNat.{u} n) c1 a2) R ∈ defCodeLevel a t m →
        ∃ R1, pair c1 R1 ∈ defCodeLevel a t m ∧
          R = (tuplePower t n).sep fun s ↦ ∀ y ∈ t, insert (pair (zfNat.{u} n) y) s ∈ R1 := by
      intro m
      induction m with
      | zero =>
        intro n c1 a2 R hp
        obtain ⟨_, _, _, hpe, _, hcase⟩ := mem_defCodeBase_iff.mp hp
        obtain ⟨hce, _⟩ := pair_inj.mp hpe
        rcases hcase with ⟨hq, _⟩ | ⟨_, _, _, _, hq, _⟩ |
          ⟨_, _, _, _, hq, _⟩ | ⟨_, _, hq, _⟩ <;>
          exact absurd (zfNat_injective (quad_inj.mp (hce.trans hq)).1) (by omega)
      | succ m ihm =>
        intro n c1 a2 R hp
        rcases mem_defCodeStep_iff.mp hp with hD |
          ⟨_, _, _, _, _, _, _, _, _, _, _, hpe⟩ |
          ⟨n', t1, a1, b1, R1, h1, hpe⟩
        · obtain ⟨R1, h1, hR⟩ := ihm hD
          exact ⟨R1, defCodeLevel_subset_succ a t m h1, hR⟩
        · obtain ⟨hce, _⟩ := pair_inj.mp hpe
          exact absurd (zfNat_injective (quad_inj.mp hce).1) (by omega)
        · obtain ⟨hce, rfl⟩ := pair_inj.mp hpe
          obtain ⟨_, hn, hc1, _⟩ := quad_inj.mp hce
          obtain rfl := zfNat_injective hn; subst hc1
          exact ⟨R1, defCodeLevel_subset_succ a t m h1, rfl⟩
    intro c R1 R2 h1 h2
    rcases hstep h1 with h1k | ⟨n, c1, c2, A1, A2, rfl, ha1, ha2, rfl⟩ |
        ⟨n, c1, A1, rfl, ha1, rfl⟩
    · rcases hstep h2 with h2k | ⟨n, c1, c2, B1, B2, rfl, hb1, hb2, rfl⟩ |
          ⟨n, c1, B1, rfl, hb1, rfl⟩
      · exact ih h1k h2k
      · obtain ⟨A1, A2, ha1, ha2, rfl⟩ := h4_inv h1k
        rw [ih ha1 hb1, ih ha2 hb2]
      · obtain ⟨A1, ha1, rfl⟩ := h5_inv h1k
        rw [ih ha1 hb1]
    · rcases hstep h2 with h2k | ⟨n', c1', c2', B1, B2, hq, hb1, hb2, rfl⟩ |
          ⟨_, _, _, hq, _, _⟩
      · obtain ⟨B1, B2, hb1, hb2, rfl⟩ := h4_inv h2k
        rw [ih ha1 hb1, ih ha2 hb2]
      · obtain ⟨_, hn, hc1, hc2⟩ := quad_inj.mp hq
        obtain rfl := zfNat_injective hn; subst hc1; subst hc2
        rw [ih ha1 hb1, ih ha2 hb2]
      · exact absurd (zfNat_injective (quad_inj.mp hq).1) (by omega)
    · rcases hstep h2 with h2k | ⟨_, _, _, _, _, hq, _, _, _⟩ |
          ⟨n', c1', B1, hq, hb1, rfl⟩
      · obtain ⟨B1, hb1, rfl⟩ := h5_inv h2k
        rw [ih ha1 hb1]
      · exact absurd (zfNat_injective (quad_inj.mp hq).1) (by omega)
      · obtain ⟨_, hn, hc1, _⟩ := quad_inj.mp hq
        obtain rfl := zfNat_injective hn; subst hc1
        rw [ih ha1 hb1]

/-- The full cylindric coding relation `defCodeAll a t` is single-valued on formula codes. -/
lemma defCodeAll_functional {a t c R1 R2 : ZFSet.{u}}
    (h1 : pair c R1 ∈ defCodeAll a t) (h2 : pair c R2 ∈ defCodeAll a t) : R1 = R2 := by
  obtain ⟨k1, hk1⟩ := mem_defCodeAll_iff.mp h1
  obtain ⟨k2, hk2⟩ := mem_defCodeAll_iff.mp h2
  exact defCodeLevel_functional
    (defCodeLevel_mono a t (le_max_left k1 k2) hk1)
    (defCodeLevel_mono a t (le_max_right k1 k2) hk2)

/-! ### Exact equivalence between `defCodeAll` and `relDefinablePowerset` -/

private lemma term_eq_var_setWithPred {α : Type*} (u : Language.setWithPred.Term α) :
    ∃ x : α, u = Term.var x := by
  cases u with
  | var x => exact ⟨x, rfl⟩
  | func f _ => exact Empty.elim f

private lemma exists_defCodeLevel_of_boundedFormula (a t : ZFSet.{u}) :
    ∀ {n : ℕ} (φ : Language.setWithPred.BoundedFormula (t : ZFClass.{u}) n),
      let _ : Language.setWithPred.Structure (t : ZFClass.{u}) :=
        ZFClass.setWithPredStructure (a : ZFClass.{u}) (t : ZFClass.{u})
      ∃ k : ℕ, ∃ tag a1 a2 R : ZFSet.{u},
        pair (quad tag (zfNat.{u} n) a1 a2) R ∈ defCodeLevel a t k ∧
        ∀ xs : Fin n → (t : Set ZFSet.{u}),
          tupleOfFn xs ∈ R ↔ φ.Realize id xs := by
  intro n φ
  let _ : Language.setWithPred.Structure (t : ZFClass.{u}) :=
    ZFClass.setWithPredStructure (a : ZFClass.{u}) (t : ZFClass.{u})
  induction φ with
  | falsum =>
    rename_i n
    refine ⟨0, zfNat 0, ∅, ∅, ∅, mem_defCodeBase_iff.mpr
      ⟨n, _, ∅, rfl, empty_subset _, Or.inl ⟨rfl, rfl⟩⟩, fun xs ↦ by
        simp [BoundedFormula.Realize]⟩
  | equal t1 t2 =>
    rename_i n
    obtain ⟨x1, rfl⟩ := term_eq_var_setWithPred t1
    obtain ⟨x2, rfl⟩ := term_eq_var_setWithPred t2
    let e1 : Fin n ⊕ (t : Set ZFSet.{u}) := Sum.swap x1
    let e2 : Fin n ⊕ (t : Set ZFSet.{u}) := Sum.swap x2
    let R := (tuplePower t n).sep fun s ↦
      ∃ v ∈ t, TermEval (zfNat.{u} n) t s (termCode e1) v ∧
        TermEval (zfNat.{u} n) t s (termCode e2) v
    refine ⟨0, zfNat 1, termCode e1, termCode e2, R,
      mem_defCodeBase_iff.mpr ⟨n, _, R, rfl, sep_subset,
        Or.inr (Or.inl ⟨_, _, termCode_isTerm e1, termCode_isTerm e2, rfl,
          fun s hs ↦ by simp [R, hs]⟩)⟩, fun xs ↦ ?_⟩
    rw [mem_sep, and_iff_right (tupleOfFn_mem_tuplePower xs)]
    simp only [termEval_tupleOfFn_termCode]
    have hs1 : Sum.elim xs id e1 = Sum.elim id xs x1 := by cases x1 <;> rfl
    have hs2 : Sum.elim xs id e2 = Sum.elim id xs x2 := by cases x2 <;> rfl
    rw [hs1, hs2]
    change (∃ v ∈ t, v = (Sum.elim id xs x1).val ∧ v = (Sum.elim id xs x2).val) ↔
      Sum.elim id xs x1 = Sum.elim id xs x2
    constructor
    · rintro ⟨v, _, rfl, h2⟩; exact Subtype.ext h2
    · intro h; exact ⟨(Sum.elim id xs x1).val,
        (Sum.elim id xs x1).property, rfl, congrArg Subtype.val h⟩
  | rel relSymb ts =>
    rename_i n l
    cases relSymb with
    | mem =>
      obtain ⟨x1, hx1⟩ := term_eq_var_setWithPred (ts 0)
      obtain ⟨x2, hx2⟩ := term_eq_var_setWithPred (ts 1)
      let e1 : Fin n ⊕ (t : Set ZFSet.{u}) := Sum.swap x1
      let e2 : Fin n ⊕ (t : Set ZFSet.{u}) := Sum.swap x2
      let R := (tuplePower t n).sep fun s ↦
        ∃ v1 ∈ t, ∃ v2 ∈ t,
          TermEval (zfNat.{u} n) t s (termCode e1) v1 ∧
          TermEval (zfNat.{u} n) t s (termCode e2) v2 ∧ v1 ∈ v2
      refine ⟨0, zfNat 2, termCode e1, termCode e2, R,
        mem_defCodeBase_iff.mpr ⟨n, _, R, rfl, sep_subset,
          Or.inr (Or.inr (Or.inl ⟨_, _, termCode_isTerm e1, termCode_isTerm e2, rfl,
            fun s hs ↦ by simp [R, hs]⟩))⟩, fun xs ↦ ?_⟩
      rw [mem_sep, and_iff_right (tupleOfFn_mem_tuplePower xs)]
      simp only [termEval_tupleOfFn_termCode]
      have hs1 : Sum.elim xs id e1 = Sum.elim id xs x1 := by cases x1 <;> rfl
      have hs2 : Sum.elim xs id e2 = Sum.elim id xs x2 := by cases x2 <;> rfl
      rw [hs1, hs2]
      change (∃ v1 ∈ t, ∃ v2 ∈ t,
        v1 = (Sum.elim id xs x1).val ∧ v2 = (Sum.elim id xs x2).val ∧ v1 ∈ v2) ↔
          (Term.realize (Sum.elim id xs) (ts 0)).val ∈ (Term.realize (Sum.elim id xs) (ts 1)).val
      rw [hx1, hx2]; simp only [Term.realize_var]
      constructor
      · rintro ⟨_, _, _, _, rfl, rfl, hm⟩; exact hm
      · intro hm; exact ⟨_, (Sum.elim id xs x1).property, _,
          (Sum.elim id xs x2).property, rfl, rfl, hm⟩
    | pred =>
      obtain ⟨x1, hx1⟩ := term_eq_var_setWithPred (ts 0)
      let e1 : Fin n ⊕ (t : Set ZFSet.{u}) := Sum.swap x1
      let R := (tuplePower t n).sep fun s ↦
        ∃ v ∈ t, TermEval (zfNat.{u} n) t s (termCode e1) v ∧ v ∈ a
      refine ⟨0, zfNat 3, termCode e1, ∅, R,
        mem_defCodeBase_iff.mpr ⟨n, _, R, rfl, sep_subset,
          Or.inr (Or.inr (Or.inr ⟨_, termCode_isTerm e1, rfl,
            fun s hs ↦ by simp [R, hs]⟩))⟩, fun xs ↦ ?_⟩
      rw [mem_sep, and_iff_right (tupleOfFn_mem_tuplePower xs)]
      simp only [termEval_tupleOfFn_termCode]
      have hs1 : Sum.elim xs id e1 = Sum.elim id xs x1 := by cases x1 <;> rfl
      rw [hs1]
      change (∃ v ∈ t, v = (Sum.elim id xs x1).val ∧ v ∈ a) ↔
        (Term.realize (Sum.elim id xs) (ts 0)).val ∈ a
      rw [hx1]; simp only [Term.realize_var]
      constructor
      · rintro ⟨_, _, rfl, hm⟩; exact hm
      · intro hm; exact ⟨_, (Sum.elim id xs x1).property, rfl, hm⟩
  | imp φ1 φ2 ih1 ih2 =>
    rename_i n
    obtain ⟨k1, t1, a1, b1, R1, h1, hr1⟩ := ih1
    obtain ⟨k2, t2, a2, b2, R2, h2, hr2⟩ := ih2
    let k := max k1 k2
    have h1' : pair (quad t1 (zfNat.{u} n) a1 b1) R1 ∈ defCodeLevel a t k :=
      defCodeLevel_mono a t (le_max_left k1 k2) h1
    have h2' : pair (quad t2 (zfNat.{u} n) a2 b2) R2 ∈ defCodeLevel a t k :=
      defCodeLevel_mono a t (le_max_right k1 k2) h2
    refine ⟨k + 1, zfNat 4, quad t1 (zfNat.{u} n) a1 b1, quad t2 (zfNat.{u} n) a2 b2,
      (tuplePower t n \ R1) ∪ R2,
      mem_defCodeStep_iff.mpr (Or.inr (Or.inl ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, h1', h2', rfl⟩)),
      fun xs ↦ ?_⟩
    rw [mem_union, mem_sdiff, and_iff_right (tupleOfFn_mem_tuplePower xs), hr1 xs, hr2 xs,
      BoundedFormula.realize_imp, imp_iff_not_or]
  | all φ ih =>
    rename_i n
    obtain ⟨k, t1, a1, b1, R1, h1, hr1⟩ := ih
    let R := (tuplePower t n).sep fun s ↦ ∀ y ∈ t, insert (pair (zfNat.{u} n) y) s ∈ R1
    refine ⟨k + 1, zfNat 5, quad t1 (zfNat.{u} (n + 1)) a1 b1, ∅, R,
      mem_defCodeStep_iff.mpr (Or.inr (Or.inr ⟨n, t1, a1, b1, R1, h1, rfl⟩)), fun xs ↦ ?_⟩
    rw [mem_sep, and_iff_right (tupleOfFn_mem_tuplePower xs), BoundedFormula.realize_all]
    constructor
    · intro h y
      exact (hr1 (Fin.snoc xs y)).mp (tupleOfFn_snoc xs y ▸ h y.val y.property)
    · intro h y hy
      rw [← tupleOfFn_snoc xs ⟨y, hy⟩]
      exact (hr1 (Fin.snoc xs ⟨y, hy⟩)).mpr (h ⟨y, hy⟩)

private lemma exists_boundedFormula_of_defCodeLevel (a t : ZFSet.{u}) :
    ∀ {k n : ℕ} {tag a1 a2 R : ZFSet.{u}},
      pair (quad tag (zfNat.{u} n) a1 a2) R ∈ defCodeLevel a t k →
      let _ : Language.setWithPred.Structure (t : ZFClass.{u}) :=
        ZFClass.setWithPredStructure (a : ZFClass.{u}) (t : ZFClass.{u})
      ∃ φ : Language.setWithPred.BoundedFormula (t : ZFClass.{u}) n,
        ∀ xs : Fin n → (t : Set ZFSet.{u}),
          tupleOfFn xs ∈ R ↔ φ.Realize id xs := by
  intro k
  let _ : Language.setWithPred.Structure (t : ZFClass.{u}) :=
    ZFClass.setWithPredStructure (a : ZFClass.{u}) (t : ZFClass.{u})
  induction k with
  | zero =>
    intro n tag a1 a2 R hp
    obtain ⟨n', c, R', hpe, _, hcase⟩ := mem_defCodeBase_iff.mp hp
    obtain ⟨hce, rfl⟩ := pair_inj.mp hpe
    rcases hcase with ⟨hq, rfl⟩ | ⟨u1, u2, h1, h2, hq, hR⟩ |
      ⟨u1, u2, h1, h2, hq, hR⟩ | ⟨u1, h1, hq, hR⟩
    · refine ⟨⊥, fun xs ↦ by simp⟩
    · obtain ⟨_, hn, _, _⟩ := quad_inj.mp (hce.trans hq)
      obtain rfl := zfNat_injective hn
      obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      obtain ⟨e2, rfl⟩ := isTerm_zfNat_iff.mp h2
      refine ⟨(Term.var (Sum.swap e1)).bdEqual (Term.var (Sum.swap e2)), fun xs ↦ ?_⟩
      rw [hR _ (tupleOfFn_mem_tuplePower xs)]
      simp only [BoundedFormula.realize_bdEqual, Term.realize_var, termEval_tupleOfFn_termCode]
      have hs1 : Sum.elim id xs (Sum.swap e1) = Sum.elim xs id e1 := by cases e1 <;> rfl
      have hs2 : Sum.elim id xs (Sum.swap e2) = Sum.elim xs id e2 := by cases e2 <;> rfl
      rw [hs1, hs2]
      constructor
      · rintro ⟨v, _, rfl, h2⟩; exact Subtype.ext h2
      · intro h; exact ⟨_, (Sum.elim xs id e1).property, rfl, congrArg Subtype.val h⟩
    · obtain ⟨_, hn, _, _⟩ := quad_inj.mp (hce.trans hq)
      obtain rfl := zfNat_injective hn
      obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      obtain ⟨e2, rfl⟩ := isTerm_zfNat_iff.mp h2
      refine ⟨Language.setWithPredMemSymb.boundedFormula₂
        (Term.var (Sum.swap e1)) (Term.var (Sum.swap e2)), fun xs ↦ ?_⟩
      rw [hR _ (tupleOfFn_mem_tuplePower xs)]
      simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel, termEval_tupleOfFn_termCode]
      have hs1 : Sum.elim id xs (Sum.swap e1) = Sum.elim xs id e1 := by cases e1 <;> rfl
      have hs2 : Sum.elim id xs (Sum.swap e2) = Sum.elim xs id e2 := by cases e2 <;> rfl
      change (∃ v1 ∈ t, ∃ v2 ∈ t,
        v1 = (Sum.elim xs id e1).val ∧ v2 = (Sum.elim xs id e2).val ∧ v1 ∈ v2) ↔
          (Term.realize (Sum.elim id xs) (Term.var e1.swap)).val ∈
            (Term.realize (Sum.elim id xs) (Term.var e2.swap)).val
      simp only [Term.realize_var, hs1, hs2]
      constructor
      · rintro ⟨_, _, _, _, rfl, rfl, hm⟩; exact hm
      · intro hm; exact ⟨_, (Sum.elim xs id e1).property, _,
          (Sum.elim xs id e2).property, rfl, rfl, hm⟩
    · obtain ⟨_, hn, _, _⟩ := quad_inj.mp (hce.trans hq)
      obtain rfl := zfNat_injective hn
      obtain ⟨e1, rfl⟩ := isTerm_zfNat_iff.mp h1
      refine ⟨Language.setWithPredPredSymb.boundedFormula₁ (Term.var (Sum.swap e1)), fun xs ↦ ?_⟩
      rw [hR _ (tupleOfFn_mem_tuplePower xs)]
      simp only [Relations.boundedFormula₁, BoundedFormula.realize_rel, termEval_tupleOfFn_termCode]
      have hs1 : Sum.elim id xs (Sum.swap e1) = Sum.elim xs id e1 := by cases e1 <;> rfl
      change (∃ v ∈ t, v = (Sum.elim xs id e1).val ∧ v ∈ a) ↔
        (Term.realize (Sum.elim id xs) (Term.var e1.swap)).val ∈ a
      simp only [Term.realize_var, hs1]
      constructor
      · rintro ⟨_, _, rfl, hm⟩; exact hm
      · intro hm; exact ⟨_, (Sum.elim xs id e1).property, rfl, hm⟩
  | succ k ih =>
    intro n tag a1 a2 R hp
    rcases mem_defCodeStep_iff.mp hp with hD |
      ⟨n', t1, c1a, c1b, R1, t2, c2a, c2b, R2, h1, h2, hpe⟩ |
      ⟨n', t1, c1a, c1b, R1, h1, hpe⟩
    · exact ih hD
    · obtain ⟨hce, rfl⟩ := pair_inj.mp hpe
      obtain ⟨_, hn, _, _⟩ := quad_inj.mp hce
      obtain rfl := zfNat_injective hn
      obtain ⟨φ1, hφ1⟩ := ih h1
      obtain ⟨φ2, hφ2⟩ := ih h2
      refine ⟨φ1.imp φ2, fun xs ↦ ?_⟩
      rw [mem_union, mem_sdiff, and_iff_right (tupleOfFn_mem_tuplePower xs), hφ1 xs, hφ2 xs,
        BoundedFormula.realize_imp, imp_iff_not_or]
    · obtain ⟨hce, rfl⟩ := pair_inj.mp hpe
      obtain ⟨_, hn, _, _⟩ := quad_inj.mp hce
      obtain rfl := zfNat_injective hn
      obtain ⟨φ1, hφ1⟩ := ih h1
      refine ⟨φ1.all, fun xs ↦ ?_⟩
      rw [mem_sep, and_iff_right (tupleOfFn_mem_tuplePower xs), BoundedFormula.realize_all]
      constructor
      · intro h y
        exact (hφ1 (Fin.snoc xs y)).mp (tupleOfFn_snoc xs y ▸ h y.val y.property)
      · intro h y hy
        rw [← tupleOfFn_snoc xs ⟨y, hy⟩]
        exact (hφ1 (Fin.snoc xs ⟨y, hy⟩)).mpr (h ⟨y, hy⟩)

/-- **Cylindric characterization of `relDefinablePowerset`**: `y ∈ relDefinablePowerset a t` iff
`y ⊆ t` and `y` is cut out by some 1-ary coded relation `(c, R) ∈ defCodeAll a t`. -/
theorem mem_relDefinablePowerset_iff_exists_defCodeAll {a t y : ZFSet.{u}} :
    y ∈ relDefinablePowerset (a : ZFClass.{u}) t ↔
      y ⊆ t ∧
        ∃ tag a1 a2 R : ZFSet.{u},
          pair (quad tag (zfNat.{u} 1) a1 a2) R ∈ defCodeAll a t ∧
          ∀ z ∈ t, z ∈ y ↔ {pair ∅ z} ∈ R := by
  rw [mem_relDefinablePowerset_iff]
  let _ : Language.setWithPred.Structure (t : ZFClass.{u}) :=
    ZFClass.setWithPredStructure (a : ZFClass.{u}) (t : ZFClass.{u})
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    let ψ : Language.setWithPred.BoundedFormula (t : ZFClass.{u}) 1 :=
      BoundedFormula.relabel (id : (t : ZFClass.{u}) ⊕ Fin 1 → (t : ZFClass.{u}) ⊕ Fin 1) φ
    obtain ⟨k, tag, a1, a2, R, hmem, hR⟩ := exists_defCodeLevel_of_boundedFormula a t ψ
    refine ⟨tag, a1, a2, R, mem_defCodeAll_iff.mpr ⟨k, hmem⟩, fun z hz ↦ ?_⟩
    have hz' := hφ ⟨z, hz⟩
    have hψ : ψ.Realize id ![⟨z, hz⟩] ↔ φ.Realize (Sum.elim id ![⟨z, hz⟩]) := by
      dsimp only [ψ]
      rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
        Function.comp_id, Function.comp_id]
      exact iff_of_eq (congrArg (BoundedFormula.Realize φ (Sum.elim id ![⟨z, hz⟩]))
        (Subsingleton.elim _ default))
    have h1 := hR ![⟨z, hz⟩]
    rw [tupleOfFn_finOne] at h1
    exact hz'.trans (hψ.symm.trans h1.symm)
  · rintro ⟨tag, a1, a2, R, hmem, hR⟩
    obtain ⟨k, hk⟩ := mem_defCodeAll_iff.mp hmem
    obtain ⟨ψ, hψ⟩ := exists_boundedFormula_of_defCodeLevel a t hk
    refine ⟨ψ.toFormula, fun z ↦ ?_⟩
    have h1 := hψ ![z]
    rw [tupleOfFn_finOne] at h1
    have h2 : ψ.toFormula.Realize (Sum.elim id ![z]) ↔ ψ.Realize id ![z] := by
      simp [BoundedFormula.realize_toFormula]
    exact (hR z.val z.property).trans (h1.trans h2.symm)

end ZFSet

end

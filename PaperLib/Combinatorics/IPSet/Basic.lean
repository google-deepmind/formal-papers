module

public import PaperLib.Combinatorics.Ramsey.FiniteIP
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice

/-!
# Semigroup `IP`, `IP_r`, `IP*`, and `IP_r*` Families, Hindman Filter, and Hierarchy Separation

This module develops infinite and bounded finite-sums relations in arbitrary additive semigroups,
the families of $\mathrm{IP}$-sets and $\mathrm{IP}_r$-sets, their dual families $\mathrm{IP}^*$
and $\mathrm{IP}_r^*$, the proper $\mathrm{IP}^*$ filter via Hindman's finite-sums theorem,
multiplicative dilation invariance in $\mathbb{N}_+$ and $\mathbb{Z}$, and Furstenberg's $2$-adic
separation of $\mathrm{IP}^*$ from $\bigcup_{r \ge 1} \mathrm{IP}_r^*$:

1. **Bounded ordered finite sums (`Hindman.FSFin`)**: Inductive finite-sums predicate on `Fin r → S`
   for any `[AddSemigroup S]` without requiring `0`, structural transport (`FSFin.singleton`,
   `FSFin.castLE`, `FSFin.toFS`, `FS.map`, `FSFin.map`), and nonempty `Finset`-sum characterizations
   on `[AddCommMonoid M]` and `ℕ+`.
2. **$\mathrm{IP}$, $\mathrm{IP}_r$, $\mathrm{IP}^*$, and $\mathrm{IP}_r^*$ families (`Set`)**:
   `Set.IsIPSet`, `Set.IsIPrSet`, `Set.IsIPStar`, `Set.IsIPrStar`, monotonicity and hierarchy
   inclusions (`IsIPSet.isIPrSet`, `IsIPrStar.isIPStar`), Hindman partition regularity
   (`Set.hasRamseyProperty_setOf_isIPSet`), finite intersection closure (`IsIPStar.inter`,
   `IsIPStar.biInter_finset`), and the canonical proper filter `Set.ipStarFilter`.
3. **Multiplicative dilation invariance and Furstenberg separation**: Dilation closure
   `Set.IsIPStar.smul_pnat` on `ℕ+` and `Set.IsIPStar.smul_int` on `ℤ`, the sharp $\mathrm{IP}_m^*$
   threshold for $m \cdot \mathbb{N}_+$, and Furstenberg's $2$-adic valuation set
   `Set.twoPowTwoValCompl` proving `Set.exists_isIPStar_forall_not_isIPrStar`.

## Main declarations

- `Hindman.FSFin`, `Hindman.not_fsFin_zero`, `Hindman.FSFin.singleton`, `Hindman.FSFin.castLE`,
  `Hindman.FSFin.toFS`, `Hindman.FS.map`, `Hindman.FSFin.map`,
  `Hindman.fs_iff_exists_finsetSum`, `Hindman.fsFin_iff_exists_finsetSum`,
  `Hindman.fs_pnat_iff_exists_finsetSum`, `Hindman.fsFin_pnat_iff_exists_finsetSum`.
- `Set.IsIPSet`, `Set.IsIPrSet`, `Set.IsIPStar`, `Set.IsIPrStar`, `Set.IsIPSet.isIPrSet`,
  `Set.IsIPrStar.isIPStar`, `Set.hasRamseyProperty_setOf_isIPSet`, `Set.IsIPStar.inter`,
  `Set.IsIPStar.biInter_finset`, `Set.ipStarFilter`, `Set.ipStarFilter_neBot`.
- `Set.IsIPStar.smul_pnat`, `Set.zero_mem_of_isIPStar_int`,
  `Set.isIPStar_pnat_preimage_of_isIPStar_int`, `Set.IsIPStar.smul_int`.
- `Set.isIPrStar_pnat_smul_univ`, `Set.not_isIPrStar_pnat_smul_univ_pred`,
  `Set.twoPowTwoValCompl`, `Set.not_isIPrStar_twoPowTwoValCompl`,
  `Set.isIPStar_twoPowTwoValCompl`, `Set.exists_isIPStar_forall_not_isIPrStar`.

## References

* Sayan Goswami, *Product of difference sets of set of primes*, arXiv:2211.08994 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Bounded ordered finite sums and `Finset`-sum characterizations -/

namespace Hindman

section AddSemigroup

variable {S T : Type*} [AddSemigroup S] [AddSemigroup T]

/-- `FSFin x s` means that `s` is a nonempty ordered finite sum of elements of the finite tuple
`x : Fin r → S` in an additive semigroup `S` (without requiring `0`). -/
inductive FSFin : {r : ℕ} → (Fin r → S) → S → Prop
  | head {r : ℕ} (x : Fin (r + 1) → S) : FSFin x (x 0)
  | of_tail {r : ℕ} (x : Fin (r + 1) → S) {s : S} (h : FSFin (Fin.tail x) s) : FSFin x s
  | cons {r : ℕ} (x : Fin (r + 1) → S) {s : S} (h : FSFin (Fin.tail x) s) : FSFin x (x 0 + s)

/-- No element is a nonempty finite sum of the empty tuple `Fin 0 → S`. -/
@[simp] theorem not_fsFin_zero (x : Fin 0 → S) (s : S) : ¬ FSFin x s := by
  rintro ⟨⟩

/-- Every single entry `x i` belongs to `FSFin x`. -/
theorem FSFin.singleton {r : ℕ} (x : Fin r → S) (i : Fin r) : FSFin x (x i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact FSFin.head x
    · simpa only [Fin.tail] using FSFin.of_tail x (ih (Fin.tail x) j)

private lemma fsFin_castLE_aux {r₁ : ℕ} {y : Fin r₁ → S} {s : S} (h : FSFin y s) :
    ∀ {r₂ : ℕ} (hle : r₁ ≤ r₂) (x : Fin r₂ → S),
      y = (fun i : Fin r₁ ↦ x (Fin.castLE hle i)) → FSFin x s := by
  induction h with
  | @head r y =>
    intro r₂ hle x hy
    rcases r₂ with _ | r₂
    · omega
    · exact (show y 0 = x 0 by rw [hy]; rfl) ▸ FSFin.head x
  | @of_tail r y s h ih =>
    intro r₂ hle x hy
    rcases r₂ with _ | r₂
    · omega
    · refine FSFin.of_tail x (ih (Nat.le_of_succ_le_succ hle) (Fin.tail x) ?_)
      funext i; rw [Fin.tail, Fin.tail, hy]; rfl
  | @cons r y s h ih =>
    intro r₂ hle x hy
    rcases r₂ with _ | r₂
    · omega
    · have h0 : y 0 = x 0 := by rw [hy]; rfl
      rw [h0]
      refine FSFin.cons x (ih (Nat.le_of_succ_le_succ hle) (Fin.tail x) ?_)
      funext i; rw [Fin.tail, Fin.tail, hy]; rfl

/-- Monotonicity of `FSFin` under prefix restriction along `Fin.castLE`. -/
theorem FSFin.castLE {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {x : Fin r₂ → S} {s : S}
    (h : FSFin (fun i : Fin r₁ ↦ x (Fin.castLE hle i)) s) : FSFin x s :=
  fsFin_castLE_aux h hle x rfl

private lemma fsFin_toFS_aux {r : ℕ} {y : Fin r → S} {s : S} (h : FSFin y s) :
    ∀ (x : Stream' S), y = (fun i : Fin r ↦ x.get i) → FS x s := by
  induction h with
  | @head r y =>
    intro x hy
    exact (show y 0 = x.head by rw [hy]; rfl) ▸ FS.head x
  | @of_tail r y s h ih =>
    intro x hy
    exact FS.of_tail x s (ih x.tail (by funext i; rw [Fin.tail, hy]; rfl))
  | @cons r y s h ih =>
    intro x hy
    have h0 : y 0 = x.head := by rw [hy]; rfl
    rw [h0]
    exact FS.cons x s (ih x.tail (by funext i; rw [Fin.tail, hy]; rfl))

/-- Every finite sum of the initial `r`-prefix of a stream `x` belongs to `Hindman.FS x`. -/
theorem FSFin.toFS (x : Stream' S) {r : ℕ} {s : S}
    (h : FSFin (fun i : Fin r ↦ x.get i) s) : Hindman.FS x s :=
  fsFin_toFS_aux h x rfl

/-- Additive semigroup homomorphisms preserve infinite ordered finite sums `Hindman.FS`. -/
theorem FS.map (f : S →ₙ+ T) {x : Stream' S} {s : S} (h : FS x s) :
    FS (x.map f) (f s) := by
  induction h with
  | head a => exact FS.head (a.map f)
  | of_tail a m _ ih => exact FS.of_tail (a.map f) (f m) ih
  | cons a m _ ih => rw [map_add]; exact FS.cons (a.map f) (f m) ih

/-- Additive semigroup homomorphisms preserve bounded ordered finite sums `Hindman.FSFin`. -/
theorem FSFin.map (f : S →ₙ+ T) {r : ℕ} {x : Fin r → S} {s : S} (h : FSFin x s) :
    FSFin (f ∘ x) (f s) := by
  induction h with
  | head x => exact FSFin.head (f ∘ x)
  | of_tail x h ih => exact FSFin.of_tail (f ∘ x) ih
  | cons x h ih => rw [map_add]; exact FSFin.cons (f ∘ x) ih

private lemma fs_exists_of_map_aux (f : S →ₙ+ T) {y : Stream' T} {t : T} (h : FS y t) :
    ∀ (x : Stream' S), y = x.map f → ∃ s : S, FS x s ∧ f s = t := by
  induction h with
  | head b => exact fun x hy ↦ ⟨x.head, FS.head x, by rw [hy]; rfl⟩
  | of_tail b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨s, FS.of_tail x s hs, hfs⟩
  | cons b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨x.head + s, FS.cons x s hs, by rw [map_add, hfs, hy]; rfl⟩

private lemma fsFin_exists_of_map_aux (f : S →ₙ+ T) {r : ℕ} {y : Fin r → T} {t : T}
    (h : FSFin y t) : ∀ (x : Fin r → S), y = f ∘ x → ∃ s : S, FSFin x s ∧ f s = t := by
  induction h with
  | head y => exact fun x hy ↦ ⟨x 0, FSFin.head x, by rw [hy]; rfl⟩
  | of_tail y _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih (Fin.tail x) (by rw [hy]; rfl)
    exact ⟨s, FSFin.of_tail x hs, hfs⟩
  | cons y _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih (Fin.tail x) (by rw [hy]; rfl)
    exact ⟨x 0 + s, FSFin.cons x hs, by rw [map_add, hfs, hy]; rfl⟩

end AddSemigroup

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- In an additive commutative monoid, `Hindman.FS x m` holds if and only if `m` is the sum of
`x` over some nonempty `Finset ℕ`. -/
theorem fs_iff_exists_finsetSum {x : Stream' M} {m : M} :
    Hindman.FS x m ↔ ∃ H : Finset ℕ, H.Nonempty ∧ ∑ t ∈ H, x.get t = m := by
  constructor
  · intro h
    induction h with
    | head a =>
      exact ⟨{0}, Finset.singleton_nonempty 0, by simp [Stream'.head]⟩
    | of_tail a m _ ih =>
      obtain ⟨H, hH, hsum⟩ := ih
      let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
      refine ⟨H.map emb, hH.map, ?_⟩
      rw [Finset.sum_map]
      exact hsum
    | cons a m _ ih =>
      obtain ⟨H, hH, hsum⟩ := ih
      let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
      have h0 : 0 ∉ H.map emb := by
        simp [emb]
      refine ⟨insert 0 (H.map emb), Finset.insert_nonempty 0 _, ?_⟩
      rw [Finset.sum_insert h0, Finset.sum_map]
      exact congrArg (a.head + ·) hsum
  · rintro ⟨H, hH, rfl⟩
    exact Hindman.FS.finsetSum x H hH

/-- In an additive commutative monoid, `Hindman.FSFin x m` holds if and only if `m` is the sum of
`x` over some nonempty `Finset (Fin r)`. -/
theorem fsFin_iff_exists_finsetSum {r : ℕ} {x : Fin r → M} {m : M} :
    Hindman.FSFin x m ↔ ∃ H : Finset (Fin r), H.Nonempty ∧ ∑ t ∈ H, x t = m := by
  constructor
  · intro h
    induction h with
    | head x =>
      exact ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
    | @of_tail r x s _ ih =>
      obtain ⟨H, hH, hsum⟩ := ih
      refine ⟨H.map (Fin.succEmb r), hH.map, ?_⟩
      rw [Finset.sum_map]
      exact hsum
    | @cons r x s _ ih =>
      obtain ⟨H, hH, hsum⟩ := ih
      have h0 : (0 : Fin (r + 1)) ∉ H.map (Fin.succEmb r) := by
        simp
      refine ⟨insert 0 (H.map (Fin.succEmb r)), Finset.insert_nonempty 0 _, ?_⟩
      rw [Finset.sum_insert h0, Finset.sum_map]
      exact congrArg (x 0 + ·) hsum
  · induction r generalizing m with
    | zero =>
      rintro ⟨H, ⟨t, _⟩, _⟩
      exact Fin.elim0 t
    | succ r ih =>
      rintro ⟨H, hH, rfl⟩
      let H' : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ j.succ ∈ H
      by_cases h0 : (0 : Fin (r + 1)) ∈ H
      · rcases H'.eq_empty_or_nonempty with hH'0 | hH'ne
        · have hHeq : H = {0} := by
            ext i
            simp only [Finset.mem_singleton]
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simp [h0]
            · constructor
              · intro hj
                have : j ∈ H' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
                rw [hH'0] at this
                exact absurd this (Finset.notMem_empty j)
              · intro hj
                exact absurd hj (Fin.succ_ne_zero j)
          rw [hHeq, Finset.sum_singleton]
          exact FSFin.head x
        · have hHeq : H = insert 0 (H'.map (Fin.succEmb r)) := by
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, H',
              Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simp [h0]
            · simp [Fin.succ_ne_zero]
          have hnot0 : (0 : Fin (r + 1)) ∉ H'.map (Fin.succEmb r) := by simp
          rw [hHeq, Finset.sum_insert hnot0, Finset.sum_map]
          exact FSFin.cons x (ih ⟨H', hH'ne, rfl⟩)
      · have hH'ne : H'.Nonempty := by
          obtain ⟨i, hi⟩ := hH
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact absurd hi h0
          · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩
        have hHeq : H = H'.map (Fin.succEmb r) := by
          ext i
          simp only [Finset.mem_map, Fin.coe_succEmb, H', Finset.mem_filter,
            Finset.mem_univ, true_and]
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp [h0]
          · simp
        rw [hHeq, Finset.sum_map]
        exact FSFin.of_tail x (ih ⟨H', hH'ne, rfl⟩)

end AddCommMonoid

section PNat

/-- In `ℕ+`, `Hindman.FS x m` holds if and only if `(m : ℕ)` is the sum of `(x.get · : ℕ)` over
some nonempty `Finset ℕ`. -/
theorem fs_pnat_iff_exists_finsetSum {x : Stream' ℕ+} {m : ℕ+} :
    Hindman.FS x m ↔ ∃ H : Finset ℕ, H.Nonempty ∧ ∑ t ∈ H, (x.get t : ℕ) = (m : ℕ) := by
  have hmap : Hindman.FS x m ↔ Hindman.FS (x.map PNat.coeAddHom) (PNat.coeAddHom m) := by
    refine ⟨FS.map PNat.coeAddHom, fun h ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := fs_exists_of_map_aux PNat.coeAddHom h x rfl
    exact (PNat.coe_inj.mp hfs) ▸ hs
  rw [hmap, fs_iff_exists_finsetSum]
  rfl

/-- In `ℕ+`, `Hindman.FSFin x m` holds if and only if `(m : ℕ)` is the sum of `(x · : ℕ)` over
some nonempty `Finset (Fin r)`. -/
theorem fsFin_pnat_iff_exists_finsetSum {r : ℕ} {x : Fin r → ℕ+} {m : ℕ+} :
    Hindman.FSFin x m ↔ ∃ H : Finset (Fin r), H.Nonempty ∧ ∑ t ∈ H, (x t : ℕ) = (m : ℕ) := by
  have hmap : Hindman.FSFin x m ↔ Hindman.FSFin (PNat.coeAddHom ∘ x) (PNat.coeAddHom m) := by
    refine ⟨FSFin.map PNat.coeAddHom, fun h ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := fsFin_exists_of_map_aux PNat.coeAddHom h x rfl
    exact (PNat.coe_inj.mp hfs) ▸ hs
  rw [hmap, fsFin_iff_exists_finsetSum]
  rfl

end PNat

end Hindman

/-! ### 2. `IP`, `IP_r`, `IP*`, and `IP_r*` set families and the Hindman filter -/

namespace Set

section Semigroup

variable {S : Type*} [AddSemigroup S]

/-- A subset `A : Set S` of an additive semigroup is an *`IP`-set* if it contains all nonempty
ordered finite sums `Hindman.FS x` of some infinite sequence `x : Stream' S`. -/
def IsIPSet (A : Set S) : Prop :=
  ∃ x : Stream' S, ∀ s, Hindman.FS x s → s ∈ A

/-- Definitional equality for `Set.IsIPSet`. -/
theorem isIPSet_def (A : Set S) :
    A.IsIPSet = (∃ x : Stream' S, ∀ s, Hindman.FS x s → s ∈ A) := rfl

/-- Unfolding equivalence for `Set.IsIPSet`. -/
@[simp, grind =] theorem isIPSet_iff {A : Set S} :
    A.IsIPSet ↔ ∃ x : Stream' S, ∀ s, Hindman.FS x s → s ∈ A := Iff.rfl

/-- Supersets of `IP`-sets are `IP`-sets. -/
theorem IsIPSet.mono {A B : Set S} (hA : A.IsIPSet) (hAB : A ⊆ B) : B.IsIPSet := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, fun s hs ↦ hAB (hx s hs)⟩

/-- On a nonempty additive semigroup, `Set.univ` is an `IP`-set. -/
theorem isIPSet_univ [Nonempty S] : (Set.univ : Set S).IsIPSet := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact ⟨Stream'.const s₀, fun _ _ ↦ Set.mem_univ _⟩

/-- The empty set is never an `IP`-set. -/
theorem not_isIPSet_empty : ¬ (∅ : Set S).IsIPSet := by
  rintro ⟨x, hx⟩
  exact hx x.head (Hindman.FS.head x)

/-- The family of `IP`-sets in `S` is upward closed. -/
theorem isUpward_setOf_isIPSet : SetFamily.IsUpward {A : Set S | A.IsIPSet} :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- On a nonempty additive semigroup, the family of `IP`-sets is proper (`univ` belongs to it and
`∅` does not). -/
theorem isProper_setOf_isIPSet [Nonempty S] : SetFamily.IsProper {A : Set S | A.IsIPSet} :=
  ⟨isIPSet_univ, not_isIPSet_empty⟩

/-- A subset `A : Set S` of an additive semigroup is an *`IP_r`-set* if it contains all nonempty
ordered finite sums `Hindman.FSFin x` of some `r`-tuple `x : Fin r → S`. -/
def IsIPrSet (r : ℕ) (A : Set S) : Prop :=
  ∃ x : Fin r → S, ∀ s, Hindman.FSFin x s → s ∈ A

/-- Definitional equality for `Set.IsIPrSet`. -/
theorem isIPrSet_def (r : ℕ) (A : Set S) :
    A.IsIPrSet r = (∃ x : Fin r → S, ∀ s, Hindman.FSFin x s → s ∈ A) := rfl

/-- Unfolding equivalence for `Set.IsIPrSet`. -/
@[simp, grind =] theorem isIPrSet_iff {r : ℕ} {A : Set S} :
    A.IsIPrSet r ↔ ∃ x : Fin r → S, ∀ s, Hindman.FSFin x s → s ∈ A := Iff.rfl

/-- Supersets of `IP_r`-sets are `IP_r`-sets. -/
theorem IsIPrSet.mono {r : ℕ} {A B : Set S} (hA : A.IsIPrSet r) (hAB : A ⊆ B) :
    B.IsIPrSet r := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, fun s hs ↦ hAB (hx s hs)⟩

/-- Antitonicity in `r`: if `r₁ ≤ r₂`, every `IP_{r₂}`-set is an `IP_{r₁}`-set. -/
theorem IsIPrSet.anti_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set S} (hA : A.IsIPrSet r₂) :
    A.IsIPrSet r₁ := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨fun i ↦ x (Fin.castLE hle i), fun s hs ↦ hx s (Hindman.FSFin.castLE hle hs)⟩

/-- Every `IP`-set is an `IP_r`-set for every `r : ℕ`. -/
theorem IsIPSet.isIPrSet {A : Set S} (hA : A.IsIPSet) (r : ℕ) : A.IsIPrSet r := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨fun i ↦ x.get i, fun s hs ↦ hx s (hs.toFS x)⟩

/-- A subset `A : Set S` is an *`IP*`-set* if it intersects every `IP`-set in `S`. -/
def IsIPStar (A : Set S) : Prop :=
  ∀ ⦃B : Set S⦄, B.IsIPSet → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsIPStar`. -/
theorem isIPStar_def (A : Set S) :
    A.IsIPStar = (∀ ⦃B : Set S⦄, B.IsIPSet → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsIPStar`. -/
@[simp, grind =] theorem isIPStar_iff {A : Set S} :
    A.IsIPStar ↔ ∀ ⦃B : Set S⦄, B.IsIPSet → (A ∩ B).Nonempty := Iff.rfl

/-- `A.IsIPStar` coincides with membership in `SetFamily.dual {B : Set S | B.IsIPSet}`. -/
theorem isIPStar_eq_mem_dual {A : Set S} :
    A.IsIPStar ↔ A ∈ SetFamily.dual {B : Set S | B.IsIPSet} := Iff.rfl

/-- Supersets of `IP*`-sets are `IP*`-sets. -/
theorem IsIPStar.mono {A B : Set S} (hA : A.IsIPStar) (hAB : A ⊆ B) : B.IsIPStar :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- `Set.univ` is an `IP*`-set in every additive semigroup. -/
theorem isIPStar_univ : (Set.univ : Set S).IsIPStar := by
  rintro B ⟨x, hx⟩
  exact ⟨x.head, Set.mem_univ _, hx x.head (Hindman.FS.head x)⟩

/-- On a nonempty additive semigroup, the empty set is not an `IP*`-set. -/
theorem not_isIPStar_empty [Nonempty S] : ¬ (∅ : Set S).IsIPStar := by
  intro h
  obtain ⟨x, hx, _⟩ := h isIPSet_univ
  exact Set.notMem_empty x hx

/-- On a nonempty additive semigroup, every `IP*`-set is nonempty. -/
theorem IsIPStar.nonempty [Nonempty S] {A : Set S} (hA : A.IsIPStar) : A.Nonempty := by
  obtain ⟨x, hx, _⟩ := hA isIPSet_univ
  exact ⟨x, hx⟩

/-- A subset `A : Set S` is an *`IP_r*`-set* if it intersects every `IP_r`-set in `S`. -/
def IsIPrStar (r : ℕ) (A : Set S) : Prop :=
  ∀ ⦃B : Set S⦄, B.IsIPrSet r → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsIPrStar`. -/
theorem isIPrStar_def (r : ℕ) (A : Set S) :
    A.IsIPrStar r = (∀ ⦃B : Set S⦄, B.IsIPrSet r → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsIPrStar`. -/
@[simp, grind =] theorem isIPrStar_iff {r : ℕ} {A : Set S} :
    A.IsIPrStar r ↔ ∀ ⦃B : Set S⦄, B.IsIPrSet r → (A ∩ B).Nonempty := Iff.rfl

/-- Supersets of `IP_r*`-sets are `IP_r*`-sets. -/
theorem IsIPrStar.mono {r : ℕ} {A B : Set S} (hA : A.IsIPrStar r) (hAB : A ⊆ B) :
    B.IsIPrStar r :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- Monotonicity in `r`: if `r₁ ≤ r₂`, every `IP_{r₁}*`-set is an `IP_{r₂}*`-set. -/
theorem IsIPrStar.mono_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set S} (hA : A.IsIPrStar r₁) :
    A.IsIPrStar r₂ :=
  fun _ hB ↦ hA (hB.anti_r hle)

/-- Every `IP_r*`-set is an `IP*`-set. -/
theorem IsIPrStar.isIPStar {r : ℕ} {A : Set S} (h : A.IsIPrStar r) : A.IsIPStar :=
  fun _ hB ↦ h (hB.isIPrSet r)

/-- No subset is an `IP_0*`-set since `∅` is vacuously an `IP_0`-set. -/
theorem not_isIPrStar_zero (A : Set S) : ¬ A.IsIPrStar 0 := by
  intro h
  have hempty : (∅ : Set S).IsIPrSet 0 :=
    ⟨Fin.elim0, fun s hs ↦ False.elim (Hindman.not_fsFin_zero Fin.elim0 s hs)⟩
  obtain ⟨x, _, hx⟩ := h hempty
  exact Set.notMem_empty x hx

/-- **Hindman partition regularity**: the family `{A : Set S | A.IsIPSet}` has the Ramsey
property (whenever `A ∪ B` is an `IP`-set, at least one of `A` or `B` is an `IP`-set). -/
theorem hasRamseyProperty_setOf_isIPSet : SetFamily.HasRamseyProperty {A : Set S | A.IsIPSet} := by
  rintro A B ⟨x, hx⟩
  have hfin : ({A, B} : Set (Set S)).Finite := (Set.finite_singleton B).insert A
  have hcov : ∀ s, Hindman.FS x s → s ∈ ⋃₀ ({A, B} : Set (Set S)) := by
    intro s hs
    simpa only [Set.sUnion_insert, Set.sUnion_singleton] using hx s hs
  obtain ⟨c, hc, b, hb⟩ := Hindman.FS_partition_regular x {A, B} hfin hcov
  rcases Set.mem_insert_iff.mp hc with rfl | hcB
  · exact Or.inl ⟨b, hb⟩
  · rw [Set.mem_singleton_iff] at hcB
    subst hcB
    exact Or.inr ⟨b, hb⟩

/-- Binary intersection closure of `IP*`-sets. -/
theorem IsIPStar.inter {A B : Set S} (hA : A.IsIPStar) (hB : B.IsIPStar) : (A ∩ B).IsIPStar :=
  (SetFamily.isFilter_dual_iff_hasRamseyProperty isUpward_setOf_isIPSet).mpr
    hasRamseyProperty_setOf_isIPSet hA hB

/-- Finite indexed intersection closure of `IP*`-sets anchored at `A₀`. -/
theorem IsIPStar.biInter_finset {ι : Type*} {I : Finset ι} {F : ι → Set S} {A₀ : Set S}
    (hA₀ : A₀.IsIPStar) (hF : ∀ i ∈ I, (F i).IsIPStar) :
    (A₀ ∩ ⋂ i ∈ I, F i).IsIPStar := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using hA₀
  | @insert a s ha ih =>
    have hrec : (A₀ ∩ ⋂ i ∈ s, F i).IsIPStar :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa : (F a).IsIPStar := hF a (Finset.mem_insert_self a s)
    have heq : A₀ ∩ ⋂ i ∈ insert a s, F i = F a ∩ (A₀ ∩ ⋂ i ∈ s, F i) := by
      rw [Finset.set_biInter_insert]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [heq]
    exact hfa.inter hrec

end Semigroup

/-- The canonical proper filter on a nonempty additive semigroup `S` whose members are the
`IP*`-sets. -/
def ipStarFilter (S : Type*) [AddSemigroup S] [Nonempty S] : Filter S :=
  SetFamily.dualFilter {B : Set S | B.IsIPSet} isUpward_setOf_isIPSet isProper_setOf_isIPSet
    hasRamseyProperty_setOf_isIPSet

/-- Membership characterization for `Set.ipStarFilter`. -/
@[simp, grind =] theorem mem_ipStarFilter_iff {S : Type*} [AddSemigroup S] [Nonempty S]
    {A : Set S} : A ∈ ipStarFilter S ↔ A.IsIPStar := Iff.rfl

/-- `Set.ipStarFilter S` is a proper (`NeBot`) filter on every nonempty additive semigroup `S`. -/
theorem ipStarFilter_neBot (S : Type*) [AddSemigroup S] [Nonempty S] :
    (ipStarFilter S).NeBot :=
  SetFamily.neBot_dualFilter isUpward_setOf_isIPSet isProper_setOf_isIPSet
    hasRamseyProperty_setOf_isIPSet

/-! ### 3. Multiplicative dilation invariance on `ℕ+` and `ℤ` -/

section Dilation

private lemma exists_finsetSum_eq_mul_pnat (m : ℕ+) (w : Fin (m : ℕ) → ℕ+) :
    ∃ H : Finset (Fin (m : ℕ)), H.Nonempty ∧
      ∃ q : ℕ+, ∑ i ∈ H, (w i : ℕ) = (m : ℕ) * (q : ℕ) := by
  have hm_pos : 0 < (m : ℕ) := m.property
  let pref : Fin ((m : ℕ) + 1) → ℕ :=
    fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin (m : ℕ) ↦ i.val < j.val), (w i : ℕ)
  let res : Fin ((m : ℕ) + 1) → Fin (m : ℕ) :=
    fun j ↦ ⟨pref j % (m : ℕ), Nat.mod_lt _ hm_pos⟩
  have hcard : Fintype.card (Fin (m : ℕ)) < Fintype.card (Fin ((m : ℕ) + 1)) := by
    simp
  obtain ⟨j₁, j₂, hne, hres⟩ := Fintype.exists_ne_map_eq_of_card_lt res hcard
  have hmod_eq : pref j₁ % (m : ℕ) = pref j₂ % (m : ℕ) := congrArg Fin.val hres
  wlog hj : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hres.symm hmod_eq.symm
      (lt_of_le_of_ne (le_of_not_gt hj) hne.symm)
  let H : Finset (Fin (m : ℕ)) :=
    Finset.univ.filter fun i : Fin (m : ℕ) ↦ j₁.val ≤ i.val ∧ i.val < j₂.val
  have hH_ne : H.Nonempty := by
    have hj₁_lt : j₁.val < (m : ℕ) := by omega
    exact ⟨⟨j₁.val, hj₁_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj⟩⟩
  have hsplit : pref j₁ + ∑ i ∈ H, (w i : ℕ) = pref j₂ := by
    let F₁ := Finset.univ.filter (fun i : Fin (m : ℕ) ↦ i.val < j₁.val)
    let F₂ := Finset.univ.filter (fun i : Fin (m : ℕ) ↦ i.val < j₂.val)
    have hdisj : Disjoint F₁ H := by
      rw [Finset.disjoint_left]
      intro i hi₁ hiH
      simp only [F₁, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiH
      omega
    have hunion : F₁ ∪ H = F₂ := by
      ext i
      simp only [F₁, F₂, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : j₁.val < j₂.val := hj
      omega
    dsimp only [pref]
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_pos : 0 < ∑ i ∈ H, (w i : ℕ) := by
    obtain ⟨i₀, hi₀⟩ := hH_ne
    exact lt_of_lt_of_le (w i₀).property
      (Finset.single_le_sum (f := fun i : Fin (m : ℕ) ↦ (w i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hi₀)
  have hdvd : (m : ℕ) ∣ ∑ i ∈ H, (w i : ℕ) := by
    refine ⟨pref j₂ / (m : ℕ) - pref j₁ / (m : ℕ), ?_⟩
    rw [Nat.mul_sub]
    have h1 := Nat.div_add_mod (pref j₁) (m : ℕ)
    have h2 := Nat.div_add_mod (pref j₂) (m : ℕ)
    have hdiv_le : pref j₁ / (m : ℕ) ≤ pref j₂ / (m : ℕ) :=
      Nat.div_le_div_right (by omega)
    have hmul_le : (m : ℕ) * (pref j₁ / (m : ℕ)) ≤ (m : ℕ) * (pref j₂ / (m : ℕ)) :=
      Nat.mul_le_mul_left _ hdiv_le
    omega
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
    · rw [mul_zero] at hq; omega
    · exact hpos
  exact ⟨H, hH_ne, ⟨q, hq_pos⟩, hq⟩

/-- Multiplicative dilation invariance of `IP*`-sets in `ℕ+`: if `A` is an `IP*`-set in `ℕ+`,
then `m • A` is an `IP*`-set for every `m : ℕ+`. -/
theorem IsIPStar.smul_pnat {A : Set ℕ+} (hA : A.IsIPStar) (m : ℕ+) : (m • A).IsIPStar := by
  rintro B ⟨x, hx⟩
  have hblock : ∀ k : ℕ, ∃ J : Finset (Fin (m : ℕ)), J.Nonempty ∧
      ∃ q : ℕ+, ∑ i ∈ J, (x.get (k * (m : ℕ) + i.val) : ℕ) = (m : ℕ) * (q : ℕ) :=
    fun k ↦ exists_finsetSum_eq_mul_pnat m (fun i ↦ x.get (k * (m : ℕ) + i.val))
  choose J hJ_ne y hy using hblock
  let yStream : Stream' ℕ+ := y
  obtain ⟨a, haA, haFS⟩ := hA (B := {s : ℕ+ | Hindman.FS yStream s}) ⟨yStream, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq, Hindman.fs_pnat_iff_exists_finsetSum] at haFS
  obtain ⟨K, hK_ne, hK_sum⟩ := haFS
  let blockSet : ℕ → Finset ℕ := fun k ↦
    (J k).map ⟨fun i : Fin (m : ℕ) ↦ k * (m : ℕ) + i.val,
      fun i₁ i₂ h ↦ Fin.ext (by dsimp at h; omega)⟩
  have hdisj : (K : Set ℕ).PairwiseDisjoint blockSet := by
    intro k₁ _ k₂ _ hne
    change Disjoint (blockSet k₁) (blockSet k₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [blockSet, Finset.mem_map] at ht₁ ht₂
    obtain ⟨i₁, _, rfl⟩ := ht₁
    obtain ⟨i₂, _, heq⟩ := ht₂
    change k₂ * (m : ℕ) + i₂.val = k₁ * (m : ℕ) + i₁.val at heq
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    rcases lt_or_gt_of_ne hne with hk | hk
    · have hle := Nat.mul_le_mul_right (m : ℕ) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hle
      omega
    · have hle := Nat.mul_le_mul_right (m : ℕ) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hle
      omega
  let H : Finset ℕ := K.biUnion blockSet
  have hH_ne : H.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hK_ne
    obtain ⟨i₀, hi₀⟩ := hJ_ne k₀
    exact ⟨k₀ * (m : ℕ) + i₀.val,
      Finset.mem_biUnion.mpr ⟨k₀, hk₀, Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩⟩⟩
  have hH_sum : ∑ t ∈ H, (x.get t : ℕ) = ((m • a : ℕ+) : ℕ) := by
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ k ∈ K, ∑ t ∈ blockSet k, (x.get t : ℕ) = (m : ℕ) * (yStream.get k : ℕ) := by
      intro k _; dsimp only [blockSet]; rw [Finset.sum_map]; exact hy k
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hK_sum]
    rfl
  have hFS : Hindman.FS x (m • a) :=
    Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hH_sum⟩
  exact ⟨m • a, Set.smul_mem_smul_set haA, hx (m • a) hFS⟩

/-- Every `IP*`-set in `(ℤ, +)` contains `0`. -/
theorem zero_mem_of_isIPStar_int {A : Set ℤ} (hA : A.IsIPStar) : (0 : ℤ) ∈ A := by
  have h0_ip : ({(0 : ℤ)} : Set ℤ).IsIPSet := by
    refine ⟨Stream'.const 0, fun s hs ↦ ?_⟩
    obtain ⟨H, _, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp hs
    simp [Stream'.const, Stream'.get]
  obtain ⟨z, hzA, hz0⟩ := hA h0_ip
  exact (Set.mem_singleton_iff.mp hz0) ▸ hzA

/-- If `A : Set ℤ` is an `IP*`-set in `(ℤ, +)`, then its positive restriction
`{n : ℕ+ | (n : ℤ) ∈ A}` is an `IP*`-set in `(ℕ+, +)`. -/
theorem isIPStar_pnat_preimage_of_isIPStar_int {A : Set ℤ} (hA : A.IsIPStar) :
    ({n : ℕ+ | (n : ℤ) ∈ A}).IsIPStar := by
  rintro B ⟨x, hx⟩
  let f : ℕ+ →ₙ+ ℤ := ⟨fun n ↦ (n : ℤ), fun a b ↦ by simp⟩
  have hB_int : ((fun n : ℕ+ ↦ (n : ℤ)) '' B).IsIPSet := by
    refine ⟨x.map f, fun z hz ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := Hindman.fs_exists_of_map_aux f hz x rfl
    exact ⟨s, hx s hs, hfs⟩
  obtain ⟨z, hzA, n, hnB, rfl⟩ := hA hB_int
  exact ⟨n, hzA, hnB⟩

private lemma isIPStar_preimage_neg_int {A : Set ℤ} (hA : A.IsIPStar) :
    ({z : ℤ | -z ∈ A}).IsIPStar := by
  rintro B ⟨x, hx⟩
  let negHom : ℤ →ₙ+ ℤ := ⟨Neg.neg, neg_add⟩
  have hnegB : ({z : ℤ | -z ∈ B}).IsIPSet := by
    refine ⟨x.map negHom, fun z hz ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := Hindman.fs_exists_of_map_aux negHom hz x rfl
    change -s = z at hfs
    rw [Set.mem_ofPred_eq, ← hfs, neg_neg]
    exact hx s hs
  obtain ⟨z, hzA, hzB⟩ := hA hnegB
  exact ⟨-z, by simpa using hzA, hzB⟩

private lemma exists_smul_mem_fs_of_infinite_pos {A : Set ℤ} (hA : A.IsIPStar) (m : ℕ+)
    {x : Stream' ℤ} (hinf : {n : ℕ | 0 < x.get n}.Infinite) :
    ∃ a ∈ A, Hindman.FS x ((m : ℤ) • a) := by
  let Spos : Set ℕ := {n : ℕ | 0 < x.get n}
  let e : ℕ ↪ Spos := Set.Infinite.natEmbedding Spos hinf
  let φ : ℕ ↪ ℕ := e.trans (Function.Embedding.subtype _)
  have hφ_pos : ∀ k : ℕ, 0 < x.get (φ k) := fun k ↦ (e k).property
  let y : Stream' ℕ+ := fun k ↦ ⟨(x.get (φ k)).toNat, by have := hφ_pos k; omega⟩
  have hy_coe : ∀ k : ℕ, ((y.get k : ℕ+) : ℤ) = x.get (φ k) := by
    intro k
    change (((x.get (φ k)).toNat : ℕ) : ℤ) = x.get (φ k)
    exact Int.toNat_of_nonneg (hφ_pos k).le
  have hsmul_pnat : (m • {n : ℕ+ | (n : ℤ) ∈ A}).IsIPStar :=
    (isIPStar_pnat_preimage_of_isIPStar_int hA).smul_pnat m
  obtain ⟨s, ⟨a, haA, rfl⟩, hsFS⟩ :=
    hsmul_pnat (B := {s : ℕ+ | Hindman.FS y s}) ⟨y, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq] at hsFS
  obtain ⟨K, hK_ne, hK_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hsFS
  refine ⟨(a : ℤ), haA, ?_⟩
  have hsum_eq : ∑ t ∈ K.map φ, x.get t = (m : ℤ) • (a : ℤ) := by
    rw [Finset.sum_map]
    have hsum_int : ∑ k ∈ K, x.get (φ k) = ∑ k ∈ K, ((y.get k : ℕ+) : ℤ) :=
      Finset.sum_congr rfl fun k _ ↦ (hy_coe k).symm
    rw [hsum_int]
    have hcast : ∑ k ∈ K, ((y.get k : ℕ+) : ℤ) = ((m • a : ℕ+) : ℤ) := by
      exact_mod_cast hK_sum
    rw [hcast]
    simp [PNat.mul_coe]
  exact Hindman.fs_iff_exists_finsetSum.mpr ⟨K.map φ, hK_ne.map, hsum_eq⟩

private lemma isIPStar_smul_int_pnat {A : Set ℤ} (hA : A.IsIPStar) (m : ℕ+) :
    ((m : ℤ) • A).IsIPStar := by
  rintro B ⟨x, hx⟩
  by_cases h0B : (0 : ℤ) ∈ B
  · exact ⟨0, ⟨0, zero_mem_of_isIPStar_int hA, smul_zero (m : ℤ)⟩, h0B⟩
  · have hnz : ∀ n : ℕ, x.get n ≠ 0 :=
      fun n hn ↦ h0B (hn ▸ hx (x.get n) (Hindman.FS.singleton x n))
    have hunion : {n : ℕ | 0 < x.get n} ∪ {n : ℕ | x.get n < 0} = Set.univ := by
      ext n; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_or_gt_of_ne (hnz n).symm
    have hinf_union : ({n : ℕ | 0 < x.get n} ∪ {n : ℕ | x.get n < 0}).Infinite :=
      hunion.symm ▸ Set.infinite_univ
    rcases Set.infinite_union.mp hinf_union with hpos_inf | hneg_inf
    · obtain ⟨a, haA, hFS⟩ := exists_smul_mem_fs_of_infinite_pos hA m hpos_inf
      exact ⟨(m : ℤ) • a, Set.smul_mem_smul_set haA, hx _ hFS⟩
    · let negHom : ℤ →ₙ+ ℤ := ⟨Neg.neg, neg_add⟩
      have hneg_pos : {n : ℕ | 0 < (x.map negHom).get n}.Infinite := by
        refine hneg_inf.mono fun n hn ↦ ?_
        change 0 < -(x.get n)
        exact neg_pos.mpr hn
      obtain ⟨a, haA, hFS⟩ :=
        exists_smul_mem_fs_of_infinite_pos (isIPStar_preimage_neg_int hA) m hneg_pos
      obtain ⟨s, hs, hfs⟩ := Hindman.fs_exists_of_map_aux negHom hFS x rfl
      change -s = (m : ℤ) • a at hfs
      have hs_eq : s = (m : ℤ) • (-a) := by
        have := congrArg Neg.neg hfs
        simpa [smul_neg] using this
      exact ⟨s, hs_eq ▸ Set.smul_mem_smul_set haA, hx s hs⟩

/-- Multiplicative dilation invariance of `IP*`-sets in `(ℤ, +)` for every nonzero integer
`m ≠ 0`. -/
theorem IsIPStar.smul_int {A : Set ℤ} (hA : A.IsIPStar) {m : ℤ} (hm : m ≠ 0) :
    (m • A).IsIPStar := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · let mp : ℕ+ := ⟨(-m).toNat, by omega⟩
    have hm_eq : ((mp : ℕ+) : ℤ) = -m := Int.toNat_of_nonneg (neg_pos.mpr hneg).le
    have h1 : (((mp : ℕ+) : ℤ) • {z : ℤ | -z ∈ A}).IsIPStar :=
      isIPStar_smul_int_pnat (isIPStar_preimage_neg_int hA) mp
    have hset : ((mp : ℕ+) : ℤ) • {z : ℤ | -z ∈ A} = m • A := by
      rw [hm_eq]
      ext z
      simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨-y, hy, by rw [mul_neg, ← neg_mul]; exact hzy⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨-y, by simpa using hy, by rw [neg_mul_neg]; exact hzy⟩⟩
    rwa [hset] at h1
  · let mp : ℕ+ := ⟨m.toNat, by omega⟩
    have hm_eq : ((mp : ℕ+) : ℤ) = m := Int.toNat_of_nonneg hpos.le
    simpa only [hm_eq] using isIPStar_smul_int_pnat hA mp

end Dilation

/-! ### 4. Sharp `IP_r*` benchmarks and Furstenberg's separation witness -/

section Separation

/-- For every `m : ℕ+`, the set of multiples `m • Set.univ` is an `IP_m*`-set in `ℕ+`. -/
theorem isIPrStar_pnat_smul_univ (m : ℕ+) : (m • (Set.univ : Set ℕ+)).IsIPrStar (m : ℕ) := by
  rintro B ⟨x, hx⟩
  obtain ⟨H, hH_ne, q, hsum⟩ := exists_finsetSum_eq_mul_pnat m x
  have hFS : Hindman.FSFin x (m • q) :=
    Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hsum⟩
  exact ⟨m • q, ⟨q, Set.mem_univ q, rfl⟩, hx (m • q) hFS⟩

/-- Sharpness of `isIPrStar_pnat_smul_univ`: for `m ≥ 2`, `m • Set.univ` is not an
`IP_{m - 1}*`-set in `ℕ+`. -/
theorem not_isIPrStar_pnat_smul_univ_pred {m : ℕ+} (hm : 2 ≤ (m : ℕ)) :
    ¬ (m • (Set.univ : Set ℕ+)).IsIPrStar ((m : ℕ) - 1) := by
  intro h
  let x : Fin ((m : ℕ) - 1) → ℕ+ := fun _ ↦ 1
  obtain ⟨s, ⟨q, _, rfl⟩, hsFS⟩ := h (B := {s : ℕ+ | Hindman.FSFin x s}) ⟨x, fun _ hs ↦ hs⟩
  rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hsFS
  obtain ⟨H, _, hsum⟩ := hsFS
  have hcard_le : H.card ≤ (m : ℕ) - 1 := by simpa using H.card_le_univ
  have hsum_eq : ∑ t ∈ H, (x t : ℕ) = H.card := by simp [x]
  rw [hsum_eq] at hsum
  have hm_le : (m : ℕ) ≤ (m : ℕ) * (q : ℕ) := Nat.le_mul_of_pos_right (m : ℕ) q.property
  change H.card = (m : ℕ) * (q : ℕ) at hsum
  omega

/-- Furstenberg's $2$-adic valuation separation set
`{n : ℕ+ | 2 ^ (2 * v_2(n)) ≤ n}` separating `IP*` from `⋃_{r ≥ 1} IP_r*` in `ℕ+`. -/
def twoPowTwoValCompl : Set ℕ+ :=
  {n : ℕ+ | 2 ^ (2 * (n : ℕ).factorization 2) ≤ (n : ℕ)}

/-- Definitional equality for `Set.twoPowTwoValCompl`. -/
theorem twoPowTwoValCompl_def :
    twoPowTwoValCompl = {n : ℕ+ | 2 ^ (2 * (n : ℕ).factorization 2) ≤ (n : ℕ)} := rfl

/-- Membership characterization for `Set.twoPowTwoValCompl`. -/
@[simp, grind =] theorem mem_twoPowTwoValCompl_iff {n : ℕ+} :
    n ∈ twoPowTwoValCompl ↔ 2 ^ (2 * (n : ℕ).factorization 2) ≤ (n : ℕ) := Iff.rfl

private lemma factorization_two_pow_mul_of_odd {k q : ℕ} (hq : q % 2 = 1) :
    (2 ^ k * q).factorization 2 = k := by
  have hq0 : q ≠ 0 := by omega
  have hndvd : ¬ (2 ∣ q) := by omega
  have hpow0 : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by omega)
  rw [Nat.factorization_mul hpow0 hq0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma sum_pow_two_range_lt (r : ℕ) :
    ∑ j ∈ Finset.range r, (2 : ℕ) ^ j < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- For every `r ≥ 1`, `Set.twoPowTwoValCompl` is not an `IP_r*`-set in `ℕ+`. -/
theorem not_isIPrStar_twoPowTwoValCompl {r : ℕ} (hr : 1 ≤ r) :
    ¬ Set.twoPowTwoValCompl.IsIPrStar r := by
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
  intro h
  let x : Fin (r' + 1) → ℕ+ :=
    fun i ↦ ⟨2 ^ ((r' + 1) + 1 + i.val), Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))⟩
  obtain ⟨s, hsW, hsFS⟩ := h (B := {s : ℕ+ | Hindman.FSFin x s}) ⟨x, fun _ hs ↦ hs⟩
  rw [mem_twoPowTwoValCompl_iff] at hsW
  rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hsFS
  obtain ⟨H, hH_ne, hsum⟩ := hsFS
  let i₀ : Fin (r' + 1) := H.min' hH_ne
  have hi₀_mem : i₀ ∈ H := H.min'_mem hH_ne
  have hfactor : (s : ℕ) =
      2 ^ ((r' + 1) + 1 + i₀.val) * (1 + ∑ i ∈ H.erase i₀, 2 ^ (i.val - i₀.val)) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ hi₀_mem, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i₀.val < i.val := Finset.min'_lt_of_mem_erase_min' H _ hi
    have hexp : (r' + 1) + 1 + i.val = ((r' + 1) + 1 + i₀.val) + (i.val - i₀.val) := by omega
    change 2 ^ ((r' + 1) + 1 + i.val) = 2 ^ ((r' + 1) + 1 + i₀.val) * 2 ^ (i.val - i₀.val)
    rw [← pow_add, hexp]
  have hodd : (1 + ∑ i ∈ H.erase i₀, 2 ^ (i.val - i₀.val)) % 2 = 1 := by
    have hdiv : ∀ i ∈ H.erase i₀, 2 ^ (i.val - i₀.val) % 2 = 0 := by
      intro i hi
      have hilt : i₀.val < i.val := Finset.min'_lt_of_mem_erase_min' H _ hi
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i.val - i₀.val by omega)
      rw [hc, pow_add, pow_one]; omega
    rw [Nat.add_mod, Finset.sum_nat_mod, Finset.sum_congr rfl hdiv, Finset.sum_const_zero]
    rfl
  have hval : (s : ℕ).factorization 2 = (r' + 1) + 1 + i₀.val := by
    rw [hfactor]; exact factorization_two_pow_mul_of_odd hodd
  have hs_lt : (s : ℕ) < 2 ^ (2 * (r' + 1) + 1) := by
    have hle_univ : (s : ℕ) ≤ ∑ i : Fin (r' + 1), 2 ^ ((r' + 1) + 1 + i.val) := by
      rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have huniv_eq : (∑ i : Fin (r' + 1), 2 ^ ((r' + 1) + 1 + i.val)) =
        2 ^ ((r' + 1) + 1) * ∑ j ∈ Finset.range (r' + 1), 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) ?_
      intro i _; rw [← pow_add]
    have hpos_pow : 0 < 2 ^ ((r' + 1) + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have hlt_mul :
        2 ^ ((r' + 1) + 1) * ∑ j ∈ Finset.range (r' + 1), 2 ^ j <
          2 ^ ((r' + 1) + 1) * 2 ^ (r' + 1) :=
      Nat.mul_lt_mul_of_pos_left (sum_pow_two_range_lt (r' + 1)) hpos_pow
    have hpow_eq : 2 ^ ((r' + 1) + 1) * 2 ^ (r' + 1) = 2 ^ (2 * (r' + 1) + 1) := by
      rw [← pow_add]; congr 1; omega
    omega
  have hexp_lt : 2 * (r' + 1) + 1 < 2 * (s : ℕ).factorization 2 := by rw [hval]; omega
  have hpow_lt : 2 ^ (2 * (r' + 1) + 1) < 2 ^ (2 * (s : ℕ).factorization 2) :=
    Nat.pow_lt_pow_right (by omega) hexp_lt
  omega

/-- `Set.twoPowTwoValCompl` is an `IP*`-set in `ℕ+`. -/
theorem isIPStar_twoPowTwoValCompl : Set.twoPowTwoValCompl.IsIPStar := by
  rintro B ⟨y, hy⟩
  let v : ℕ → ℕ := fun n ↦ (y.get n : ℕ).factorization 2
  let q : ℕ → ℕ := fun n ↦ (y.get n : ℕ) / 2 ^ (v n)
  have hy_eq : ∀ n : ℕ, (y.get n : ℕ) = 2 ^ (v n) * q n :=
    fun n ↦ (Nat.mul_div_cancel' (Nat.ordProj_dvd (y.get n : ℕ) 2)).symm
  have hq_odd : ∀ n : ℕ, q n % 2 = 1 := by
    intro n
    have hndvd : ¬ (2 ∣ q n) := Nat.not_dvd_ordCompl Nat.prime_two (y.get n).property.ne'
    omega
  let a : ℕ := v 0
  let Shi : Set ℕ := {n : ℕ | 1 ≤ n ∧ a < v n}
  by_cases hShi : Shi.Infinite
  · obtain ⟨K, hKsub, hKcard⟩ := hShi.exists_subset_card_eq (2 ^ (2 * a))
    have h0not : 0 ∉ K := fun h0 ↦ by have := (hKsub h0).1; omega
    let H : Finset ℕ := insert 0 K
    have hH_ne : H.Nonempty := Finset.insert_nonempty 0 K
    let N : ℕ := ∑ t ∈ H, (y.get t : ℕ)
    have hN_split : N = (y.get 0 : ℕ) + ∑ t ∈ K, (y.get t : ℕ) := Finset.sum_insert h0not
    have hK_ge : 2 ^ (2 * a) ≤ ∑ t ∈ K, (y.get t : ℕ) := by
      rw [← hKcard]
      calc K.card = ∑ _t ∈ K, 1 := by simp
        _ ≤ ∑ t ∈ K, (y.get t : ℕ) := Finset.sum_le_sum fun t _ ↦ (y.get t).property
    have hN_gt : 2 ^ (2 * a) < N :=
      lt_of_le_of_lt hK_ge (by rw [hN_split]; exact Nat.lt_add_of_pos_left (y.get 0).property)
    have hN_pos : 0 < N := Nat.zero_lt_of_lt hN_gt
    have hdvd_K : 2 ^ (a + 1) ∣ ∑ t ∈ K, (y.get t : ℕ) := by
      refine Finset.dvd_sum fun t ht ↦ ?_
      exact dvd_trans (Nat.pow_dvd_pow 2 (hKsub ht).2) (Nat.ordProj_dvd (y.get t : ℕ) 2)
    obtain ⟨C, hC⟩ := hdvd_K
    have hN_fac : N = 2 ^ a * (q 0 + 2 * C) := by
      rw [hN_split, hy_eq 0, hC, pow_succ, mul_assoc, ← mul_add]
    have hodd : (q 0 + 2 * C) % 2 = 1 := by have := hq_odd 0; omega
    have hN_val : N.factorization 2 = a := by
      rw [hN_fac]; exact factorization_two_pow_mul_of_odd hodd
    let s : ℕ+ := ⟨N, hN_pos⟩
    have hsW : s ∈ twoPowTwoValCompl := by
      rw [mem_twoPowTwoValCompl_iff]; change 2 ^ (2 * N.factorization 2) ≤ N
      rw [hN_val]; exact hN_gt.le
    exact ⟨s, hsW, hy s (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩)⟩
  · have hShi_fin : Shi.Finite := Set.not_infinite.mp hShi
    let M : ℕ := hShi_fin.toFinset.sup id + 1
    have hle_a : ∀ n : ℕ, M ≤ n → v n ≤ a := by
      intro n hn; by_contra! hgt
      have hmem : n ∈ hShi_fin.toFinset := hShi_fin.mem_toFinset.mpr ⟨by omega, hgt⟩
      have hsup : n ≤ hShi_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    let dom : Type := {n : ℕ // M ≤ n}
    have hdom_inf : Infinite dom :=
      Infinite.of_injective (fun k : ℕ ↦ (⟨M + k, Nat.le_add_right M k⟩ : dom))
        (fun k₁ k₂ h ↦ by have h' : M + k₁ = M + k₂ := congrArg Subtype.val h; omega)
    let cod : Type := {b : ℕ // b ≤ a}
    have hcod_fin : Finite cod := (Set.finite_Iic a).to_subtype
    let f : dom → cod := fun n ↦ ⟨v n.val, hle_a n.val n.property⟩
    obtain ⟨⟨b, hb⟩, hfib⟩ := Finite.exists_infinite_fiber f
    let Fb : Set ℕ := {n : ℕ | M ≤ n ∧ v n = b}
    have hFb_inf : Fb.Infinite := by
      have hfib_set : (f ⁻¹' {⟨b, hb⟩}).Infinite := Set.infinite_coe_iff.mp hfib
      refine (Set.Infinite.image (fun _ _ _ _ h ↦ Subtype.ext h) hfib_set).mono ?_
      rintro _ ⟨⟨n, hnM⟩, hfn, rfl⟩
      exact ⟨hnM, congrArg Subtype.val hfn⟩
    obtain ⟨H, hHsub, hHcard⟩ := hFb_inf.exists_subset_card_eq (2 * 2 ^ (2 * b) + 1)
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
    let N : ℕ := ∑ t ∈ H, (y.get t : ℕ)
    have hN_ge : H.card ≤ N := by
      calc H.card = ∑ _t ∈ H, 1 := by simp
        _ ≤ ∑ t ∈ H, (y.get t : ℕ) := Finset.sum_le_sum fun t _ ↦ (y.get t).property
    have hN_gt : 2 ^ (2 * b) < N := by omega
    have hN_pos : 0 < N := Nat.zero_lt_of_lt hN_gt
    have hN_fac : N = 2 ^ b * ∑ t ∈ H, q t := by
      dsimp only [N]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hy_eq t, (hHsub ht).2]
    have hodd : (∑ t ∈ H, q t) % 2 = 1 := by
      rw [Finset.sum_nat_mod]
      have hmod1 : ∑ t ∈ H, (q t % 2) = H.card := by
        calc ∑ t ∈ H, (q t % 2) = ∑ _t ∈ H, 1 := Finset.sum_congr rfl fun t _ ↦ hq_odd t
          _ = H.card := by simp
      rw [hmod1, hHcard]; omega
    have hN_val : N.factorization 2 = b := by
      rw [hN_fac]; exact factorization_two_pow_mul_of_odd hodd
    let s : ℕ+ := ⟨N, hN_pos⟩
    have hsW : s ∈ twoPowTwoValCompl := by
      rw [mem_twoPowTwoValCompl_iff]; change 2 ^ (2 * N.factorization 2) ≤ N
      rw [hN_val]; exact hN_gt.le
    exact ⟨s, hsW, hy s (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩)⟩

/-- Strict separation of `IP*` from `⋃_{r : ℕ} IP_r*` in `ℕ+`: there exists an `IP*`-set in `ℕ+`
that is not an `IP_r*`-set for any `r : ℕ`. -/
theorem exists_isIPStar_forall_not_isIPrStar :
    ∃ A : Set ℕ+, A.IsIPStar ∧ ∀ r : ℕ, ¬ A.IsIPrStar r := by
  refine ⟨twoPowTwoValCompl, isIPStar_twoPowTwoValCompl, fun r ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · exact not_isIPrStar_zero twoPowTwoValCompl
  · exact not_isIPrStar_twoPowTwoValCompl (Nat.one_le_iff_ne_zero.mpr hr0)

end Separation

end Set

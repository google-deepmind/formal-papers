module

public import PaperLib.GroupTheory.Braid.HurwitzAction.Orbit
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Reflection Length, Absolute Order, Hurwitz Action, and Coxeter Elements

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B` and reflection set `T = {w * cs.simple i * w⁻¹ | w : W, i : B}`. This module develops the
absolute-order and reflection-factorization theory of `cs`:

1. **Reflection tuples and reflection length**: `cs.IsReflectionTuple n t` records that every entry
   of `t : Fin n → W` is a reflection of `cs`; `cs.reflectionLength w` (`\ell_T(w)`) is the least
   length of a reflection tuple whose ordered monodromy product
   `PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd t` equals `w`; and
   `cs.IsReducedReflectionTuple w t` records that `t` is a reflection tuple of minimal length
   `cs.reflectionLength w` with product `w`.
2. **Absolute order**: `cs.AbsoluteLE u w` (`u \le_T w`) is defined by
   `cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w`, forming a
   partial order on `W` with bottom element `1`, compatible with group inversion and conjugation.
3. **Hurwitz action, prefixes, extensions, and distinctness**: the Hurwitz braid action
   `PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom` preserves `cs.IsReflectionTuple` and
   `cs.IsReducedReflectionTuple`; prefixes of reduced reflection tuples are reduced and yield
   elements below `w` in absolute order; any reduced reflection tuple for `u ≤_T w` extends to one
   for `w`; a reflection `t` satisfies `t ≤_T w` if and only if `t` is the first entry of some
   reduced reflection tuple for `w`; and every reduced reflection tuple has pairwise distinct
   entries.
4. **Coxeter elements and their reflection length**: for `[Fintype B]`, `cs.IsCoxeterElement c`
   asserts that `c` is the product of all simple reflections each taken once in some order. Using an
   extended `2|B|`-dimensional representation on `(B → ℝ) × (B → ℝ)` whose reflection move-spaces
   have dimension at most `1` (requiring no nondegeneracy of `M.geometricForm`), we prove that every
   Coxeter element `c` satisfies `cs.reflectionLength c = Fintype.card B`.
5. **Non-vacuity witnesses**: concrete `[Nontrivial]` positive and negative witnesses on
   `TauCeti.permCoxeterSystem 3`.

## Main declarations

* `CoxeterSystem.IsReflectionTuple`, `CoxeterSystem.isReflectionTuple_def`,
  `CoxeterSystem.isReflectionTuple_iff`, `CoxeterSystem.IsReflectionTuple.hurwitzHom`:
  reflection tuples and invariance under the Hurwitz braid action.
* `CoxeterSystem.reflectionLength`, `CoxeterSystem.reflectionLength_one`,
  `CoxeterSystem.reflectionLength_eq_zero_iff`, `CoxeterSystem.reflectionLength_of_isReflection`,
  `CoxeterSystem.reflectionLength_eq_one_iff`, `CoxeterSystem.reflectionLength_le_length`,
  `CoxeterSystem.reflectionLength_mul_le`, `CoxeterSystem.reflectionLength_inv`,
  `CoxeterSystem.reflectionLength_conj`, `CoxeterSystem.reflectionLength_le_of_monodromyProd_eq`,
  `CoxeterSystem.lengthParity_eq_ofAdd_reflectionLength`,
  `CoxeterSystem.reflectionLength_mul_isReflection_ne`: reflection length and its fundamental
  metric, parity, and invariance laws.
* `CoxeterSystem.IsReducedReflectionTuple`, `CoxeterSystem.isReducedReflectionTuple_def`,
  `CoxeterSystem.isReducedReflectionTuple_iff`, `CoxeterSystem.IsReducedReflectionTuple.hurwitzHom`,
  `CoxeterSystem.IsReducedReflectionTuple.of_hurwitzEquiv`,
  `CoxeterSystem.IsReducedReflectionTuple.prefix`,
  `CoxeterSystem.IsReducedReflectionTuple.absoluteLE_of_mem`,
  `CoxeterSystem.IsReducedReflectionTuple.injective`: reduced reflection tuples, Hurwitz stability,
  prefix reducedness, membership in `[1, w]_T`, and pairwise distinctness of entries.
* `CoxeterSystem.AbsoluteLE`, `CoxeterSystem.absoluteLE_def`, `CoxeterSystem.absoluteLE_iff`,
  `CoxeterSystem.absoluteLE_refl`, `CoxeterSystem.absoluteLE_trans`,
  `CoxeterSystem.absoluteLE_antisymm`, `CoxeterSystem.absoluteLE_one_left`,
  `CoxeterSystem.absoluteLE_self`, `CoxeterSystem.isReflection_absoluteLE_iff`,
  `CoxeterSystem.AbsoluteLE.exists_isReducedReflectionTuple_extend`,
  `CoxeterSystem.AbsoluteLE.exists_isReducedReflectionTuple_head`: the absolute partial order and
  reduced-tuple extension/head characterizations.
* `CoxeterSystem.IsCoxeterElement`, `CoxeterSystem.isCoxeterElement_def`,
  `CoxeterSystem.isCoxeterElement_iff`, `CoxeterSystem.length_le_card_of_isCoxeterElement`,
  `CoxeterSystem.reflectionLength_le_card_of_isCoxeterElement`,
  `CoxeterSystem.reflectionLength_eq_card_of_isCoxeterElement`: Coxeter elements and exact
  reflection length `Fintype.card B`.
* `CoxeterSystem.exists_absoluteOrder_witness_permThree`: concrete `[Nontrivial]` witnesses on
  `TauCeti.permCoxeterSystem 3`.
-/

public section

namespace CoxeterSystem

open TauCeti (BraidGroup)
open TauCeti.BraidGroup
open PaperLib.GroupTheory.Braid
open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. Tuple Monodromy and Hurwitz Movement Helpers -/

section MonodromyHelpers

variable {G : Type*} [Group G]

private lemma monodromyProd_cast {m n : ℕ} (h : m = n) (t : Fin m → G) :
    monodromyProd (t ∘ Fin.cast h.symm) = monodromyProd t := by
  subst h; rfl

private lemma monodromyProd_append {m n : ℕ} (t₁ : Fin m → G) (t₂ : Fin n → G) :
    monodromyProd (Fin.append t₁ t₂) = monodromyProd t₁ * monodromyProd t₂ := by
  induction m with
  | zero =>
    rw [monodromyProd_zero, one_mul, Fin.append_left_nil t₁ t₂ rfl]
    exact monodromyProd_cast (Nat.zero_add n).symm t₂
  | succ m ih =>
    have h0 : (Fin.append t₁ t₂ ∘ Fin.cast (Nat.succ_add m n).symm) 0 = t₁ 0 := by
      change Fin.append t₁ t₂ (Fin.cast (Nat.succ_add m n).symm 0) = t₁ 0
      rw [show Fin.cast (Nat.succ_add m n).symm (0 : Fin (m + n + 1)) =
        Fin.castAdd n (0 : Fin (m + 1)) from Fin.ext rfl, Fin.append_left]
    have htail : (fun k : Fin (m + n) ↦
        (Fin.append t₁ t₂ ∘ Fin.cast (Nat.succ_add m n).symm) k.succ) =
        Fin.append (fun k : Fin m ↦ t₁ k.succ) t₂ := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Function.comp_apply, Fin.append_left]
        rw [show (Fin.castAdd n i).succ.cast (Nat.succ_add m n).symm =
          Fin.castAdd n i.succ from Fin.ext (by simp), Fin.append_left]
      · simp only [Function.comp_apply, Fin.append_right]
        rw [show (Fin.natAdd m j).succ.cast (Nat.succ_add m n).symm =
          Fin.natAdd (m + 1) j from Fin.ext (by simp; omega), Fin.append_right]
    rw [← monodromyProd_cast (Nat.succ_add m n) (Fin.append t₁ t₂), monodromyProd_succ,
      monodromyProd_succ t₁, mul_assoc, h0, htail, ih]

private lemma monodromyProd_rev_inv {n : ℕ} (t : Fin n → G) :
    monodromyProd (fun i : Fin n ↦ (t i.rev)⁻¹) = (monodromyProd t)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnoc : (fun i : Fin (n + 1) ↦ (t i.rev)⁻¹) =
        Fin.snoc (fun i : Fin n ↦ (t i.rev.succ)⁻¹) (t 0)⁻¹ := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, Fin.rev_last]
      · rw [Fin.snoc_castSucc, Fin.rev_castSucc]
    rw [hsnoc, monodromyProd_snoc, monodromyProd_succ, mul_inv_rev, ih (fun j : Fin n ↦ t j.succ)]

private lemma monodromyProd_split_castLE {m n : ℕ} (h : m ≤ n) (t : Fin n → G) :
    monodromyProd t =
      monodromyProd (t ∘ Fin.castLE h) *
        monodromyProd (fun j : Fin (n - m) ↦ t ⟨m + j.val, by omega⟩) := by
  have heq : m + (n - m) = n := Nat.add_sub_of_le h
  have happ : Fin.append (t ∘ Fin.castLE h) (fun j : Fin (n - m) ↦ t ⟨m + j.val, by omega⟩) =
      t ∘ Fin.cast heq := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.append_left, Function.comp_apply]; congr 1
    · simp only [Fin.append_right, Function.comp_apply]; congr 1
  rw [← monodromyProd_append, happ]
  exact (monodromyProd_cast heq.symm t).symm

private lemma monodromyProd_remove_pair {n : ℕ} (t : Fin (n + 2) → G) (h : t 0 * t 1 = 1) :
    monodromyProd (fun k : Fin n ↦ t k.succ.succ) = monodromyProd t := by
  rw [monodromyProd_succ, monodromyProd_succ, ← mul_assoc]
  rw [show t (Fin.succ (0 : Fin (n + 1))) = t 1 from rfl, h, one_mul]

/-- Bubble entry `i` leftward to position `0`, leaving every index strictly greater than `i`
untouched. -/
private lemma exists_hurwitzHom_move_to_zero {n : ℕ} (t : Fin n → G) (i : Fin n) :
    ∃ b : BraidGroup n,
      HurwitzAction.hurwitzHom n G b t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ = t i ∧
        ∀ j : Fin n, i < j → HurwitzAction.hurwitzHom n G b t j = t j := by
  rcases i with ⟨k, hk⟩
  induction k generalizing t with
  | zero => exact ⟨1, by simp, fun _ _ ↦ by simp⟩
  | succ k ih =>
    let idx : Fin (n - 1) := ⟨k, by omega⟩
    have h_s : strand idx = ⟨k, by omega⟩ := Fin.ext (by simp [idx])
    have h_ss : strandSucc idx = ⟨k + 1, hk⟩ := Fin.ext (by simp [idx])
    let t' := HurwitzAction.hurwitzHom n G (sigma idx)⁻¹ t
    have ht'_k : t' ⟨k, by omega⟩ = t ⟨k + 1, hk⟩ := by
      dsimp only [t']
      rw [hurwitzHom_inv_sigma_apply, ← h_s, hurwitzGenInvFun_strand, h_ss]
    have ht'_gt : ∀ j : Fin n, (⟨k + 1, hk⟩ : Fin n) < j → t' j = t j := fun j hj ↦ by
      have hj' : k + 1 < j.val := hj
      dsimp only [t']
      rw [hurwitzHom_inv_sigma_apply]
      refine hurwitzGenInvFun_of_ne idx t ?_ ?_ <;>
        simp [Fin.ext_iff, idx] <;> omega
    obtain ⟨b, hb0, hbgt⟩ := ih t' (by omega)
    refine ⟨b * (sigma idx)⁻¹, ?_, fun j hj ↦ ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]; exact hb0.trans ht'_k
    · have hj' : (⟨k, by omega⟩ : Fin n) < j := lt_trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)) hj
      rw [map_mul, Equiv.Perm.mul_apply, hbgt j hj', ht'_gt j hj]

/-- Bubble entry `j` (`0 < j`) leftward to position `1` while keeping coordinate `0` fixed. -/
private lemma exists_hurwitzHom_move_to_one_fix_zero {n : ℕ} (t : Fin n → G)
    (j : Fin n) (hj : 0 < j.val) :
    ∃ b : BraidGroup n,
      HurwitzAction.hurwitzHom n G b t ⟨0, lt_trans hj j.isLt⟩ = t ⟨0, lt_trans hj j.isLt⟩ ∧
        HurwitzAction.hurwitzHom n G b t ⟨1, lt_of_le_of_lt hj j.isLt⟩ = t j := by
  rcases j with ⟨k, hk⟩
  dsimp only at hj
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m generalizing t with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    let idx : Fin (n - 1) := ⟨m + 1, by omega⟩
    have h_s : strand idx = ⟨m + 1, by omega⟩ := Fin.ext (by simp [idx])
    have h_ss : strandSucc idx = ⟨m + 2, hk⟩ := Fin.ext (by simp [idx])
    let t' := HurwitzAction.hurwitzHom n G (sigma idx)⁻¹ t
    have ht'_0 : t' ⟨0, by omega⟩ = t ⟨0, by omega⟩ := by
      dsimp only [t']
      rw [hurwitzHom_inv_sigma_apply]
      refine hurwitzGenInvFun_of_ne idx t ?_ ?_ <;> simp [Fin.ext_iff, idx]
    have ht'_m : t' ⟨m + 1, by omega⟩ = t ⟨m + 2, hk⟩ := by
      dsimp only [t']
      rw [hurwitzHom_inv_sigma_apply, ← h_s, hurwitzGenInvFun_strand, h_ss]
    obtain ⟨b, hb0, hb1⟩ := ih t' (by omega) (Nat.succ_pos m)
    refine ⟨b * (sigma idx)⁻¹, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]; exact hb0.trans ht'_0
    · rw [map_mul, Equiv.Perm.mul_apply]; exact hb1.trans ht'_m

end MonodromyHelpers

/-! ### 2. Reflection Tuples and Reflection Length -/

section ReflectionLength

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An $n$-tuple `t : Fin n → W` is a **reflection tuple** of `cs` if every entry `t i` is a
reflection of `cs`. -/
def IsReflectionTuple (n : ℕ) (t : Fin n → W) : Prop :=
  ∀ i : Fin n, cs.IsReflection (t i)

theorem isReflectionTuple_def (n : ℕ) (t : Fin n → W) :
    cs.IsReflectionTuple n t = ∀ i : Fin n, cs.IsReflection (t i) := (rfl)

@[simp, grind =]
theorem isReflectionTuple_iff {n : ℕ} {t : Fin n → W} :
    cs.IsReflectionTuple n t ↔ ∀ i : Fin n, cs.IsReflection (t i) := Iff.rfl

/-- The Hurwitz action of `BraidGroup n` preserves reflection tuples. -/
theorem IsReflectionTuple.hurwitzHom {cs : CoxeterSystem M W} {n : ℕ} {t : Fin n → W}
    (ht : cs.IsReflectionTuple n t) (b : BraidGroup n) :
    cs.IsReflectionTuple n (HurwitzAction.hurwitzHom n W b t) := by
  intro k
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_hurwitzHom_apply b t k)
  rw [← isReflection_conj_iff cs c, hc]
  exact ht ((permHom n b)⁻¹ k)

/-- Hurwitz equivalence preserves reflection tuples. -/
theorem IsReflectionTuple.of_hurwitzEquiv {cs : CoxeterSystem M W} {n : ℕ} {t₁ t₂ : Fin n → W}
    (ht : cs.IsReflectionTuple n t₁) (h : HurwitzEquiv t₁ t₂) :
    cs.IsReflectionTuple n t₂ := by
  rcases hurwitzEquiv_iff.mp h with ⟨b, rfl⟩
  exact ht.hurwitzHom b

private lemma monodromyProd_simple_word (ω : List B) :
    monodromyProd (fun i : Fin ω.length ↦ cs.simple ω[i]) = cs.wordProd ω := by
  rw [monodromyProd_def, CoxeterSystem.wordProd]
  congr 1
  exact List.ext_getElem (by simp) fun i h₁ _ ↦ by simp

/-- Every element `w : W` is the monodromy product of some reflection tuple. -/
private lemma exists_isReflectionTuple_monodromyProd_eq (w : W) :
    ∃ (n : ℕ), ∃ t : Fin n → W, cs.IsReflectionTuple n t ∧ monodromyProd t = w := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact ⟨ω.length, fun i ↦ cs.simple ω[i], fun i ↦ cs.isReflection_simple ω[i],
    cs.monodromyProd_simple_word ω⟩

/-- The **reflection length** $\ell_T(w)$ of `w : W`: the least length `n` of a reflection tuple
`t : Fin n → W` whose ordered monodromy product equals `w`. -/
noncomputable def reflectionLength (w : W) : ℕ := by
  classical
  exact Nat.find (cs.exists_isReflectionTuple_monodromyProd_eq w)

/-- An $n$-tuple `t : Fin n → W` is a **reduced reflection tuple** for `w : W` if every entry is a
reflection of `cs`, its monodromy product equals `w`, and `n = cs.reflectionLength w`. -/
def IsReducedReflectionTuple (w : W) {n : ℕ} (t : Fin n → W) : Prop :=
  cs.IsReflectionTuple n t ∧ monodromyProd t = w ∧ n = cs.reflectionLength w

theorem isReducedReflectionTuple_def (w : W) {n : ℕ} (t : Fin n → W) :
    cs.IsReducedReflectionTuple w t =
      (cs.IsReflectionTuple n t ∧ monodromyProd t = w ∧ n = cs.reflectionLength w) := (rfl)

@[simp, grind =]
theorem isReducedReflectionTuple_iff {w : W} {n : ℕ} {t : Fin n → W} :
    cs.IsReducedReflectionTuple w t ↔
      cs.IsReflectionTuple n t ∧ monodromyProd t = w ∧ n = cs.reflectionLength w := Iff.rfl

/-- Every element `w : W` admits a reduced reflection tuple of length `cs.reflectionLength w`. -/
theorem exists_isReducedReflectionTuple (w : W) :
    ∃ t : Fin (cs.reflectionLength w) → W, cs.IsReducedReflectionTuple w t := by
  classical
  obtain ⟨t, ht, hprod⟩ := Nat.find_spec (cs.exists_isReflectionTuple_monodromyProd_eq w)
  exact ⟨t, ht, hprod, rfl⟩

/-- Any reflection tuple with monodromy product `w` has length at least `cs.reflectionLength w`. -/
theorem reflectionLength_le_of_monodromyProd_eq {n : ℕ} {t : Fin n → W}
    (ht : cs.IsReflectionTuple n t) {w : W} (hw : monodromyProd t = w) :
    cs.reflectionLength w ≤ n := by
  classical
  exact Nat.find_min' (cs.exists_isReflectionTuple_monodromyProd_eq w) ⟨t, ht, hw⟩

/-- The reflection length of the identity element is `0`. -/
@[simp, grind =]
theorem reflectionLength_one : cs.reflectionLength 1 = 0 :=
  Nat.eq_zero_of_le_zero <|
    cs.reflectionLength_le_of_monodromyProd_eq (t := Fin.elim0) (fun i ↦ i.elim0)
      (monodromyProd_zero _)

/-- An element has reflection length `0` if and only if it is the identity `1`. -/
@[simp, grind =]
theorem reflectionLength_eq_zero_iff {w : W} : cs.reflectionLength w = 0 ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cs.reflectionLength_one⟩
  obtain ⟨t, -, hprod, -⟩ := cs.exists_isReducedReflectionTuple w
  rw [← hprod, ← monodromyProd_cast h t, monodromyProd_zero]

/-- Every reflection has reflection length `1`. -/
theorem reflectionLength_of_isReflection {t : W} (ht : cs.IsReflection t) :
    cs.reflectionLength t = 1 := by
  have hle : cs.reflectionLength t ≤ 1 :=
    cs.reflectionLength_le_of_monodromyProd_eq (t := fun _ : Fin 1 ↦ t) (fun _ ↦ ht)
      (monodromyProd_one _)
  have hne : cs.reflectionLength t ≠ 0 := fun h0 ↦
    Nat.not_odd_zero (cs.length_one ▸ cs.reflectionLength_eq_zero_iff.mp h0 ▸ ht.odd_length)
  omega

/-- An element has reflection length `1` if and only if it is a reflection of `cs`. -/
theorem reflectionLength_eq_one_iff {w : W} : cs.reflectionLength w = 1 ↔ cs.IsReflection w := by
  refine ⟨fun h ↦ ?_, cs.reflectionLength_of_isReflection⟩
  obtain ⟨t, ht, hprod, -⟩ := cs.exists_isReducedReflectionTuple w
  have ht1 : monodromyProd (t ∘ Fin.cast h.symm) = w := (monodromyProd_cast h t).trans hprod
  rw [monodromyProd_one] at ht1
  exact ht1 ▸ ht _

/-- Reflection length is bounded above by Coxeter word length: `\ell_T(w) \le \ell(w)`. -/
theorem reflectionLength_le_length (w : W) : cs.reflectionLength w ≤ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [hω.eq]
  exact cs.reflectionLength_le_of_monodromyProd_eq (fun i ↦ cs.isReflection_simple ω[i])
    (cs.monodromyProd_simple_word ω)

/-- Subadditivity of reflection length under group multiplication. -/
theorem reflectionLength_mul_le (u v : W) :
    cs.reflectionLength (u * v) ≤ cs.reflectionLength u + cs.reflectionLength v := by
  obtain ⟨t₁, ht₁, hprod₁, -⟩ := cs.exists_isReducedReflectionTuple u
  obtain ⟨t₂, ht₂, hprod₂, -⟩ := cs.exists_isReducedReflectionTuple v
  refine cs.reflectionLength_le_of_monodromyProd_eq (t := Fin.append t₁ t₂) (fun k ↦ ?_) ?_
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]; exact ht₁ i
    · rw [Fin.append_right]; exact ht₂ j
  · rw [monodromyProd_append, hprod₁, hprod₂]

/-- Reflection length is invariant under group inversion. -/
@[simp, grind =]
theorem reflectionLength_inv (w : W) : cs.reflectionLength w⁻¹ = cs.reflectionLength w := by
  have hle : ∀ x : W, cs.reflectionLength x⁻¹ ≤ cs.reflectionLength x := fun x ↦ by
    obtain ⟨t, ht, hprod, -⟩ := cs.exists_isReducedReflectionTuple x
    refine cs.reflectionLength_le_of_monodromyProd_eq
      (t := fun i : Fin (cs.reflectionLength x) ↦ (t i.rev)⁻¹)
      (fun i ↦ (ht i.rev).isReflection_inv) ?_
    rw [monodromyProd_rev_inv, hprod]
  exact le_antisymm (hle w) (by simpa using hle w⁻¹)

/-- Reflection length is invariant under conjugation in `W`. -/
@[simp, grind =]
theorem reflectionLength_conj (g w : W) :
    cs.reflectionLength (g * w * g⁻¹) = cs.reflectionLength w := by
  have hle : ∀ x y : W, cs.reflectionLength (x * y * x⁻¹) ≤ cs.reflectionLength y := fun x y ↦ by
    obtain ⟨t, ht, hprod, -⟩ := cs.exists_isReducedReflectionTuple y
    refine cs.reflectionLength_le_of_monodromyProd_eq (t := conjTuple x t)
      (fun i ↦ by rw [conjTuple_apply]; exact (ht i).conj x) ?_
    rw [monodromyProd_conjTuple, hprod]
  exact le_antisymm (hle g w) (by simpa [mul_assoc] using hle g⁻¹ (g * w * g⁻¹))

/-- The Coxeter length parity homomorphism agrees with the parity of `cs.reflectionLength`. -/
theorem lengthParity_eq_ofAdd_reflectionLength (w : W) :
    cs.lengthParity w = Multiplicative.ofAdd (cs.reflectionLength w : ZMod 2) := by
  obtain ⟨t, ht, hprod, -⟩ := cs.exists_isReducedReflectionTuple w
  conv_lhs => rw [← hprod]
  rw [monodromyProd_def, map_list_prod]
  have hmap : List.map cs.lengthParity (List.ofFn t) =
      List.replicate (cs.reflectionLength w) (Multiplicative.ofAdd (1 : ZMod 2)) := by
    refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
    obtain ⟨u, j, huj⟩ := ht ⟨i, by simpa using h₁⟩
    rw [huj, map_mul, map_mul, map_inv, cs.lengthParity_simple, mul_right_comm, mul_inv_cancel,
      one_mul]
  rw [hmap, List.prod_replicate, ← ofAdd_nsmul, nsmul_one]

/-- Multiplying any element `w` by a reflection `t` changes its reflection length. -/
theorem reflectionLength_mul_isReflection_ne (w : W) {t : W} (ht : cs.IsReflection t) :
    cs.reflectionLength (w * t) ≠ cs.reflectionLength w := by
  intro heq
  have hpar := map_mul cs.lengthParity w t
  rw [cs.lengthParity_eq_ofAdd_reflectionLength, cs.lengthParity_eq_ofAdd_reflectionLength,
    cs.lengthParity_eq_ofAdd_reflectionLength, cs.reflectionLength_of_isReflection ht, heq,
    ← ofAdd_add] at hpar
  have hz : (cs.reflectionLength w : ZMod 2) = (cs.reflectionLength w : ZMod 2) + 1 := by
    simpa using Multiplicative.ofAdd.injective hpar
  have h01 : (0 : ZMod 2) = 1 := by
    have := congrArg (fun x : ZMod 2 ↦ x - (cs.reflectionLength w : ZMod 2)) hz
    simp only [sub_self, add_sub_cancel_left] at this
    exact this
  exact zero_ne_one h01

end ReflectionLength

/-! ### 3. Absolute Order, Hurwitz Action, Prefixes, and Distinctness -/

section AbsoluteOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **absolute order** $u \le_T w$ on a Coxeter group:
`cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w`. -/
def AbsoluteLE (u w : W) : Prop :=
  cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w

theorem absoluteLE_def (u w : W) :
    cs.AbsoluteLE u w =
      (cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w) := (rfl)

@[grind =]
theorem absoluteLE_iff {u w : W} :
    cs.AbsoluteLE u w ↔
      cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w := Iff.rfl

/-- `AbsoluteLE` is reflexive. -/
@[refl]
theorem absoluteLE_refl (w : W) : cs.AbsoluteLE w w := by simp [absoluteLE_iff]

/-- Synonym of `absoluteLE_refl`. -/
theorem absoluteLE_self (w : W) : cs.AbsoluteLE w w := cs.absoluteLE_refl w

/-- The identity `1` is the least element for the absolute order. -/
theorem absoluteLE_one_left (w : W) : cs.AbsoluteLE 1 w := by simp [absoluteLE_iff]

/-- `AbsoluteLE` is transitive. -/
@[trans]
theorem absoluteLE_trans {u v w : W} (huv : cs.AbsoluteLE u v) (hvw : cs.AbsoluteLE v w) :
    cs.AbsoluteLE u w := by
  rw [absoluteLE_iff] at huv hvw ⊢
  have h1 : cs.reflectionLength w ≤ cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) := by
    simpa [mul_inv_cancel_left] using cs.reflectionLength_mul_le u (u⁻¹ * w)
  have h2 : cs.reflectionLength (u⁻¹ * w) ≤
      cs.reflectionLength (u⁻¹ * v) + cs.reflectionLength (v⁻¹ * w) := by
    have hmul : (u⁻¹ * v) * (v⁻¹ * w) = u⁻¹ * w := by group
    simpa [hmul] using cs.reflectionLength_mul_le (u⁻¹ * v) (v⁻¹ * w)
  omega

/-- `AbsoluteLE` is antisymmetric. -/
theorem absoluteLE_antisymm {u w : W} (huw : cs.AbsoluteLE u w) (hwu : cs.AbsoluteLE w u) :
    u = w := by
  rw [absoluteLE_iff] at huw hwu
  exact eq_of_inv_mul_eq_one (cs.reflectionLength_eq_zero_iff.mp (by omega))

/-- Equivalent right-multiplication characterization of `cs.AbsoluteLE u w`. -/
theorem absoluteLE_iff_mul_inv {u w : W} :
    cs.AbsoluteLE u w ↔
      cs.reflectionLength u + cs.reflectionLength (w * u⁻¹) = cs.reflectionLength w := by
  rw [absoluteLE_iff]
  have hconj : cs.reflectionLength (w * u⁻¹) = cs.reflectionLength (u⁻¹ * w) := by
    have heq : u⁻¹ * (w * u⁻¹) * u⁻¹⁻¹ = u⁻¹ * w := by group
    rw [← heq, cs.reflectionLength_conj]
  rw [hconj]

/-- For a reflection `t`, `t ≤_T w` holds if and only if
`cs.reflectionLength (t * w) < cs.reflectionLength w`. -/
theorem isReflection_absoluteLE_iff {t w : W} (ht : cs.IsReflection t) :
    cs.AbsoluteLE t w ↔ cs.reflectionLength (t * w) < cs.reflectionLength w := by
  rw [absoluteLE_iff, cs.reflectionLength_of_isReflection ht, ht.inv]
  refine ⟨fun h ↦ by omega, fun hlt ↦ ?_⟩
  have hle : cs.reflectionLength w ≤ cs.reflectionLength t + cs.reflectionLength (t * w) := by
    have hmul : t * (t * w) = w := by rw [← mul_assoc, ht.mul_self, one_mul]
    simpa [hmul] using cs.reflectionLength_mul_le t (t * w)
  rw [cs.reflectionLength_of_isReflection ht] at hle
  omega

/-- The Hurwitz action preserves reduced reflection tuples for `w`. -/
theorem IsReducedReflectionTuple.hurwitzHom {cs : CoxeterSystem M W} {w : W} {n : ℕ}
    {t : Fin n → W} (ht : cs.IsReducedReflectionTuple w t) (b : BraidGroup n) :
    cs.IsReducedReflectionTuple w (HurwitzAction.hurwitzHom n W b t) :=
  ⟨ht.1.hurwitzHom b, (monodromyProd_hurwitzHom b t).trans ht.2.1, ht.2.2⟩

/-- Hurwitz equivalence preserves reduced reflection tuples for `w`. -/
theorem IsReducedReflectionTuple.of_hurwitzEquiv {cs : CoxeterSystem M W} {w : W} {n : ℕ}
    {t₁ t₂ : Fin n → W} (ht : cs.IsReducedReflectionTuple w t₁) (h : HurwitzEquiv t₁ t₂) :
    cs.IsReducedReflectionTuple w t₂ := by
  rcases hurwitzEquiv_iff.mp h with ⟨b, rfl⟩
  exact ht.hurwitzHom b

/-- Every prefix of a reduced reflection tuple for `w` is a reduced reflection tuple for its
product `u`, and satisfies `cs.AbsoluteLE u w`. -/
theorem IsReducedReflectionTuple.prefix {cs : CoxeterSystem M W} {w : W} {n : ℕ}
    {t : Fin n → W} (ht : cs.IsReducedReflectionTuple w t) {m : ℕ} (hm : m ≤ n) :
    cs.IsReducedReflectionTuple (monodromyProd (t ∘ Fin.castLE hm)) (t ∘ Fin.castLE hm) ∧
      cs.AbsoluteLE (monodromyProd (t ∘ Fin.castLE hm)) w := by
  set u := monodromyProd (t ∘ Fin.castLE hm)
  set t₂ : Fin (n - m) → W := fun j ↦ t ⟨m + j.val, by omega⟩
  have hinv : u⁻¹ * w = monodromyProd t₂ := by
    rw [← ht.2.1, monodromyProd_split_castLE hm t, inv_mul_cancel_left]
  have htu : cs.IsReflectionTuple m (t ∘ Fin.castLE hm) := fun i ↦ ht.1 (Fin.castLE hm i)
  have hlu : cs.reflectionLength u ≤ m := cs.reflectionLength_le_of_monodromyProd_eq htu rfl
  have hlv : cs.reflectionLength (u⁻¹ * w) ≤ n - m :=
    cs.reflectionLength_le_of_monodromyProd_eq (fun j ↦ ht.1 ⟨m + j.val, by omega⟩) hinv.symm
  have hsum : cs.reflectionLength w ≤ cs.reflectionLength u + cs.reflectionLength (u⁻¹ * w) := by
    simpa [mul_inv_cancel_left] using cs.reflectionLength_mul_le u (u⁻¹ * w)
  have hlen : n = cs.reflectionLength w := ht.2.2
  exact ⟨⟨htu, rfl, by omega⟩, by rw [absoluteLE_iff]; omega⟩

/-- If `u ≤_T w`, every reduced reflection tuple for `u` extends to a reduced reflection tuple for
`w`. -/
theorem AbsoluteLE.exists_isReducedReflectionTuple_extend {cs : CoxeterSystem M W} {u w : W}
    (huw : cs.AbsoluteLE u w) {k : ℕ} {t : Fin k → W} (ht : cs.IsReducedReflectionTuple u t) :
    ∃ t' : Fin (cs.reflectionLength w) → W,
      cs.IsReducedReflectionTuple w t' ∧
        ∀ i : Fin k, t' (Fin.castLE (by rw [ht.2.2, ← huw]; omega) i) = t i := by
  obtain ⟨r, hr, hprod_r, -⟩ := cs.exists_isReducedReflectionTuple (u⁻¹ * w)
  have hsum : k + cs.reflectionLength (u⁻¹ * w) = cs.reflectionLength w := by rw [ht.2.2, huw]
  let t' : Fin (cs.reflectionLength w) → W := Fin.append t r ∘ Fin.cast hsum.symm
  refine ⟨t', ⟨fun i ↦ ?_, ?_, rfl⟩, fun i ↦ ?_⟩
  · dsimp only [t', Function.comp_apply]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (Fin.cast hsum.symm i)
    · rw [Fin.append_left]; exact ht.1 a
    · rw [Fin.append_right]; exact hr b
  · rw [monodromyProd_cast hsum, monodromyProd_append, ht.2.1, hprod_r, mul_inv_cancel_left]
  · dsimp only [t', Function.comp_apply]
    rw [show Fin.cast hsum.symm (Fin.castLE (by rw [ht.2.2, ← huw]; omega) i) =
      Fin.castAdd (cs.reflectionLength (u⁻¹ * w)) i from Fin.ext rfl, Fin.append_left]

/-- Every entry of a reduced reflection tuple for `w` lies below `w` in the absolute order. -/
theorem IsReducedReflectionTuple.absoluteLE_of_mem {cs : CoxeterSystem M W} {w : W} {n : ℕ}
    {t : Fin n → W} (ht : cs.IsReducedReflectionTuple w t) (i : Fin n) :
    cs.AbsoluteLE (t i) w := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨b, hb, -⟩ := exists_hurwitzHom_move_to_zero t i
  have hpref := ((ht.hurwitzHom b).prefix hn).2
  have hprod1 : monodromyProd (HurwitzAction.hurwitzHom n W b t ∘ Fin.castLE hn) = t i := by
    rw [monodromyProd_one, Function.comp_apply]
    exact hb
  rwa [hprod1] at hpref

/-- If a reflection `t` satisfies `t ≤_T w`, then `t` is the first entry of some reduced reflection
tuple for `w`. -/
theorem AbsoluteLE.exists_isReducedReflectionTuple_head {cs : CoxeterSystem M W} {t w : W}
    (ht : cs.IsReflection t) (htw : cs.AbsoluteLE t w) :
    ∃ (hpos : 0 < cs.reflectionLength w) (r : Fin (cs.reflectionLength w) → W),
      cs.IsReducedReflectionTuple w r ∧ r ⟨0, hpos⟩ = t := by
  have h1 : cs.reflectionLength t = 1 := cs.reflectionLength_of_isReflection ht
  have hpos : 0 < cs.reflectionLength w := by
    have := htw
    rw [absoluteLE_iff, h1] at this
    omega
  have hred_t : cs.IsReducedReflectionTuple t (fun _ : Fin 1 ↦ t) :=
    ⟨fun _ ↦ ht, monodromyProd_one _, h1.symm⟩
  obtain ⟨r, hr, hext⟩ := htw.exists_isReducedReflectionTuple_extend hred_t
  refine ⟨hpos, r, hr, ?_⟩
  simpa [show Fin.castLE (by rw [hred_t.2.2, ← htw]; omega) (0 : Fin 1) = ⟨0, hpos⟩ from
    Fin.ext rfl] using hext 0

/-- **Pairwise distinctness of entries**: the entries of any reduced reflection tuple are pairwise
distinct. -/
theorem IsReducedReflectionTuple.injective {cs : CoxeterSystem M W} {w : W} {n : ℕ}
    {t : Fin n → W} (ht : cs.IsReducedReflectionTuple w t) : Function.Injective t := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hi_lt : i.val < j.val := hlt
  have hj_lt : j.val < n := j.isLt
  obtain ⟨b, hb0, hbgt⟩ := exists_hurwitzHom_move_to_zero t i
  set t₁ := HurwitzAction.hurwitzHom n W b t
  obtain ⟨b', hb'0, hb'1⟩ := exists_hurwitzHom_move_to_one_fix_zero t₁ j (by omega)
  set t₂ := HurwitzAction.hurwitzHom n W b' t₁
  have ht₂ : cs.IsReducedReflectionTuple w t₂ := (ht.hurwitzHom b).hurwitzHom b'
  have h01 : t₂ ⟨0, by omega⟩ = t₂ ⟨1, by omega⟩ := by
    rw [hb'0, hb0, hb'1, hbgt j hlt, hij]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmul1 : t₂ 0 * t₂ 1 = 1 := by
    rw [show t₂ 0 = t₂ 1 from h01, (ht₂.1 1).mul_self]
  have hshort : monodromyProd (fun k : Fin m ↦ t₂ k.succ.succ) = w :=
    (monodromyProd_remove_pair t₂ hmul1).trans ht₂.2.1
  have hle := cs.reflectionLength_le_of_monodromyProd_eq
    (t := fun k : Fin m ↦ t₂ k.succ.succ) (fun k ↦ ht₂.1 k.succ.succ) hshort
  have hlen : m + 2 = cs.reflectionLength w := ht₂.2.2
  omega

end AbsoluteOrder

/-! ### 4. Coxeter Elements and Their Reflection Length -/

section CoxeterElement

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element `c : W` is a **(standard) Coxeter element** of `cs` if it is the product of all
simple reflections of `cs`, each appearing exactly once in some finite list `l : List B`. -/
def IsCoxeterElement (c : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ i : B, i ∈ l) ∧ cs.wordProd l = c

theorem isCoxeterElement_def (c : W) :
    cs.IsCoxeterElement c = (∃ l : List B, l.Nodup ∧ (∀ i : B, i ∈ l) ∧ cs.wordProd l = c) :=
  (rfl)

@[simp, grind =]
theorem isCoxeterElement_iff {c : W} :
    cs.IsCoxeterElement c ↔ ∃ l : List B, l.Nodup ∧ (∀ i : B, i ∈ l) ∧ cs.wordProd l = c :=
  Iff.rfl

/-- Every Coxeter element has Coxeter word length at most `Fintype.card B`. -/
theorem length_le_card_of_isCoxeterElement [Fintype B] {c : W} (hc : cs.IsCoxeterElement c) :
    cs.length c ≤ Fintype.card B := by
  classical
  obtain ⟨l, hnd, hmem, rfl⟩ := hc
  have hlen : l.length = Fintype.card B := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_of_forall (fun i ↦ List.mem_toFinset.mpr (hmem i)), Finset.card_univ]
  rw [← hlen]
  exact cs.length_wordProd_le l

/-- Every Coxeter element has reflection length at most `Fintype.card B`. -/
theorem reflectionLength_le_card_of_isCoxeterElement [Fintype B] {c : W}
    (hc : cs.IsCoxeterElement c) : cs.reflectionLength c ≤ Fintype.card B :=
  (cs.reflectionLength_le_length c).trans (cs.length_le_card_of_isCoxeterElement hc)

end CoxeterElement

/-! ### 5. Extended Representation and Exact Reflection Length of Coxeter Elements -/

section ExtendedRepresentation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The bilinear form pairing of the `i`-th simple root with `x : B → ℝ` on a finite index type. -/
private noncomputable def finGeomForm [Fintype B] (M : CoxeterMatrix B) (i : B) :
    (B → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j : B, (-Real.cos (Real.pi / M i j)) * x j
  map_add' x₁ x₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finGeomForm_single [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i j : B) :
    finGeomForm M i (Pi.single j (1 : ℝ)) = -Real.cos (Real.pi / M i j) := by
  simp only [finGeomForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma finGeomForm_single_self [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    finGeomForm M i (Pi.single i (1 : ℝ)) = 1 := by
  rw [finGeomForm_single, M.diagonal i, Nat.cast_one, div_one, Real.cos_pi, neg_neg]

private lemma finGeomForm_eq_geometricForm [Fintype B] (M : CoxeterMatrix B) (i : B) (x : B → ℝ) :
    finGeomForm M i x =
      M.geometricForm (Finsupp.single i 1) (Finsupp.equivFunOnFinite.symm x) := by
  classical
  have hx : Finsupp.equivFunOnFinite.symm x = ∑ j : B, x j • Finsupp.single j (1 : ℝ) := by
    ext k; simp [Finsupp.single_apply]
  rw [hx, map_sum]
  simp only [finGeomForm, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    CoxeterMatrix.geometricForm_single_single, one_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The extended simple reflection on `(B → ℝ) × (B → ℝ)` sending
`(x, y) ↦ (x - (2 * B(α_i, x) + y i) • α_i, y)`. -/
private noncomputable def extRefl [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    Module.End ℝ ((B → ℝ) × (B → ℝ)) where
  toFun p := (p.1 - (2 * finGeomForm M i p.1 + p.2 i) • Pi.single i (1 : ℝ), p.2)
  map_add' p q := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    module
  map_smul' a p := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

private lemma extRefl_apply [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (x y : B → ℝ) :
    extRefl M i (x, y) = (x - (2 * finGeomForm M i x + y i) • Pi.single i (1 : ℝ), y) := rfl

private lemma extRefl_snd [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (p : (B → ℝ) × (B → ℝ)) : (extRefl M i p).2 = p.2 := rfl

private lemma extRefl_mul_self [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    extRefl M i * extRefl M i = 1 := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  rw [mul_apply_eq_comp, one_apply_eq_self, extRefl_apply, extRefl_apply]
  refine Prod.ext ?_ rfl
  simp only [map_sub, map_smul, smul_eq_mul, finGeomForm_single_self]
  module

private lemma extRefl_apply_zero_snd [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (x : B → ℝ) :
    extRefl M i (x, 0) =
      (Finsupp.equivFunOnFinite
        (M.geometricReflection i (Finsupp.equivFunOnFinite.symm x)), 0) := by
  rw [extRefl_apply]
  refine Prod.ext ?_ rfl
  ext k
  simp [CoxeterMatrix.geometricReflection_apply, Pi.single_apply, Finsupp.single_apply,
    finGeomForm_eq_geometricForm, eq_comm]

private lemma extRefl_mul_pow_apply_zero_snd [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    (i j : B) (k : ℕ) (x : B → ℝ) :
    ((extRefl M i * extRefl M j) ^ k) (x, 0) =
      (Finsupp.equivFunOnFinite
        (((M.geometricReflection i * M.geometricReflection j) ^ k)
          (Finsupp.equivFunOnFinite.symm x)), 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      mul_apply_eq_comp, mul_apply_eq_comp, extRefl_apply_zero_snd, extRefl_apply_zero_snd]
    simp

private lemma isLiftable_extRefl [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) :
    M.IsLiftable (extRefl M) := by
  intro i j
  rcases eq_or_ne i j with rfl | hne
  · rw [M.diagonal i, pow_one, extRefl_mul_self]
  rcases Nat.lt_or_ge (M i j) 2 with hlt | hge
  · have hzero : M i j = 0 := by have := M.off_diagonal i j hne; omega
    rw [hzero, pow_zero]
  set c : ℝ := Real.cos (Real.pi / M i j)
  have hs : Real.sin (Real.pi / M i j) ≠ 0 :=
    (TauCeti.sin_pi_div_pos (by exact_mod_cast hge : (1 : ℝ) < M i j)).ne'
  have hden : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = Real.sin (Real.pi / M i j) ^ 2 := by
      dsimp only [c]; rw [Real.sin_sq]
    rw [this]; exact pow_ne_zero 2 hs
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  rw [one_apply_eq_self]
  set a : ℝ := -(y i + c * y j) / (2 * (1 - c ^ 2))
  set b : ℝ := -(y j + c * y i) / (2 * (1 - c ^ 2))
  set v : B → ℝ := a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)
  have hfi : 2 * finGeomForm M i v + y i = 0 := by
    simp only [v, map_add, map_smul, smul_eq_mul, finGeomForm_single_self, finGeomForm_single]
    rw [show Real.cos (Real.pi / M i j) = c from rfl]
    dsimp only [a, b]
    field_simp [hden]
    ring
  have hfj : 2 * finGeomForm M j v + y j = 0 := by
    simp only [v, map_add, map_smul, smul_eq_mul, finGeomForm_single_self, finGeomForm_single,
      M.symmetric j i]
    rw [show Real.cos (Real.pi / M i j) = c from rfl]
    dsimp only [a, b]
    field_simp [hden]
    ring
  have hfix_i : extRefl M i (v, y) = (v, y) := by rw [extRefl_apply, hfi, zero_smul, sub_zero]
  have hfix_j : extRefl M j (v, y) = (v, y) := by rw [extRefl_apply, hfj, zero_smul, sub_zero]
  have hfix_pow : ∀ k : ℕ, ((extRefl M i * extRefl M j) ^ k) (v, y) = (v, y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, hfix_j, hfix_i]
  have hsplit : (x, y) = (x - v, 0) + (v, y) := by ext k <;> simp
  rw [hsplit, map_add, hfix_pow (M i j), extRefl_mul_pow_apply_zero_snd,
    M.isLiftable_geometricReflection i j, one_apply_eq_self]
  simp

/-- The extended `2|B|`-dimensional representation of `W` on `(B → ℝ) × (B → ℝ)` lifted from
`extRefl M`. -/
private noncomputable def extRep [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) :
    W →* Module.End ℝ ((B → ℝ) × (B → ℝ)) :=
  cs.lift ⟨extRefl M, isLiftable_extRefl M⟩

private lemma extRep_simple [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (i : B) :
    extRep cs (cs.simple i) = extRefl M i :=
  cs.lift_apply_simple (isLiftable_extRefl M) i

private lemma extRep_snd [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (w : W)
    (p : (B → ℝ) × (B → ℝ)) : (extRep cs w p).2 = p.2 := by
  induction w using cs.simple_induction generalizing p with
  | simple i => rw [extRep_simple, extRefl_snd]
  | one => simp
  | mul w₁ w₂ h₁ h₂ => rw [map_mul, mul_apply_eq_comp, h₁, h₂]

private lemma finrank_range_sub_one_le_one_of_simple [Fintype B] [DecidableEq B]
    (cs : CoxeterSystem M W) (i : B) :
    Module.finrank ℝ (LinearMap.range (extRep cs (cs.simple i) - 1)) ≤ 1 := by
  let v : (B → ℝ) × (B → ℝ) := (Pi.single i (1 : ℝ), 0)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun (congrArg Prod.fst h) i
    simp [v] at this
  have hle : LinearMap.range (extRep cs (cs.simple i) - 1) ≤ Submodule.span ℝ {v} := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, extRep_simple, extRefl_apply]
    have hvec : (x - (2 * finGeomForm M i x + y i) • Pi.single i (1 : ℝ), y) - (x, y) =
        (-(2 * finGeomForm M i x + y i)) • v := by
      refine Prod.ext ?_ (by simp [v])
      simp only [Prod.fst_sub, Prod.smul_fst, v]
      module
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hv])

private lemma finrank_range_sub_one_conj [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (u w : W) :
    Module.finrank ℝ (LinearMap.range (extRep cs (u * w * u⁻¹) - 1)) =
      Module.finrank ℝ (LinearMap.range (extRep cs w - 1)) := by
  let e : ((B → ℝ) × (B → ℝ)) ≃ₗ[ℝ] ((B → ℝ) × (B → ℝ)) :=
    LinearEquiv.ofLinearMap (extRep cs u) (extRep cs u⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  have hconj : extRep cs (u * w * u⁻¹) - 1 =
      (e : _ →ₗ[ℝ] _) ∘ₗ (extRep cs w - 1) ∘ₗ (e.symm : _ →ₗ[ℝ] _) := by
    refine LinearMap.ext fun p ↦ ?_
    change extRep cs (u * w * u⁻¹) p - p =
      extRep cs u (extRep cs w (extRep cs u⁻¹ p) - extRep cs u⁻¹ p)
    rw [map_sub, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have hcancel : extRep cs u (extRep cs u⁻¹ p) = p := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hcancel]
  rw [hconj, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

private lemma finrank_range_sub_one_mul_le [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (u v : W) :
    Module.finrank ℝ (LinearMap.range (extRep cs (u * v) - 1)) ≤
      Module.finrank ℝ (LinearMap.range (extRep cs u - 1)) +
        Module.finrank ℝ (LinearMap.range (extRep cs v - 1)) := by
  have hsub : LinearMap.range (extRep cs (u * v) - 1) ≤
      LinearMap.range (extRep cs u - 1) ⊔
        (LinearMap.range (extRep cs v - 1)).map (extRep cs u) := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, map_mul, mul_apply_eq_comp]
    have hdecomp : extRep cs u (extRep cs v p) - p =
        (extRep cs u p - p) + extRep cs u (extRep cs v p - p) := by rw [map_sub]; abel
    rw [hdecomp]
    exact Submodule.add_mem_sup ⟨p, rfl⟩ ⟨extRep cs v p - p, ⟨p, rfl⟩, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (extRep cs u - 1))
    ((LinearMap.range (extRep cs v - 1)).map (extRep cs u))
  have h3 := Submodule.finrank_map_le (extRep cs u) (LinearMap.range (extRep cs v - 1))
  omega

private lemma finrank_range_sub_one_le_of_isReflectionTuple [Fintype B] [DecidableEq B]
    (cs : CoxeterSystem M W) {n : ℕ} (t : Fin n → W) (ht : cs.IsReflectionTuple n t) :
    Module.finrank ℝ (LinearMap.range (extRep cs (monodromyProd t) - 1)) ≤ n := by
  induction n with
  | zero =>
    rw [monodromyProd_zero, map_one, sub_self, LinearMap.range_zero, finrank_bot]
  | succ n ih =>
    rw [monodromyProd_succ]
    have hmul := finrank_range_sub_one_mul_le cs (t 0) (monodromyProd fun k : Fin n ↦ t k.succ)
    obtain ⟨u, i, hui⟩ := ht 0
    have h0 : Module.finrank ℝ (LinearMap.range (extRep cs (t 0) - 1)) ≤ 1 := by
      rw [hui, finrank_range_sub_one_conj]
      exact finrank_range_sub_one_le_one_of_simple cs i
    have htail := ih (fun k : Fin n ↦ t k.succ) (fun k ↦ ht k.succ)
    omega

private lemma extRep_wordProd_fst_eq_zero_of_notMem [Fintype B] [DecidableEq B]
    (cs : CoxeterSystem M W) (l : List B) (y : B → ℝ) {k : B} (hk : k ∉ l) :
    (extRep cs (cs.wordProd l) (0, y)).1 k = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hki : k ≠ i := fun h ↦ hk (h ▸ List.mem_cons_self)
    have hkl : k ∉ l := fun h ↦ hk (List.mem_cons_of_mem i h)
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, extRep_simple]
    set p := extRep cs (cs.wordProd l) (0, y)
    rw [show p = (p.1, p.2) from rfl, extRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hki, ↓reduceIte,
      mul_zero, sub_zero]
    exact ih hkl

private lemma eq_zero_of_extRep_wordProd_fst_eq_zero [Fintype B] [DecidableEq B]
    (cs : CoxeterSystem M W) {l : List B} (hnd : l.Nodup) {y : B → ℝ}
    (hzero : (extRep cs (cs.wordProd l) (0, y)).1 = 0) : ∀ k ∈ l, y k = 0 := by
  induction l with
  | nil => intro k hk; cases hk
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hi_notMem, hl_nd⟩
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, extRep_simple] at hzero
    set p := extRep cs (cs.wordProd l) (0, y)
    have hp_snd : p.2 = y := extRep_snd cs _ _
    have hp_eq : p.1 - (2 * finGeomForm M i p.1 + y i) • Pi.single i (1 : ℝ) = 0 := by
      rw [show p = (p.1, p.2) from rfl, extRefl_apply, hp_snd] at hzero
      exact hzero
    have hp_tail : p.1 = 0 := by
      ext k
      rcases eq_or_ne k i with rfl | hki
      · exact extRep_wordProd_fst_eq_zero_of_notMem cs l y hi_notMem
      · simpa [Pi.single_apply, hki] using congrFun hp_eq k
    have hyi : y i = 0 := by
      have hi := congrFun hp_eq i
      simp only [hp_tail, map_zero, mul_zero, zero_add, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one, zero_sub, neg_eq_zero] at hi
      exact hi
    have hyl := ih hl_nd hp_tail
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hkl
    · exact hyi
    · exact hyl k hkl

/-- **Exact reflection length of a Coxeter element** (Baumeister–Dyer–Stump–Wegener, Lemma 2.1):
every Coxeter element `c` of a finite-rank Coxeter system `(W, B)` satisfies
`cs.reflectionLength c = Fintype.card B`. -/
theorem reflectionLength_eq_card_of_isCoxeterElement [Fintype B] (cs : CoxeterSystem M W) {c : W}
    (hc : cs.IsCoxeterElement c) : cs.reflectionLength c = Fintype.card B := by
  classical
  have hle := cs.reflectionLength_le_card_of_isCoxeterElement hc
  obtain ⟨l, hnd, hmem, rfl⟩ := hc
  let φ : (B → ℝ) →ₗ[ℝ] LinearMap.range (extRep cs (cs.wordProd l) - 1) :=
    LinearMap.codRestrict (LinearMap.range (extRep cs (cs.wordProd l) - 1))
      ((extRep cs (cs.wordProd l) - 1).comp (LinearMap.inr ℝ (B → ℝ) (B → ℝ)))
      (fun y ↦ ⟨(0, y), rfl⟩)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hfst : (extRep cs (cs.wordProd l) (0, y)).1 = 0 := by
      have h0 : ((extRep cs (cs.wordProd l) - 1) (0, y)).1 = 0 :=
        congrArg Prod.fst (congrArg Subtype.val hy)
      simpa [LinearMap.sub_apply, one_apply_eq_self] using h0
    exact funext fun k ↦ eq_zero_of_extRep_wordProd_fst_eq_zero cs hnd hfst k (hmem k)
  have hcard_le : Fintype.card B ≤
      Module.finrank ℝ (LinearMap.range (extRep cs (cs.wordProd l) - 1)) := by
    have h2 : Module.finrank ℝ (LinearMap.range φ) ≤
        Module.finrank ℝ (LinearMap.range (extRep cs (cs.wordProd l) - 1)) := Submodule.finrank_le _
    rwa [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi] at h2
  obtain ⟨t, ht, hprod, -⟩ := cs.exists_isReducedReflectionTuple (cs.wordProd l)
  have hdim_le : Module.finrank ℝ (LinearMap.range (extRep cs (cs.wordProd l) - 1)) ≤
      cs.reflectionLength (cs.wordProd l) := by
    have h := finrank_range_sub_one_le_of_isReflectionTuple cs t ht
    rwa [hprod] at h
  omega

end ExtendedRepresentation

/-! ### 6. Non-Vacuity Witnesses on `TauCeti.permCoxeterSystem 3` -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `TauCeti.permCoxeterSystem 3` ($S_3$):
the Coxeter element `c = s₀ s₁` satisfies `cs.IsCoxeterElement c`, `cs.reflectionLength c = 2`,
the tuple `![s₀, s₁]` is a reduced reflection tuple for `c` (while `![1, 1]` is not a reflection
tuple), `cs.AbsoluteLE s₀ c`, and `¬ cs.AbsoluteLE c s₀` (with `¬ cs.IsCoxeterElement s₀`). -/
theorem exists_absoluteOrder_witness_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let c := s₀ * s₁
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsCoxeterElement c ∧
      ¬ cs.IsCoxeterElement s₀ ∧
      cs.reflectionLength c = 2 ∧
      cs.IsReducedReflectionTuple c ![s₀, s₁] ∧
      ¬ cs.IsReflectionTuple 2 (fun _ : Fin 2 ↦ (1 : Equiv.Perm (Fin 3))) ∧
      cs.AbsoluteLE s₀ c ∧
      ¬ cs.AbsoluteLE c s₀ := by
  intro cs s₀ s₁ c
  have hc : cs.IsCoxeterElement c := by
    refine ⟨[0, 1], by decide, fun i ↦ by fin_cases i <;> decide, ?_⟩
    simp [c, s₀, s₁, cs.wordProd_cons]
  have hlen_c : cs.reflectionLength c = 2 := by
    simpa using cs.reflectionLength_eq_card_of_isCoxeterElement hc
  have hlen_s0 : cs.reflectionLength s₀ = 1 :=
    cs.reflectionLength_of_isReflection (cs.isReflection_simple 0)
  have hnot_cox_s0 : ¬ cs.IsCoxeterElement s₀ := fun h ↦ by
    have h2 := cs.reflectionLength_eq_card_of_isCoxeterElement h
    simp only [Fintype.card_fin] at h2
    omega
  have hred : cs.IsReducedReflectionTuple c ![s₀, s₁] := by
    refine ⟨fun i ↦ ?_, by simp [c], hlen_c.symm⟩
    fin_cases i
    · exact cs.isReflection_simple 0
    · exact cs.isReflection_simple 1
  have hnot_tuple : ¬ cs.IsReflectionTuple 2 (fun _ : Fin 2 ↦ (1 : Equiv.Perm (Fin 3))) :=
    fun h ↦ Nat.not_odd_zero (cs.length_one ▸ (h 0).odd_length)
  have habs : cs.AbsoluteLE s₀ c := by
    rw [cs.absoluteLE_iff, hlen_s0, hlen_c,
      show s₀⁻¹ * c = s₁ by simp [c, s₀, s₁],
      cs.reflectionLength_of_isReflection (cs.isReflection_simple 1)]
  have hnot_abs : ¬ cs.AbsoluteLE c s₀ := by rw [cs.absoluteLE_iff, hlen_c, hlen_s0]; omega
  exact ⟨inferInstance, hc, hnot_cox_s0, hlen_c, hred, hnot_tuple, habs, hnot_abs⟩

end Witnesses

end CoxeterSystem

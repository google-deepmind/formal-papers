module

public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Tenengolts Nonbinary Single-Deletion Correcting Codes

This module formalizes Tenengolts's (1984) $q$-ary single-deletion correcting code on canonical
`Mathlib` and `TauCeti` carriers, reusing the binary Varshamov–Tenengolts single-deletion theorem
(`TauCeti.vtCode_single_deletion_unique`) and the general deletion-code framework
(`PaperLib.Set.IsDeletionCode`, `PaperLib.Set.IsInsdelCorrecting`):

1. **Binary signature, modular sum, and VT syndrome**: for a $q$-ary word
   $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, q$, we define the full binary signature
   `Coding.tenengoltsFullSignature`, the reduced length-$(n - 1)$ signature
   `Coding.tenengoltsSignature`, the modular symbol sum `Coding.tenengoltsSum` in
   $\mathbb{Z}/q\mathbb{Z}$, the signature VT syndrome `Coding.tenengoltsVT` in
   $\mathbb{Z}/n\mathbb{Z}$, and the Tenengolts code `Coding.tenengoltsCode`.
2. **Signature deletion and single-deletion uniqueness**: we prove that deleting any single symbol
   from $x$ induces a single deletion on `Coding.tenengoltsSignature x`
   (`Coding.tenengoltsSignature_deleteAt_exists`), that a $q$-ary word is uniquely reconstructed
   from a single deletion together with its binary signature and the value of the deleted symbol
   (`Coding.eq_of_deleteAt_eq_of_signature_eq_of_val_eq`), and consequently that Tenengolts codes
   uniquely correct any single deletion (`Coding.tenengolts_single_deletion_unique`), are
   $1$-deletion and $1$-insdel-correcting (`Coding.isDeletionCode_tenengoltsCode`,
   `Coding.isInsdelCorrecting_tenengoltsCode`), and satisfy the pigeonhole lower bound
   $n q \cdot |T_{n,q}(a, b)| \ge q^n$ (`Coding.exists_tenengoltsCode_ncard_ge`).
3. **Concrete witnesses and constraint sharpness**: we provide an explicit $3$-ary length-$3$
   non-trivial codeword witness (`Coding.tenengoltsCode_three_three_witness`) and sharpness
   counterexamples showing that neither the modular sum constraint nor the signature VT constraint
   can be dropped (`Coding.tenengolts_sum_constraint_sharpness_witness`,
   `Coding.tenengolts_vt_constraint_sharpness_witness`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Coding.tenengoltsFullSignature`, `Coding.tenengoltsFullSignature_def`,
  `Coding.tenengoltsFullSignature_zero`, `Coding.tenengoltsFullSignature_succ`: full length-$n$
  binary signature of a $q$-ary word.
* `Coding.tenengoltsSignature`, `Coding.tenengoltsSignature_def`,
  `Coding.tenengoltsSignature_apply`, `Coding.tenengoltsSignature_eq_fullSignature_succ`:
  length-$(n - 1)$ binary adjacent-comparison signature.
* `Coding.tenengoltsSum`, `Coding.tenengoltsSum_def`, `Coding.tenengoltsVT`,
  `Coding.tenengoltsVT_def`, `Coding.tenengoltsCode`, `Coding.mem_tenengoltsCode_iff`:
  Tenengolts modular sum, signature VT syndrome, and $q$-ary single-deletion code $T_{n,q}(a, b)$.
* `Coding.tenengoltsSignature_deleteAt_exists`: single deletion on a $q$-ary word induces a single
  deletion on its binary signature.
* `Coding.eq_of_deleteAt_eq_of_signature_eq_of_val_eq`: uniqueness of a $q$-ary word given one
  deletion, its binary signature, and the deleted symbol value.
* `Coding.tenengolts_single_deletion_unique`, `Coding.isDeletionCode_tenengoltsCode`,
  `Coding.isInsdelCorrecting_tenengoltsCode`, `Coding.exists_tenengoltsCode_ncard_ge`: Tenengolts
  single-deletion and single-insdel correction theorems and pigeonhole existence bound.
* `Coding.tenengoltsCode_three_three_witness`,
  `Coding.tenengolts_sum_constraint_sharpness_witness`,
  `Coding.tenengolts_vt_constraint_sharpness_witness`: concrete codeword and sharpness witnesses.

## References

* Wentu Song, Kui Cai, Tony Q. S. Quek, *New Construction of $q$-ary Codes Correcting a Burst of
  at most $t$ Deletions*, arXiv:2401.05859 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Coding

/-! ### Tenengolts signature, modular sum, VT syndrome, and code definition -/

/-- Full length-$n$ binary signature of a $q$-ary word $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, q$:
entry $0$ is $0$, and for $i > 0$ entry $i$ is $1$ if $x_{i - 1} \le x_i$ and $0$ otherwise. -/
def tenengoltsFullSignature {n q : ℕ} (x : Fin n → Fin q) : Fin n → ZMod 2 :=
  fun i ↦
    if h : 0 < i.val then
      if x ⟨i.val - 1, by omega⟩ ≤ x i then 1 else 0
    else 0

/-- Definitional formula for `Coding.tenengoltsFullSignature`. -/
theorem tenengoltsFullSignature_def {n q : ℕ} (x : Fin n → Fin q) :
    tenengoltsFullSignature x =
      fun i ↦
        if h : 0 < i.val then
          if x ⟨i.val - 1, by omega⟩ ≤ x i then 1 else 0
        else 0 := by rfl

/-- The initial entry of `Coding.tenengoltsFullSignature` is $0$. -/
@[simp, grind =]
theorem tenengoltsFullSignature_zero {n q : ℕ} (x : Fin (n + 1) → Fin q) :
    tenengoltsFullSignature x 0 = 0 := by
  rw [tenengoltsFullSignature_def]
  simp

/-- At a successor index `i.succ`, `Coding.tenengoltsFullSignature x i.succ` compares `x i.castSucc`
and `x i.succ`. -/
@[simp, grind =]
theorem tenengoltsFullSignature_succ {n q : ℕ} (x : Fin (n + 1) → Fin q) (i : Fin n) :
    tenengoltsFullSignature x i.succ = if x i.castSucc ≤ x i.succ then 1 else 0 := by
  rw [tenengoltsFullSignature_def]
  dsimp only
  split
  · rfl
  · next h => exact absurd (Nat.succ_pos i.val) h

/-- Reduced length-$(n - 1)$ binary signature $\phi(x)$ of a $q$-ary word $x$: entry $j$ is $1$
if $x_j \le x_{j + 1}$ and $0$ otherwise. -/
def tenengoltsSignature {n q : ℕ} (x : Fin n → Fin q) : Fin (n - 1) → ZMod 2 :=
  fun j ↦ if x ⟨j.val, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ then 1 else 0

/-- Definitional formula for `Coding.tenengoltsSignature`. -/
theorem tenengoltsSignature_def {n q : ℕ} (x : Fin n → Fin q) :
    tenengoltsSignature x =
      fun j ↦ if x ⟨j.val, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ then 1 else 0 := by rfl

/-- Evaluation of `Coding.tenengoltsSignature` at index `j`. -/
@[simp, grind =]
theorem tenengoltsSignature_apply {n q : ℕ} (x : Fin n → Fin q) (j : Fin (n - 1)) :
    tenengoltsSignature x j =
      if x ⟨j.val, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ then 1 else 0 := by rfl

/-- For length $n + 1$, the reduced signature agrees entrywise with the tail of the full
signature. -/
theorem tenengoltsSignature_eq_fullSignature_succ {n q : ℕ} (x : Fin (n + 1) → Fin q) (j : Fin n) :
    tenengoltsSignature x j = tenengoltsFullSignature x j.succ := by
  rw [tenengoltsSignature_apply, tenengoltsFullSignature_succ]
  rfl

/-- Modular symbol sum $\sum_{i = 0}^{n - 1} x_i \in \mathbb{Z} / q\mathbb{Z}$ of a $q$-ary word
$x$. -/
def tenengoltsSum {n q : ℕ} (x : Fin n → Fin q) : ZMod q :=
  ∑ i : Fin n, ((x i).val : ZMod q)

/-- Definitional formula for `Coding.tenengoltsSum`. -/
theorem tenengoltsSum_def {n q : ℕ} (x : Fin n → Fin q) :
    tenengoltsSum x = ∑ i : Fin n, ((x i).val : ZMod q) := by rfl

/-- Signature Varshamov–Tenengolts syndrome of a $q$-ary word $x$, taken modulo $n$. -/
def tenengoltsVT {n q : ℕ} (x : Fin n → Fin q) : ZMod n :=
  (TauCeti.vtSyndrome 1 (tenengoltsSignature x) : ZMod n)

/-- Definitional formula for `Coding.tenengoltsVT`. -/
theorem tenengoltsVT_def {n q : ℕ} (x : Fin n → Fin q) :
    tenengoltsVT x = (TauCeti.vtSyndrome 1 (tenengoltsSignature x) : ZMod n) := by rfl

/-- Tenengolts's $q$-ary single-deletion correcting code $T_{n, q}(a, b)$ of length $n$ over
alphabet size $q$ with signature VT residue $a \in \mathbb{Z} / n\mathbb{Z}$ and symbol-sum
residue $b \in \mathbb{Z} / q\mathbb{Z}$. -/
def tenengoltsCode (n q : ℕ) (a : ZMod n) (b : ZMod q) : Set (Fin n → Fin q) :=
  {x | tenengoltsVT x = a ∧ tenengoltsSum x = b}

/-- Membership characterization for `Coding.tenengoltsCode`. -/
@[simp, grind =]
theorem mem_tenengoltsCode_iff {n q : ℕ} (a : ZMod n) (b : ZMod q) (x : Fin n → Fin q) :
    x ∈ tenengoltsCode n q a b ↔ tenengoltsVT x = a ∧ tenengoltsSum x = b :=
  Iff.rfl

/-! ### Signature deletion and single-deletion reconstruction -/

private lemma deleteAt_apply_of_lt {n : ℕ} {α : Type*} (x : Fin n → α) (d : Fin n)
    (i : Fin (n - 1)) (h : i.val < d.val) :
    TauCeti.deleteAt x d i = x ⟨i.val, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]
  congr 1
  exact Fin.ext (Fin.deleteIdx_of_lt h)

private lemma deleteAt_apply_of_ge {n : ℕ} {α : Type*} (x : Fin n → α) (d : Fin n)
    (i : Fin (n - 1)) (h : d.val ≤ i.val) :
    TauCeti.deleteAt x d i = x ⟨i.val + 1, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]
  congr 1
  exact Fin.ext (Fin.deleteIdx_of_ge h)

/-- Deleting any single coordinate from a $q$-ary word of length $n \ge 2$ induces a single
deletion on its reduced binary signature. -/
theorem tenengoltsSignature_deleteAt_exists {n q : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin q)
    (d : Fin n) :
    ∃ d' : Fin (n - 1),
      tenengoltsSignature (TauCeti.deleteAt x d) =
        TauCeti.deleteAt (tenengoltsSignature x) d' := by
  by_cases hd0 : d.val = 0
  · refine ⟨⟨0, by omega⟩, funext fun j ↦ ?_⟩
    rw [tenengoltsSignature_apply,
      deleteAt_apply_of_ge x d ⟨j.val, by omega⟩ (by dsimp; omega),
      deleteAt_apply_of_ge x d ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      deleteAt_apply_of_ge (tenengoltsSignature x) ⟨0, by omega⟩ j (by dsimp; omega),
      tenengoltsSignature_apply]
  · by_cases hdn : d.val = n - 1
    · refine ⟨⟨n - 2, by omega⟩, funext fun j ↦ ?_⟩
      rw [tenengoltsSignature_apply,
        deleteAt_apply_of_lt x d ⟨j.val, by omega⟩ (by dsimp; omega),
        deleteAt_apply_of_lt x d ⟨j.val + 1, by omega⟩ (by dsimp; omega),
        deleteAt_apply_of_lt (tenengoltsSignature x) ⟨n - 2, by omega⟩ j (by dsimp; omega),
        tenengoltsSignature_apply]
    · have hcheck : ∀ d' : Fin (n - 1), d.val - 1 ≤ d'.val → d'.val ≤ d.val →
          ((if x ⟨d.val - 1, by omega⟩ ≤ x ⟨d.val + 1, by omega⟩ then (1 : ZMod 2) else 0) =
            TauCeti.deleteAt (tenengoltsSignature x) d' ⟨d.val - 1, by omega⟩) →
          tenengoltsSignature (TauCeti.deleteAt x d) =
            TauCeti.deleteAt (tenengoltsSignature x) d' := by
        intro d' hlo hhi hmid_eq
        funext j
        rw [tenengoltsSignature_apply]
        rcases lt_trichotomy (j.val + 1) d.val with hjlt | hjeq | hjgt
        · rw [deleteAt_apply_of_lt x d ⟨j.val, by omega⟩ (by dsimp; omega),
            deleteAt_apply_of_lt x d ⟨j.val + 1, by omega⟩ (by dsimp; omega),
            deleteAt_apply_of_lt (tenengoltsSignature x) d' j (by omega),
            tenengoltsSignature_apply]
        · rw [deleteAt_apply_of_lt x d ⟨j.val, by omega⟩ (by dsimp; omega),
            deleteAt_apply_of_ge x d ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          have hj1 : (⟨j.val, by omega⟩ : Fin n) = ⟨d.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj2 : (⟨j.val + 1 + 1, by omega⟩ : Fin n) = ⟨d.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hj1, hj2]
          exact hmid_eq.trans (congrArg _ (Fin.ext (by dsimp; omega)))
        · rw [deleteAt_apply_of_ge x d ⟨j.val, by omega⟩ (by dsimp; omega),
            deleteAt_apply_of_ge x d ⟨j.val + 1, by omega⟩ (by dsimp; omega),
            deleteAt_apply_of_ge (tenengoltsSignature x) d' j (by omega),
            tenengoltsSignature_apply]
      have hmid :
          (if x ⟨d.val - 1, by omega⟩ ≤ x ⟨d.val + 1, by omega⟩ then (1 : ZMod 2) else 0) =
            tenengoltsSignature x ⟨d.val - 1, by omega⟩ ∨
          (if x ⟨d.val - 1, by omega⟩ ≤ x ⟨d.val + 1, by omega⟩ then (1 : ZMod 2) else 0) =
            tenengoltsSignature x ⟨d.val, by omega⟩ := by
        rw [tenengoltsSignature_apply, tenengoltsSignature_apply,
          show (⟨d.val - 1 + 1, by omega⟩ : Fin n) = d from Fin.ext (by dsimp; omega),
          show (⟨d.val, by omega⟩ : Fin n) = d from Fin.ext rfl]
        by_cases h1 : x ⟨d.val - 1, by omega⟩ ≤ x d <;>
          by_cases h2 : x d ≤ x ⟨d.val + 1, by omega⟩
        · left; simp [h1, le_trans h1 h2]
        · by_cases h3 : x ⟨d.val - 1, by omega⟩ ≤ x ⟨d.val + 1, by omega⟩
          · left; simp [h1, h3]
          · right; simp [h2, h3]
        · by_cases h3 : x ⟨d.val - 1, by omega⟩ ≤ x ⟨d.val + 1, by omega⟩
          · right; simp [h2, h3]
          · left; simp [h1, h3]
        · left
          simp [h1, not_le.mpr (lt_trans (not_le.mp h2) (not_le.mp h1))]
      rcases hmid with hmid₁ | hmid₂
      · refine ⟨⟨d.val, by omega⟩, hcheck ⟨d.val, by omega⟩ (by dsimp; omega) le_rfl ?_⟩
        rw [deleteAt_apply_of_lt (tenengoltsSignature x) ⟨d.val, by omega⟩ _ (by dsimp; omega)]
        exact hmid₁
      · refine ⟨⟨d.val - 1, by omega⟩, hcheck ⟨d.val - 1, by omega⟩ le_rfl (by dsimp; omega) ?_⟩
        rw [deleteAt_apply_of_ge (tenengoltsSignature x) ⟨d.val - 1, by omega⟩ _ (by dsimp; omega),
          show (⟨d.val - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨d.val, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hmid₂

private lemma eq_of_deleteAt_eq_of_signature_eq_of_val_eq_le {n q : ℕ} {x x' : Fin n → Fin q}
    {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂) (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂)
    (hsig : tenengoltsSignature x = tenengoltsSignature x') (hval : x d₁ = x' d₂) :
    x = x' := by
  let y : Fin (n - 1) → Fin q := TauCeti.deleteAt x d₁
  let a : Fin q := x d₁
  have hx'_lt : ∀ r : ℕ, (hr : r < d₂.val) → x' ⟨r, by omega⟩ = y ⟨r, by omega⟩ := by
    intro r hr
    have h := congrFun hdel ⟨r, by omega⟩
    rw [deleteAt_apply_of_lt x' d₂ ⟨r, by omega⟩ hr] at h
    exact h.symm
  have hx_ge : ∀ r : ℕ, d₁.val ≤ r → (hr : r + 1 < n) → x ⟨r + 1, hr⟩ = y ⟨r, by omega⟩ :=
    fun r hr1 _ ↦ (deleteAt_apply_of_ge x d₁ ⟨r, by omega⟩ hr1).symm
  have hsig_le : ∀ r : ℕ, (hr : r + 1 < n) →
      x ⟨r, by omega⟩ ≤ x ⟨r + 1, hr⟩ → x' ⟨r, by omega⟩ ≤ x' ⟨r + 1, hr⟩ := by
    intro r hr hle
    have h := congrFun hsig ⟨r, by omega⟩
    simp only [tenengoltsSignature_apply, hle, ↓reduceIte] at h
    by_contra hnot
    simp [hnot] at h
  have hsig_gt : ∀ r : ℕ, (hr : r + 1 < n) →
      x ⟨r + 1, hr⟩ < x ⟨r, by omega⟩ → x' ⟨r + 1, hr⟩ < x' ⟨r, by omega⟩ := by
    intro r hr hlt
    have h := congrFun hsig ⟨r, by omega⟩
    have hnot : ¬ (x ⟨r, by omega⟩ ≤ x ⟨r + 1, hr⟩) := not_le.mpr hlt
    simp only [tenengoltsSignature_apply, hnot, ↓reduceIte] at h
    by_contra hnot'
    rw [not_lt] at hnot'
    simp [hnot'] at h
  have hno_rel : ∀ (R S : Fin q → Fin q → Prop),
      (∀ u v, S u v → R u v) → (∀ u v w, S u v → R v w → S u w) →
      (∀ u v, R v u → ¬ S u v) →
      (∀ r : ℕ, (hr : r + 1 < n) →
        R (x ⟨r, by omega⟩) (x ⟨r + 1, hr⟩) → R (x' ⟨r, by omega⟩) (x' ⟨r + 1, hr⟩)) →
      ∀ r₀ : ℕ, d₁.val ≤ r₀ → (hr₀ : r₀ < d₂.val) →
        x ⟨r₀, by omega⟩ = a → ¬ S a (y ⟨r₀, by omega⟩) := by
    intro R S hSR htrans hanti hpres r₀ hr₀1 hr₀2 hxr₀ hS0
    have hchain : ∀ t : ℕ, (ht : r₀ + t < d₂.val) →
        S a (y ⟨r₀ + t, by omega⟩) ∧
          R (x ⟨r₀ + t, by omega⟩) (x ⟨r₀ + t + 1, by omega⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨hS0, ?_⟩
        rw [show (⟨r₀ + 0, by omega⟩ : Fin n) = ⟨r₀, by omega⟩ from Fin.ext rfl, hxr₀,
          hx_ge r₀ hr₀1 (by omega)]
        exact hSR _ _ hS0
      | succ t ih =>
        intro ht
        obtain ⟨ha_S, hx_R⟩ := ih (by omega)
        have hx'_R := hpres (r₀ + t) (by omega) hx_R
        rw [hx'_lt (r₀ + t) (by omega), hx'_lt (r₀ + t + 1) (by omega)] at hx'_R
        refine ⟨htrans _ _ _ ha_S hx'_R, ?_⟩
        rw [show (⟨r₀ + (t + 1), by omega⟩ : Fin n) = ⟨r₀ + t + 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨r₀ + (t + 1) + 1, by omega⟩ : Fin n) = ⟨r₀ + t + 1 + 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          hx_ge (r₀ + t) (by omega) (by omega), hx_ge (r₀ + t + 1) (by omega) (by omega)]
        exact hx'_R
    obtain ⟨ha_last, hx_last⟩ := hchain (d₂.val - 1 - r₀) (by omega)
    have hx'_last := hpres (r₀ + (d₂.val - 1 - r₀)) (by omega) hx_last
    rw [show (⟨r₀ + (d₂.val - 1 - r₀), by omega⟩ : Fin n) = ⟨d₂.val - 1, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨r₀ + (d₂.val - 1 - r₀) + 1, by omega⟩ : Fin n) = d₂ from Fin.ext (by dsimp; omega),
      hx'_lt (d₂.val - 1) (by omega), ← hval] at hx'_last
    rw [show (⟨r₀ + (d₂.val - 1 - r₀), by omega⟩ : Fin (n - 1)) = ⟨d₂.val - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] at ha_last
    exact hanti _ _ hx'_last ha_last
  have hno_lt := hno_rel (· ≤ ·) (· < ·) (fun _ _ ↦ le_of_lt) (fun _ _ _ ↦ lt_of_lt_of_le)
    (fun _ _ ↦ not_lt_of_ge) hsig_le
  have hno_gt := hno_rel (fun u v ↦ v < u) (fun u v ↦ v < u) (fun _ _ h ↦ h)
    (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) (fun _ _ ↦ lt_asymm) hsig_gt
  have hy_const : ∀ k : ℕ, (hk : d₁.val + k < d₂.val) → y ⟨d₁.val + k, by omega⟩ = a := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases lt_trichotomy a (y ⟨d₁.val + 0, by omega⟩) with hlt | heq | hgt
      · exact absurd hlt (hno_lt d₁.val le_rfl hk rfl)
      · exact heq.symm
      · exact absurd hgt (hno_gt d₁.val le_rfl hk rfl)
    | succ k ih =>
      intro hk
      have hxr : x ⟨d₁.val + (k + 1), by omega⟩ = a := by
        rw [show (⟨d₁.val + (k + 1), by omega⟩ : Fin n) = ⟨d₁.val + k + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hx_ge (d₁.val + k) (by omega) (by omega)]
        exact ih (by omega)
      rcases lt_trichotomy a (y ⟨d₁.val + (k + 1), by omega⟩) with hlt | heq | hgt
      · exact absurd hlt (hno_lt (d₁.val + (k + 1)) (by omega) hk hxr)
      · exact heq.symm
      · exact absurd hgt (hno_gt (d₁.val + (k + 1)) (by omega) hk hxr)
  ext i
  by_cases hi1 : i.val < d₁.val
  · have h := congrFun hdel ⟨i.val, by omega⟩
    rw [deleteAt_apply_of_lt x d₁ ⟨i.val, by omega⟩ hi1,
      deleteAt_apply_of_lt x' d₂ ⟨i.val, by omega⟩ (by dsimp; omega)] at h
    exact congrArg Fin.val h
  · by_cases hi2 : d₂.val < i.val
    · have h := congrFun hdel ⟨i.val - 1, by omega⟩
      rw [deleteAt_apply_of_ge x d₁ ⟨i.val - 1, by omega⟩ (by dsimp; omega),
        deleteAt_apply_of_ge x' d₂ ⟨i.val - 1, by omega⟩ (by dsimp; omega),
        show (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at h
      exact congrArg Fin.val h
    · have hxi : x i = a := by
        by_cases heq : i.val = d₁.val
        · exact congrArg x (Fin.ext heq)
        · rw [show i = ⟨i.val - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
            hx_ge (i.val - 1) (by omega) (by omega),
            show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) =
              ⟨d₁.val + (i.val - 1 - d₁.val), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hy_const (i.val - 1 - d₁.val) (by omega)
      have hx'i : x' i = a := by
        by_cases heq : i.val = d₂.val
        · rw [show i = d₂ from Fin.ext heq, ← hval]
        · rw [show i = ⟨i.val, by omega⟩ from Fin.ext rfl, hx'_lt i.val (by omega),
            show (⟨i.val, by omega⟩ : Fin (n - 1)) =
              ⟨d₁.val + (i.val - d₁.val), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hy_const (i.val - d₁.val) (by omega)
      exact congrArg Fin.val (hxi.trans hx'i.symm)

/-- A $q$-ary word is uniquely determined by a single deletion together with its reduced binary
signature and the value of the deleted symbol. -/
theorem eq_of_deleteAt_eq_of_signature_eq_of_val_eq {n q : ℕ} {x x' : Fin n → Fin q}
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂)
    (hsig : tenengoltsSignature x = tenengoltsSignature x')
    (hval : x d₁ = x' d₂) : x = x' := by
  rcases le_total d₁ d₂ with hd | hd
  · exact eq_of_deleteAt_eq_of_signature_eq_of_val_eq_le hd hdel hsig hval
  · exact (eq_of_deleteAt_eq_of_signature_eq_of_val_eq_le hd hdel.symm hsig.symm hval.symm).symm

/-! ### Tenengolts single-deletion and single-insdel correction theorems -/

private lemma deleted_val_eq_of_sum_eq {n q : ℕ} {x x' : Fin n → Fin q}
    (hsum : tenengoltsSum x = tenengoltsSum x')
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x d₁ = x' d₂ := by
  have h1 := Fin.sum_univ_deleteIdx (fun i ↦ ((x i).val : ZMod q)) d₁
  have h2 := Fin.sum_univ_deleteIdx (fun i ↦ ((x' i).val : ZMod q)) d₂
  have hsum_del :
      (∑ i : Fin (n - 1), ((x (Fin.deleteIdx d₁ i)).val : ZMod q)) =
        ∑ i : Fin (n - 1), ((x' (Fin.deleteIdx d₂ i)).val : ZMod q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun hdel i
    rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply] at hi
    rw [hi]
  rw [tenengoltsSum_def, tenengoltsSum_def] at hsum
  have hcast : ((x d₁).val : ZMod q) = ((x' d₂).val : ZMod q) := by
    apply add_left_cancel (a := ∑ i : Fin (n - 1), ((x (Fin.deleteIdx d₁ i)).val : ZMod q))
    rw [h1, hsum, ← h2, hsum_del]
  have : NeZero q := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (x d₁).isLt)⟩
  have hval : (x d₁).val = (x' d₂).val := by
    have hv1 := ZMod.val_natCast_of_lt (x d₁).isLt
    have hv2 := ZMod.val_natCast_of_lt (x' d₂).isLt
    rw [← hv1, ← hv2, hcast]
  exact Fin.ext hval

/-- **Tenengolts single-deletion uniqueness theorem**: if two $q$-ary words share the same signature
VT syndrome modulo $n$ and the same symbol sum modulo $q$, and agree after deleting one coordinate
from each, then the two words are equal. -/
theorem tenengolts_single_deletion_unique {n q : ℕ} {x x' : Fin n → Fin q}
    (hvt : tenengoltsVT x = tenengoltsVT x') (hsum : tenengoltsSum x = tenengoltsSum x')
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) : x = x' := by
  have hval : x d₁ = x' d₂ := deleted_val_eq_of_sum_eq hsum hdel
  by_cases hn : 2 ≤ n
  · obtain ⟨d₁', hd₁'⟩ := tenengoltsSignature_deleteAt_exists hn x d₁
    obtain ⟨d₂', hd₂'⟩ := tenengoltsSignature_deleteAt_exists hn x' d₂
    have hsig_del : TauCeti.deleteAt (tenengoltsSignature x) d₁' =
        TauCeti.deleteAt (tenengoltsSignature x') d₂' := by rw [← hd₁', ← hd₂', hdel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsig1 : tenengoltsSignature x ∈ TauCeti.vtCode m (tenengoltsVT x) := rfl
    have hsig2 : tenengoltsSignature x' ∈ TauCeti.vtCode m (tenengoltsVT x) := by
      rw [TauCeti.mem_vtCode_iff, ← tenengoltsVT_def, hvt]
    exact eq_of_deleteAt_eq_of_signature_eq_of_val_eq hdel
      (TauCeti.vtCode_single_deletion_unique hsig1 hsig2 hsig_del) hval
  · exact eq_of_deleteAt_eq_of_signature_eq_of_val_eq hdel
      (funext fun j ↦ absurd j.isLt (by omega)) hval

private lemma orderEmb_succ_eq_succAbove {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    exact (Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self d)).2
      (h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j))
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have hi := congrFun (Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono) i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb,
    Fin.succAboveOrderEmb_apply] at hi
  exact hi

private lemma exists_ofFn_deleteAt_of_sublist {m : ℕ} {α : Type*}
    {x : Fin (m + 1) → α} {y : List α} (hlen : y.length = m)
    (hsub : List.Sublist y (List.ofFn x)) :
    ∃ d : Fin (m + 1), y = List.ofFn (TauCeti.deleteAt x d) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let ι : Fin m ↪o Fin (m + 1) :=
    (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding)
  obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove ι
  refine ⟨d, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  have hget := he ⟨i, hi₁⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  rw [List.getElem_ofFn]
  have hidx : (⟨(e ⟨i, hi₁⟩).val,
      Nat.lt_of_lt_of_eq (e ⟨i, hi₁⟩).isLt (List.length_ofFn (f := x))⟩ : Fin (m + 1)) =
      ι ⟨i, hlen ▸ hi₁⟩ :=
    Fin.ext rfl
  exact hget.trans (congrArg x (hidx.trans (hd ⟨i, hlen ▸ hi₁⟩)))

/-- Every Tenengolts code $T_{n, q}(a, b)$ is a $q$-ary $1$-deletion code. -/
theorem isDeletionCode_tenengoltsCode (n q : ℕ) (a : ZMod n) (b : ZMod q) :
    PaperLib.Set.IsDeletionCode (tenengoltsCode n q a b) 1 := by
  intro c hc c' hc' y hlen h₁ h₂
  cases n with
  | zero => exact Subsingleton.elim c c'
  | succ m =>
    rw [Nat.add_sub_cancel] at hlen
    obtain ⟨d₁, hd₁⟩ := exists_ofFn_deleteAt_of_sublist hlen h₁
    obtain ⟨d₂, hd₂⟩ := exists_ofFn_deleteAt_of_sublist hlen h₂
    have hdel : TauCeti.deleteAt c d₁ = TauCeti.deleteAt c' d₂ :=
      List.ofFn_inj.mp (hd₁.symm.trans hd₂)
    rw [mem_tenengoltsCode_iff] at hc hc'
    exact tenengolts_single_deletion_unique (hc.1.trans hc'.1.symm) (hc.2.trans hc'.2.symm) hdel

/-- Every Tenengolts code $T_{n, q}(a, b)$ is a $q$-ary $1$-insdel-correcting code. -/
theorem isInsdelCorrecting_tenengoltsCode (n q : ℕ) (a : ZMod n) (b : ZMod q) :
    PaperLib.Set.IsInsdelCorrecting (tenengoltsCode n q a b) 1 :=
  (isDeletionCode_tenengoltsCode n q a b).isInsdelCorrecting

/-- **Tenengolts pigeonhole bound**: for every $n \ge 1$ and $q \ge 1$, there exist residues
$a \in \mathbb{Z} / n\mathbb{Z}$ and $b \in \mathbb{Z} / q\mathbb{Z}$ such that
$n q \cdot |T_{n, q}(a, b)| \ge q^n$. -/
theorem exists_tenengoltsCode_ncard_ge {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ (a : ZMod n) (b : ZMod q), q ^ n ≤ n * q * (tenengoltsCode n q a b).ncard := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  let g : (Fin n → Fin q) → ZMod n × ZMod q := fun x ↦ (tenengoltsVT x, tenengoltsSum x)
  have hfib : (∑ p : ZMod n × ZMod q, (Finset.univ.filter fun x ↦ g x = p).card) = q ^ n := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin n → Fin q)))
      (t := (Finset.univ : Finset (ZMod n × ZMod q))) (g := g)
    simpa [Fintype.card_pi, Fintype.card_fin] using h
  by_contra hlt
  push Not at hlt
  have hsum_lt : (∑ p : ZMod n × ZMod q, (Finset.univ.filter fun x ↦ g x = p).card) * (n * q) <
      (∑ _p : ZMod n × ZMod q, q ^ n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ ?_
    have hset : tenengoltsCode n q p.1 p.2 =
        ((Finset.univ.filter fun x ↦ g x = p) : Set (Fin n → Fin q)) := by
      ext x; simp [g, Prod.ext_iff]
    have hp := hlt p.1 p.2
    rw [hset, Set.ncard_coe_finset] at hp
    linarith
  rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
    smul_eq_mul, mul_comm (q ^ n) (n * q)] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-! ### Concrete codeword and constraint-sharpness witnesses -/

/-- Non-trivial concrete witness for `Coding.tenengoltsCode` at $n = 3, q = 3$: the distinct
codewords `![0, 1, 2]` and `![2, 1, 0]` both lie in $T_{3, 3}(0, 0)$, which is a $1$-deletion
code. -/
theorem tenengoltsCode_three_three_witness :
    let c₁ : Fin 3 → Fin 3 := ![0, 1, 2]
    let c₂ : Fin 3 → Fin 3 := ![2, 1, 0]
    c₁ ≠ c₂ ∧ c₁ ∈ tenengoltsCode 3 3 0 0 ∧ c₂ ∈ tenengoltsCode 3 3 0 0 ∧
      PaperLib.Set.IsDeletionCode (tenengoltsCode 3 3 0 0) 1 := by
  intro c₁ c₂
  refine ⟨fun h ↦ by have h0 := congrFun h 0; revert h0; decide, ?_, ?_,
    isDeletionCode_tenengoltsCode 3 3 0 0⟩ <;>
  · rw [mem_tenengoltsCode_iff, tenengoltsVT_def, tenengoltsSum_def,
      TauCeti.vtSyndrome_one_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    decide

/-- Sharpness of the modular sum constraint in `Coding.tenengolts_single_deletion_unique`:
at $n = 3, q = 3$, the distinct words `![0, 1, 2]` and `![0, 1, 1]` have identical binary
signatures and identical VT syndromes, and share a single deletion `![0, 1]`, yet differ in
`Coding.tenengoltsSum`. -/
theorem tenengolts_sum_constraint_sharpness_witness :
    let x : Fin 3 → Fin 3 := ![0, 1, 2]
    let x' : Fin 3 → Fin 3 := ![0, 1, 1]
    x ≠ x' ∧ tenengoltsSignature x = tenengoltsSignature x' ∧
      tenengoltsVT x = tenengoltsVT x' ∧ tenengoltsSum x ≠ tenengoltsSum x' ∧
      TauCeti.deleteAt x 2 = TauCeti.deleteAt x' 2 := by
  intro x x'
  refine ⟨fun h ↦ by have h2 := congrFun h 2; revert h2; decide,
    by ext j; fin_cases j <;> decide, ?_, ?_, by ext i; fin_cases i <;> decide⟩
  · rw [tenengoltsVT_def, tenengoltsVT_def, TauCeti.vtSyndrome_one_eq,
      TauCeti.vtSyndrome_one_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  · rw [tenengoltsSum_def, tenengoltsSum_def, Fin.sum_univ_three, Fin.sum_univ_three]
    decide

/-- Sharpness of the signature VT constraint in `Coding.tenengolts_single_deletion_unique`:
at $n = 3, q = 3$, the distinct words `![0, 1, 2]` and `![1, 2, 0]` have identical modular symbol
sums modulo $3$ and share a single deletion `![1, 2]`, yet differ in `Coding.tenengoltsVT`. -/
theorem tenengolts_vt_constraint_sharpness_witness :
    let x : Fin 3 → Fin 3 := ![0, 1, 2]
    let x' : Fin 3 → Fin 3 := ![1, 2, 0]
    x ≠ x' ∧ tenengoltsSum x = tenengoltsSum x' ∧ tenengoltsVT x ≠ tenengoltsVT x' ∧
      TauCeti.deleteAt x 0 = TauCeti.deleteAt x' 2 := by
  intro x x'
  refine ⟨fun h ↦ by have h0 := congrFun h 0; revert h0; decide, ?_, ?_,
    by ext i; fin_cases i <;> decide⟩
  · rw [tenengoltsSum_def, tenengoltsSum_def, Fin.sum_univ_three, Fin.sum_univ_three]
    decide
  · rw [tenengoltsVT_def, tenengoltsVT_def, TauCeti.vtSyndrome_one_eq,
      TauCeti.vtSyndrome_one_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    decide

end Coding

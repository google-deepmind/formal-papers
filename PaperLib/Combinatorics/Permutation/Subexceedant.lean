module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Mantaci–Rakotondrajao Subexceedant Functions and Permutations

This module develops subexceedant functions on `Fin n` and establishes their canonical recursive
bijection with the symmetric group `Equiv.Perm (Fin n)` due to Mantaci and Rakotondrajao.

In $0$-based indexing on $[n]_0 = \{0, 1, \dots, n - 1\}$, a *subexceedant function* of length $n$
is a dependent map $f : \prod_{i \in [n]_0} [i + 1]_0$, so that $0 \le f(i) \le i$ for every
$i \in [n]_0$ (equivalently, in $1$-based indexing, $g(i + 1) = f(i) + 1 \in \{1, \dots, i + 1\}$).
Viewing each value $f(i)$ as an element $t_f(i) \in [n]_0$ with $t_f(i) \le i$, the
Mantaci–Rakotondrajao map sends $f$ to the product of transpositions
\[
  \Phi(f) = (n - 1 \;\; t_f(n - 1)) \cdots (1 \;\; t_f(1)) (0 \;\; t_f(0)) \in \mathrm{Sym}([n]_0),
\]
and its inverse recursively extracts $\sigma(n - 1)$ and applies the window-exchange transposition
$(n - 1 \;\; \sigma(n - 1)) \circ \sigma$ to restrict to $[n - 1]_0$.

## Main declarations

* `PaperLib.Equiv.Perm.Subexceedant`: $0$-based subexceedant functions
  `(i : Fin n) → Fin (i.val + 1)`.
* `PaperLib.Equiv.Perm.Subexceedant.val1`, `PaperLib.Equiv.Perm.Subexceedant.val1_def`,
  `PaperLib.Equiv.Perm.Subexceedant.one_le_val1`, `PaperLib.Equiv.Perm.Subexceedant.val1_le`,
  `PaperLib.Equiv.Perm.Subexceedant.ofVal1`, `PaperLib.Equiv.Perm.Subexceedant.val1_ofVal1`,
  `PaperLib.Equiv.Perm.Subexceedant.val1_ofVal1_eq`,
  `PaperLib.Equiv.Perm.Subexceedant.ofVal1_val1`,
  `PaperLib.Equiv.Perm.Subexceedant.card_eq`: $1$-based correspondence and exact cardinality
  `Fintype.card (Subexceedant n) = n.factorial`.
* `PaperLib.Equiv.Perm.Subexceedant.restrict`, `PaperLib.Equiv.Perm.Subexceedant.restrict_def`,
  `PaperLib.Equiv.Perm.Subexceedant.restrict_apply`, `PaperLib.Equiv.Perm.Subexceedant.snoc`,
  `PaperLib.Equiv.Perm.Subexceedant.snoc_def`, `PaperLib.Equiv.Perm.Subexceedant.snoc_castSucc`,
  `PaperLib.Equiv.Perm.Subexceedant.snoc_last`,
  `PaperLib.Equiv.Perm.Subexceedant.restrict_snoc`,
  `PaperLib.Equiv.Perm.Subexceedant.snoc_restrict`, `PaperLib.Equiv.Perm.Subexceedant.snoc_inj`,
  `PaperLib.Equiv.Perm.Subexceedant.snocEquiv`,
  `PaperLib.Equiv.Perm.Subexceedant.snocEquiv_apply`,
  `PaperLib.Equiv.Perm.Subexceedant.snocEquiv_symm_apply`: prefix restriction and last-coordinate
  extension.
* `PaperLib.Equiv.Perm.Subexceedant.target`, `PaperLib.Equiv.Perm.Subexceedant.target_def`,
  `PaperLib.Equiv.Perm.Subexceedant.val_target`, `PaperLib.Equiv.Perm.Subexceedant.target_le`,
  `PaperLib.Equiv.Perm.Subexceedant.val_target_add_one`,
  `PaperLib.Equiv.Perm.Subexceedant.target_last`,
  `PaperLib.Equiv.Perm.Subexceedant.target_castSucc`: ambient `Fin n` target index of a
  subexceedant entry.
* `PaperLib.Equiv.Perm.embedSucc`, `PaperLib.Equiv.Perm.embedSucc_castSucc`,
  `PaperLib.Equiv.Perm.embedSucc_last`, `PaperLib.Equiv.Perm.embedSucc_symm_castSucc`,
  `PaperLib.Equiv.Perm.embedSucc_symm_last`, `PaperLib.Equiv.Perm.embedSucc_swap`,
  `PaperLib.Equiv.Perm.embedSucc_injective`,
  `PaperLib.Equiv.Perm.val_lt_of_apply_last_eq`, `PaperLib.Equiv.Perm.restrictLast`,
  `PaperLib.Equiv.Perm.castSucc_restrictLast`, `PaperLib.Equiv.Perm.val_restrictLast`,
  `PaperLib.Equiv.Perm.castSucc_restrictLast_symm`,
  `PaperLib.Equiv.Perm.embedSucc_restrictLast`,
  `PaperLib.Equiv.Perm.restrictLast_embedSucc`, `PaperLib.Equiv.Perm.restrictLast_one`,
  `PaperLib.Equiv.Perm.restrictLast_mul`: monoid embedding
  `Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` and its inverse restriction
  on last-fixing permutations.
* `PaperLib.Equiv.Perm.Subexceedant.toPerm`, `PaperLib.Equiv.Perm.Subexceedant.toPerm_zero`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_succ`, `PaperLib.Equiv.Perm.Subexceedant.toPerm_def`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_snoc`, `PaperLib.Equiv.Perm.Subexceedant.toPerm_last`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_eq_list_foldl`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_eq_list_foldr`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_eq_reverse_foldr`,
  `PaperLib.Equiv.Perm.Subexceedant.inv_toPerm_eq_list_foldr`: Mantaci–Rakotondrajao recursive and
  list-fold transposition factorizations.
* `PaperLib.Equiv.Perm.swap_last_mul_apply`, `PaperLib.Equiv.Perm.swap_last_mul_last`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm`, `PaperLib.Equiv.Perm.Subexceedant.ofPerm_zero`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_succ`, `PaperLib.Equiv.Perm.Subexceedant.ofPerm_last`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_castSucc`,
  `PaperLib.Equiv.Perm.Subexceedant.restrict_ofPerm`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_toPerm`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_ofPerm`,
  `PaperLib.Equiv.Perm.subexceedantEquiv`, `PaperLib.Equiv.Perm.subexceedantEquiv_apply`,
  `PaperLib.Equiv.Perm.subexceedantEquiv_symm_apply`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_injective`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_surjective`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_injective`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_surjective`: window-exchange formula, recursive inverse,
  and canonical equivalence `Subexceedant n ≃ Equiv.Perm (Fin n)`.
* `PaperLib.Equiv.Perm.Subexceedant.idCode`, `PaperLib.Equiv.Perm.Subexceedant.idCode_apply`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_idCode`, `PaperLib.Equiv.Perm.Subexceedant.ofPerm_one`,
  `PaperLib.Equiv.Perm.Subexceedant.zeroCode`, `PaperLib.Equiv.Perm.Subexceedant.zeroCode_apply`,
  `PaperLib.Equiv.Perm.Subexceedant.toPerm_zeroCode`,
  `PaperLib.Equiv.Perm.Subexceedant.ofPerm_finRotate`,
  `PaperLib.Equiv.Perm.exists_subexceedant_toPerm_cycle_fin3`,
  `PaperLib.Equiv.Perm.exists_subexceedant_toPerm_witness_fin4`,
  `PaperLib.Equiv.Perm.subexceedant_ofPerm_revPerm_fin4`: extreme codes and small-rank witnesses.

## References

* R. Mantaci and F. Rakotondrajao, *A permutations representation that knows what "Eulerian"
  means*, Discrete Mathematics & Theoretical Computer Science 4 (2001), no. 2,
  DOI `10.46298/dmtcs.271`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press (1997),
  DOI `10.1017/cbo9780511805967`.
* L. Lovász, *Combinatorial Problems and Exercises*, Elsevier (1993),
  DOI `10.1016/c2009-0-09109-0`.
* Hasan Arslan, Alnour Altoum, Mariam Zaarour, *Integer Representations of Classical Weyl
  Groups*, arXiv:2211.00427 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)

section SubexceedantBasics

/-- A $0$-based subexceedant function of length `n`, assigning to each index `i : Fin n` an
element of `Fin (i.val + 1)` (so `(f i).val ≤ i.val`). -/
abbrev Subexceedant (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

namespace Subexceedant

variable {n : ℕ}

/-- The $1$-based value `(f i).val + 1` of a subexceedant function `f : Subexceedant n` at
`i : Fin n`, satisfying `1 ≤ f.val1 i ≤ i.val + 1`. -/
def val1 (f : Subexceedant n) (i : Fin n) : ℕ :=
  (f i).val + 1

/-- Definitional unfolding of `Subexceedant.val1`. -/
theorem val1_def (f : Subexceedant n) (i : Fin n) : f.val1 i = (f i).val + 1 := by
  rfl

/-- Every $1$-based value of a subexceedant function is at least `1`. -/
theorem one_le_val1 (f : Subexceedant n) (i : Fin n) : 1 ≤ f.val1 i :=
  Nat.succ_pos _

/-- Every $1$-based value of a subexceedant function at `i` is at most `i.val + 1`. -/
theorem val1_le (f : Subexceedant n) (i : Fin n) : f.val1 i ≤ i.val + 1 :=
  Nat.succ_le_of_lt (f i).isLt

/-- Constructs a `Subexceedant n` from a $1$-based function `g : Fin n → ℕ` satisfying
`1 ≤ g i` and `g i ≤ i.val + 1` for every `i : Fin n`. -/
def ofVal1 (g : Fin n → ℕ) (h1 : ∀ i, 1 ≤ g i) (h2 : ∀ i, g i ≤ i.val + 1) :
    Subexceedant n :=
  fun i ↦ ⟨g i - 1, by
    have h1i := h1 i
    have h2i := h2 i
    omega⟩

/-- Evaluating the $1$-based values of `Subexceedant.ofVal1 g h1 h2` recovers `g`. -/
@[simp]
theorem val1_ofVal1 (g : Fin n → ℕ) (h1 : ∀ i, 1 ≤ g i) (h2 : ∀ i, g i ≤ i.val + 1)
    (i : Fin n) : (ofVal1 g h1 h2).val1 i = g i := by
  rw [val1_def, ofVal1]
  exact Nat.sub_add_cancel (h1 i)

/-- Functional form of `val1_ofVal1`: `(ofVal1 g h1 h2).val1 = g`. -/
theorem val1_ofVal1_eq (g : Fin n → ℕ) (h1 : ∀ i, 1 ≤ g i) (h2 : ∀ i, g i ≤ i.val + 1) :
    (ofVal1 g h1 h2).val1 = g :=
  funext (val1_ofVal1 g h1 h2)

/-- Reconstructing a subexceedant function from its $1$-based values recovers the original
subexceedant function. -/
@[simp]
theorem ofVal1_val1 (f : Subexceedant n) : ofVal1 f.val1 f.one_le_val1 f.val1_le = f := by
  ext i
  exact Nat.add_sub_cancel (f i).val 1

/-- The number of subexceedant functions of length `n` is `n!`. -/
theorem card_eq (n : ℕ) : Fintype.card (Subexceedant n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]

/-- Restricts a subexceedant function `f : Subexceedant (n + 1)` to its first `n` coordinates. -/
def restrict (f : Subexceedant (n + 1)) : Subexceedant n :=
  fun i ↦ f i.castSucc

/-- Definitional unfolding of `Subexceedant.restrict`. -/
theorem restrict_def (f : Subexceedant (n + 1)) : f.restrict = fun i : Fin n ↦ f i.castSucc := by
  rfl

/-- Evaluation of `f.restrict` at `i : Fin n`. -/
@[simp]
theorem restrict_apply (f : Subexceedant (n + 1)) (i : Fin n) : f.restrict i = f i.castSucc := by
  rfl

/-- Extends a subexceedant function `f : Subexceedant n` by appending `k : Fin (n + 1)` at
coordinate `Fin.last n`. -/
def snoc (f : Subexceedant n) (k : Fin (n + 1)) : Subexceedant (n + 1) :=
  Fin.snoc f k

/-- Definitional unfolding of `Subexceedant.snoc`. -/
theorem snoc_def (f : Subexceedant n) (k : Fin (n + 1)) : f.snoc k = Fin.snoc f k := by
  rfl

/-- Evaluation of `f.snoc k` at an embedded index `i.castSucc`. -/
@[simp]
theorem snoc_castSucc (f : Subexceedant n) (k : Fin (n + 1)) (i : Fin n) :
    f.snoc k i.castSucc = f i := by
  simp [snoc]

/-- Evaluation of `f.snoc k` at the last index `Fin.last n`. -/
@[simp]
theorem snoc_last (f : Subexceedant n) (k : Fin (n + 1)) : f.snoc k (Fin.last n) = k := by
  simp [snoc]

/-- Restricting `f.snoc k` recovers `f`. -/
@[simp]
theorem restrict_snoc (f : Subexceedant n) (k : Fin (n + 1)) : (f.snoc k).restrict = f := by
  ext i
  simp [snoc, restrict]

/-- Appending the last value `f (Fin.last n)` to `f.restrict` recovers `f`. -/
@[simp]
theorem snoc_restrict (f : Subexceedant (n + 1)) : f.restrict.snoc (f (Fin.last n)) = f :=
  Fin.snoc_init_self f

/-- Injectivity of `Subexceedant.snoc` in both arguments. -/
theorem snoc_inj {f g : Subexceedant n} {j k : Fin (n + 1)} :
    f.snoc j = g.snoc k ↔ f = g ∧ j = k :=
  Fin.snoc_inj

/-- Canonical equivalence splitting `Subexceedant (n + 1)` into `Subexceedant n × Fin (n + 1)`. -/
def snocEquiv (n : ℕ) : Subexceedant n × Fin (n + 1) ≃ Subexceedant (n + 1) where
  toFun p := p.1.snoc p.2
  invFun f := (f.restrict, f (Fin.last n))
  left_inv p := Prod.ext (restrict_snoc p.1 p.2) (snoc_last p.1 p.2)
  right_inv f := snoc_restrict f

/-- Forward evaluation of `Subexceedant.snocEquiv`. -/
@[simp, grind =]
theorem snocEquiv_apply (p : Subexceedant n × Fin (n + 1)) :
    snocEquiv n p = p.1.snoc p.2 := by
  rfl

/-- Inverse evaluation of `Subexceedant.snocEquiv`. -/
@[simp, grind =]
theorem snocEquiv_symm_apply (f : Subexceedant (n + 1)) :
    (snocEquiv n).symm f = (f.restrict, f (Fin.last n)) := by
  rfl

/-- Embeds `f i : Fin (i.val + 1)` into the ambient type `Fin n`. -/
def target (f : Subexceedant n) (i : Fin n) : Fin n :=
  ⟨(f i).val, Nat.lt_of_lt_of_le (f i).isLt i.isLt⟩

/-- Definitional unfolding of `Subexceedant.target`. -/
theorem target_def (f : Subexceedant n) (i : Fin n) :
    f.target i = ⟨(f i).val, Nat.lt_of_lt_of_le (f i).isLt i.isLt⟩ := by
  rfl

/-- Underlying natural-number value of `f.target i`. -/
@[simp]
theorem val_target (f : Subexceedant n) (i : Fin n) : (f.target i).val = (f i).val := by
  rfl

/-- Subexceedant bound in `Fin n`: `f.target i ≤ i` for all `i : Fin n`. -/
theorem target_le (f : Subexceedant n) (i : Fin n) : f.target i ≤ i :=
  Nat.lt_succ_iff.mp (f i).isLt

/-- Relation between `f.target i` and the $1$-based value `f.val1 i`. -/
theorem val_target_add_one (f : Subexceedant n) (i : Fin n) :
    (f.target i).val + 1 = f.val1 i := by
  rfl

/-- At `Fin.last n`, `f.target (Fin.last n)` coincides with `f (Fin.last n)`. -/
theorem target_last (f : Subexceedant (n + 1)) : f.target (Fin.last n) = f (Fin.last n) := by
  rfl

/-- Compatibility of `Subexceedant.target` with `Fin.castSucc` and `Subexceedant.restrict`. -/
@[simp]
theorem target_castSucc (f : Subexceedant (n + 1)) (i : Fin n) :
    f.target i.castSucc = (f.restrict.target i).castSucc := by
  rfl

end Subexceedant

end SubexceedantBasics

section PermEmbedding

/-- Embeds `Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` as a monoid homomorphism fixing
`Fin.last n` and acting on `i.castSucc` by `(σ i).castSucc`. -/
def embedSucc (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) where
  toFun σ :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ.symm i).castSucc)
      left_inv := fun j ↦ by cases j using Fin.lastCases <;> simp
      right_inv := fun j ↦ by cases j using Fin.lastCases <;> simp }
  map_one' := by
    ext j
    cases j using Fin.lastCases <;> simp
  map_mul' σ τ := by
    ext j
    cases j using Fin.lastCases <;> simp

/-- Action of `embedSucc n σ` on `i.castSucc`. -/
@[simp]
theorem embedSucc_castSucc (n : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    embedSucc n σ i.castSucc = (σ i).castSucc := by
  simp [embedSucc]

/-- `embedSucc n σ` fixes `Fin.last n`. -/
@[simp]
theorem embedSucc_last (n : ℕ) (σ : Perm (Fin n)) :
    embedSucc n σ (Fin.last n) = Fin.last n := by
  simp [embedSucc]

/-- Action of `(embedSucc n σ)⁻¹` on `i.castSucc`. -/
@[simp]
theorem embedSucc_symm_castSucc (n : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    (embedSucc n σ)⁻¹ i.castSucc = (σ⁻¹ i).castSucc := by
  rw [← map_inv, embedSucc_castSucc]

/-- `(embedSucc n σ)⁻¹` fixes `Fin.last n`. -/
@[simp]
theorem embedSucc_symm_last (n : ℕ) (σ : Perm (Fin n)) :
    (embedSucc n σ)⁻¹ (Fin.last n) = Fin.last n := by
  rw [← map_inv, embedSucc_last]

/-- `embedSucc n` maps a transposition `Equiv.swap a b` to `Equiv.swap a.castSucc b.castSucc`. -/
@[simp]
theorem embedSucc_swap (n : ℕ) (a b : Fin n) :
    embedSucc n (_root_.Equiv.swap a b) = _root_.Equiv.swap a.castSucc b.castSucc := by
  ext j
  cases j using Fin.lastCases with
  | cast i =>
      rw [embedSucc_castSucc, _root_.Equiv.swap_apply_def, _root_.Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> simp_all [Fin.castSucc_inj]
  | last =>
      rw [embedSucc_last, _root_.Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]

/-- `embedSucc n` is injective for every `n : ℕ`. -/
theorem embedSucc_injective (n : ℕ) : Function.Injective (embedSucc n) := by
  intro σ τ h
  ext i
  exact Fin.val_eq_of_eq (by simpa [Fin.castSucc_inj] using DFunLike.congr_fun h i.castSucc)

/-- If `σ : Equiv.Perm (Fin (n + 1))` fixes `Fin.last n`, then `(σ i.castSucc).val < n` for all
`i : Fin n`. -/
theorem val_lt_of_apply_last_eq {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) : (σ i.castSucc).val < n := by
  have hne : σ i.castSucc ≠ Fin.last n := fun heq ↦
    Fin.castSucc_ne_last i (σ.injective (heq.trans h.symm))
  have hlt : (σ i.castSucc).val < n + 1 := (σ i.castSucc).isLt
  have hne_val : (σ i.castSucc).val ≠ n := fun hv ↦ hne (Fin.ext hv)
  omega

/-- Restricts a permutation `σ : Equiv.Perm (Fin (n + 1))` satisfying `σ (Fin.last n) = Fin.last n`
to a permutation of `Fin n`. -/
def restrictLast {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) : Perm (Fin n) where
  toFun i := ⟨(σ i.castSucc).val, val_lt_of_apply_last_eq σ h i⟩
  invFun i :=
    ⟨(σ.symm i.castSucc).val, val_lt_of_apply_last_eq σ.symm (σ.symm_apply_eq.mpr h.symm) i⟩
  left_inv i := by
    ext
    have hcast : ∀ (x : Fin (n + 1)) (hx : x.val < n),
        (⟨x.val, hx⟩ : Fin n).castSucc = x := fun _ _ ↦ Fin.ext rfl
    dsimp only
    rw [hcast, σ.symm_apply_apply, Fin.val_castSucc]
  right_inv i := by
    ext
    have hcast : ∀ (x : Fin (n + 1)) (hx : x.val < n),
        (⟨x.val, hx⟩ : Fin n).castSucc = x := fun _ _ ↦ Fin.ext rfl
    dsimp only
    rw [hcast, σ.apply_symm_apply, Fin.val_castSucc]

/-- Embedding the value `(restrictLast σ h i)` via `Fin.castSucc` equals `σ i.castSucc`. -/
@[simp]
theorem castSucc_restrictLast {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictLast σ h i).castSucc = σ i.castSucc := by
  rfl

/-- Underlying natural-number value of `restrictLast σ h i`. -/
@[simp]
theorem val_restrictLast {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictLast σ h i).val = (σ i.castSucc).val := by
  rw [← Fin.val_castSucc, castSucc_restrictLast]

/-- Re-embedding `restrictLast σ h` recovers `σ` whenever `σ (Fin.last n) = Fin.last n`. -/
@[simp]
theorem embedSucc_restrictLast {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) :
    embedSucc n (restrictLast σ h) = σ := by
  ext j
  cases j using Fin.lastCases with
  | cast i => rw [embedSucc_castSucc, castSucc_restrictLast]
  | last => simp [h]

/-- Embedding `(restrictLast σ h).symm i` via `Fin.castSucc` equals `σ.symm i.castSucc`. -/
@[simp]
theorem castSucc_restrictLast_symm {n : ℕ} (σ : Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    ((restrictLast σ h).symm i).castSucc = σ.symm i.castSucc := by
  change ((restrictLast σ h)⁻¹ i).castSucc = σ⁻¹ i.castSucc
  rw [← embedSucc_castSucc, map_inv, embedSucc_restrictLast]

/-- Restricting `embedSucc n σ` recovers `σ`. -/
@[simp]
theorem restrictLast_embedSucc {n : ℕ} (σ : Perm (Fin n)) :
    restrictLast (embedSucc n σ) (embedSucc_last n σ) = σ := by
  ext i
  rw [val_restrictLast, embedSucc_castSucc, Fin.val_castSucc]

/-- Restricting the identity permutation gives the identity permutation. -/
@[simp]
theorem restrictLast_one {n : ℕ} :
    restrictLast (1 : Perm (Fin (n + 1))) (_root_.Equiv.Perm.one_apply (Fin.last n)) = 1 := by
  ext i
  rw [val_restrictLast, _root_.Equiv.Perm.one_apply, Fin.val_castSucc]
  rfl

/-- Multiplicativity of `restrictLast` on permutations fixing `Fin.last n`. -/
theorem restrictLast_mul {n : ℕ} (σ τ : Perm (Fin (n + 1)))
    (hσ : σ (Fin.last n) = Fin.last n) (hτ : τ (Fin.last n) = Fin.last n) :
    restrictLast (σ * τ) (by rw [_root_.Equiv.Perm.mul_apply, hτ, hσ]) =
      restrictLast σ hσ * restrictLast τ hτ := by
  ext i
  rw [_root_.Equiv.Perm.mul_apply, val_restrictLast, _root_.Equiv.Perm.mul_apply,
    ← castSucc_restrictLast τ hτ i, val_restrictLast]

end PermEmbedding

section MantaciRakotondrajao

namespace Subexceedant

/-- The Mantaci–Rakotondrajao forward map sending a subexceedant function `f : Subexceedant n`
to a permutation in `Equiv.Perm (Fin n)` via recursive transposition composition. -/
noncomputable def toPerm : ∀ {n : ℕ}, Subexceedant n → Perm (Fin n)
  | 0, _ => 1
  | n + 1, f =>
      _root_.Equiv.swap (Fin.last n) (f.target (Fin.last n)) * embedSucc n (toPerm f.restrict)

/-- At `n = 0`, `f.toPerm` is the unique permutation `1 : Equiv.Perm (Fin 0)`. -/
@[simp]
theorem toPerm_zero (f : Subexceedant 0) : f.toPerm = 1 := by
  rfl

/-- Recursive step for `Subexceedant.toPerm` on `Subexceedant (n + 1)`. -/
theorem toPerm_succ {n : ℕ} (f : Subexceedant (n + 1)) :
    f.toPerm =
      _root_.Equiv.swap (Fin.last n) (f.target (Fin.last n)) * embedSucc n f.restrict.toPerm := by
  rfl

/-- Definitional pattern-matching equation for `Subexceedant.toPerm`. -/
theorem toPerm_def {n : ℕ} (f : Subexceedant n) :
    f.toPerm = match n, f with
      | 0, _ => 1
      | k + 1, g =>
          _root_.Equiv.swap (Fin.last k) (g.target (Fin.last k)) *
            embedSucc k g.restrict.toPerm := by
  cases n <;> rfl

/-- Action of `Subexceedant.toPerm` on `f.snoc k`. -/
@[simp]
theorem toPerm_snoc {n : ℕ} (f : Subexceedant n) (k : Fin (n + 1)) :
    (f.snoc k).toPerm = _root_.Equiv.swap (Fin.last n) k * embedSucc n f.toPerm := by
  rw [toPerm_succ, target_last, snoc_last, restrict_snoc]

/-- Evaluating `f.toPerm` at `Fin.last n` recovers `f.target (Fin.last n)`. -/
@[simp]
theorem toPerm_last {n : ℕ} (f : Subexceedant (n + 1)) :
    f.toPerm (Fin.last n) = f.target (Fin.last n) := by
  rw [toPerm_succ, _root_.Equiv.Perm.mul_apply, embedSucc_last, _root_.Equiv.swap_apply_left]

private theorem embedSucc_foldl_swap {n : ℕ} (l : List (Fin n)) (g : Fin n → Fin n) :
    embedSucc n (l.foldl (fun σ i ↦ _root_.Equiv.swap i (g i) * σ) 1) =
      l.foldl (fun σ i ↦ _root_.Equiv.swap i.castSucc (g i).castSucc * σ) 1 := by
  have hgen : ∀ (l : List (Fin n)) (acc : Perm (Fin n)),
      embedSucc n (l.foldl (fun σ i ↦ _root_.Equiv.swap i (g i) * σ) acc) =
        l.foldl (fun σ i ↦ _root_.Equiv.swap i.castSucc (g i).castSucc * σ) (embedSucc n acc) := by
    intro l
    induction l with
    | nil =>
        intro acc
        rfl
    | cons a t ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, map_mul, embedSucc_swap]
  simpa using hgen l 1

private theorem finRange_succ_eq_append (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  have hi1' : i < n + 1 := by simpa using hi1
  rw [List.getElem_finRange]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1') with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_map, List.getElem_finRange]
    rfl
  · rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
    exact Fin.ext (Fin.val_last i).symm

/-- Left-fold representation of `f.toPerm` over `List.finRange n`. -/
theorem toPerm_eq_list_foldl {n : ℕ} (f : Subexceedant n) :
    f.toPerm = (List.finRange n).foldl (fun σ i ↦ _root_.Equiv.swap i (f.target i) * σ) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [toPerm_succ, ih, embedSucc_foldl_swap, finRange_succ_eq_append]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      congr 1

private theorem foldl_mul_eq_foldr_mul {α M : Type*} [Monoid M]
    (l : List α) (g : α → M) (z : M) :
    l.foldl (fun σ i ↦ g i * σ) z = (l.foldr (fun i σ ↦ σ * g i) 1) * z := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (g a * z), mul_assoc]

/-- Right-fold representation of `f.toPerm` over `List.finRange n`. -/
theorem toPerm_eq_list_foldr {n : ℕ} (f : Subexceedant n) :
    f.toPerm = (List.finRange n).foldr (fun i σ ↦ σ * _root_.Equiv.swap i (f.target i)) 1 := by
  rw [toPerm_eq_list_foldl, foldl_mul_eq_foldr_mul, mul_one]

/-- Reversed right-fold representation of `f.toPerm` over `(List.finRange n).reverse`. -/
theorem toPerm_eq_reverse_foldr {n : ℕ} (f : Subexceedant n) :
    f.toPerm =
      (List.finRange n).reverse.foldr (fun i σ ↦ _root_.Equiv.swap i (f.target i) * σ) 1 := by
  rw [toPerm_eq_list_foldl, List.foldr_reverse]

private theorem foldl_swap_inv {α β : Type*} [DecidableEq β]
    (l : List α) (a b : α → β) (z : Perm β) :
    (l.foldl (fun σ i ↦ _root_.Equiv.swap (a i) (b i) * σ) z)⁻¹ =
      z⁻¹ * l.foldr (fun i σ ↦ _root_.Equiv.swap (a i) (b i) * σ) 1 := by
  induction l generalizing z with
  | nil => simp
  | cons x t ih =>
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (_root_.Equiv.swap (a x) (b x) * z), mul_inv_rev, _root_.Equiv.swap_inv, mul_assoc]

/-- Right-fold representation of the inverse permutation `f.toPerm⁻¹` over `List.finRange n`. -/
theorem inv_toPerm_eq_list_foldr {n : ℕ} (f : Subexceedant n) :
    f.toPerm⁻¹ = (List.finRange n).foldr (fun i σ ↦ _root_.Equiv.swap i (f.target i) * σ) 1 := by
  rw [toPerm_eq_list_foldl, foldl_swap_inv, inv_one, one_mul]

end Subexceedant

/-- Window-exchange evaluation formula for `Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ`:
`Fin.last n` becomes a fixed point, the preimage of `Fin.last n` receives `σ (Fin.last n)`, and
all other coordinates are unchanged. -/
theorem swap_last_mul_apply {n : ℕ} (σ : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ) x =
      if x = Fin.last n then Fin.last n
      else if σ x = Fin.last n then σ (Fin.last n)
      else σ x := by
  rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.swap_apply_def]
  by_cases hx : x = Fin.last n
  · subst hx
    by_cases h : σ (Fin.last n) = Fin.last n <;> simp [h]
  · have hne : σ x ≠ σ (Fin.last n) := σ.injective.ne hx
    simp [hx, hne]

/-- The window-exchanged permutation `Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ` fixes
`Fin.last n`. -/
@[simp]
theorem swap_last_mul_last {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ) (Fin.last n) = Fin.last n := by
  rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.swap_apply_right]

namespace Subexceedant

/-- The Mantaci–Rakotondrajao inverse map sending a permutation `σ : Equiv.Perm (Fin n)` to its
subexceedant code in `Subexceedant n`. -/
noncomputable def ofPerm : ∀ {n : ℕ}, Perm (Fin n) → Subexceedant n
  | 0, _ => fun i ↦ Fin.elim0 i
  | n + 1, σ =>
      let σ' :=
        restrictLast (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ) (swap_last_mul_last σ)
      (ofPerm σ').snoc (σ (Fin.last n))

/-- At `n = 0`, `Subexceedant.ofPerm σ` is the unique empty subexceedant function. -/
@[simp]
theorem ofPerm_zero (σ : Perm (Fin 0)) :
    ofPerm σ = fun i ↦ Fin.elim0 i := by
  rfl

/-- Recursive step for `Subexceedant.ofPerm` on `Equiv.Perm (Fin (n + 1))`. -/
theorem ofPerm_succ {n : ℕ} (σ : Perm (Fin (n + 1))) :
    ofPerm σ =
      (ofPerm (restrictLast (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ)
        (swap_last_mul_last σ))).snoc (σ (Fin.last n)) := by
  rfl

/-- The last coordinate of `Subexceedant.ofPerm σ` is `σ (Fin.last n)`. -/
@[simp]
theorem ofPerm_last {n : ℕ} (σ : Perm (Fin (n + 1))) :
    ofPerm σ (Fin.last n) = σ (Fin.last n) := by
  rw [ofPerm_succ, snoc_last]

/-- Action of `Subexceedant.ofPerm σ` on an embedded coordinate `i.castSucc`. -/
@[simp]
theorem ofPerm_castSucc {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin n) :
    ofPerm σ i.castSucc =
      ofPerm (restrictLast (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ)
        (swap_last_mul_last σ)) i := by
  rw [ofPerm_succ, snoc_castSucc]

/-- Restricting `Subexceedant.ofPerm σ` yields `Subexceedant.ofPerm` applied to the window-exchanged
restriction of `σ`. -/
@[simp]
theorem restrict_ofPerm {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (ofPerm σ).restrict =
      ofPerm (restrictLast (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ)
        (swap_last_mul_last σ)) := by
  rw [ofPerm_succ, restrict_snoc]

/-- Left inverse property: `Subexceedant.ofPerm f.toPerm = f` for all `f : Subexceedant n`. -/
@[simp]
theorem ofPerm_toPerm {n : ℕ} (f : Subexceedant n) : ofPerm f.toPerm = f := by
  induction n with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ n ih =>
      rw [ofPerm_succ]
      have hlast : f.toPerm (Fin.last n) = f (Fin.last n) := by
        rw [toPerm_last, target_last]
      have hprod :
          _root_.Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm =
            embedSucc n f.restrict.toPerm := by
        rw [hlast, ← target_last f, toPerm_succ, ← mul_assoc, _root_.Equiv.swap_mul_self, one_mul]
      have hrest :
          restrictLast (_root_.Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm)
              (swap_last_mul_last f.toPerm) =
            f.restrict.toPerm := by
        simp_rw [hprod, restrictLast_embedSucc]
      rw [hrest, ih f.restrict, hlast, snoc_restrict]

/-- Right inverse property: `(Subexceedant.ofPerm σ).toPerm = σ` for all
`σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem toPerm_ofPerm {n : ℕ} (σ : Perm (Fin n)) : (ofPerm σ).toPerm = σ := by
  induction n with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ n ih =>
      let σ' :=
        restrictLast (_root_.Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ) (swap_last_mul_last σ)
      rw [ofPerm_succ, toPerm_snoc, ih σ', embedSucc_restrictLast, ← mul_assoc,
        _root_.Equiv.swap_mul_self, one_mul]

end Subexceedant

/-- The canonical Mantaci–Rakotondrajao bijection between subexceedant functions `Subexceedant n`
and permutations `Equiv.Perm (Fin n)`. -/
noncomputable def subexceedantEquiv (n : ℕ) : Subexceedant n ≃ Perm (Fin n) where
  toFun := Subexceedant.toPerm
  invFun := Subexceedant.ofPerm
  left_inv := Subexceedant.ofPerm_toPerm
  right_inv := Subexceedant.toPerm_ofPerm

/-- Forward evaluation of `subexceedantEquiv`. -/
@[simp, grind =]
theorem subexceedantEquiv_apply {n : ℕ} (f : Subexceedant n) :
    subexceedantEquiv n f = f.toPerm := by
  rfl

/-- Inverse evaluation of `subexceedantEquiv`. -/
@[simp, grind =]
theorem subexceedantEquiv_symm_apply {n : ℕ} (σ : Perm (Fin n)) :
    (subexceedantEquiv n).symm σ = Subexceedant.ofPerm σ := by
  rfl

namespace Subexceedant

/-- Injectivity of `Subexceedant.toPerm`. -/
theorem toPerm_injective {n : ℕ} : Function.Injective (toPerm (n := n)) :=
  (subexceedantEquiv n).injective

/-- Surjectivity of `Subexceedant.toPerm`. -/
theorem toPerm_surjective {n : ℕ} : Function.Surjective (toPerm (n := n)) :=
  (subexceedantEquiv n).surjective

/-- Injectivity of `Subexceedant.ofPerm`. -/
theorem ofPerm_injective {n : ℕ} : Function.Injective (ofPerm (n := n)) :=
  (subexceedantEquiv n).symm.injective

/-- Surjectivity of `Subexceedant.ofPerm`. -/
theorem ofPerm_surjective {n : ℕ} : Function.Surjective (ofPerm (n := n)) :=
  (subexceedantEquiv n).symm.surjective

end Subexceedant

end MantaciRakotondrajao

section ExtremeCodesAndWitnesses

namespace Subexceedant

/-- The maximal subexceedant function `i ↦ Fin.last i.val` on `Fin n` (corresponding to
`i ↦ i + 1` in $1$-based indexing). -/
def idCode (n : ℕ) : Subexceedant n :=
  fun i ↦ Fin.last i.val

/-- Evaluation of `Subexceedant.idCode`. -/
@[simp]
theorem idCode_apply {n : ℕ} (i : Fin n) : idCode n i = Fin.last i.val := by
  rfl

/-- The maximal subexceedant code maps to the identity permutation. -/
@[simp]
theorem toPerm_idCode (n : ℕ) : (idCode n).toPerm = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrest : (idCode (n + 1)).restrict = idCode n := rfl
      have htarg : (idCode (n + 1)).target (Fin.last n) = Fin.last n := rfl
      rw [toPerm_succ, hrest, htarg, ih, _root_.Equiv.swap_self, map_one, mul_one]
      rfl

/-- The subexceedant code of the identity permutation is `Subexceedant.idCode n`. -/
@[simp]
theorem ofPerm_one (n : ℕ) : ofPerm (1 : Perm (Fin n)) = idCode n := by
  rw [← toPerm_idCode, ofPerm_toPerm]

/-- The minimal (all-zero) subexceedant function `i ↦ 0` on `Fin n` (corresponding to
`i ↦ 1` in $1$-based indexing). -/
def zeroCode (n : ℕ) : Subexceedant n :=
  fun _ ↦ 0

/-- Evaluation of `Subexceedant.zeroCode`. -/
@[simp]
theorem zeroCode_apply {n : ℕ} (i : Fin n) : zeroCode n i = 0 := by
  rfl

/-- The minimal subexceedant code maps to the cyclic shift `finRotate n`. -/
@[simp]
theorem toPerm_zeroCode (n : ℕ) : (zeroCode n).toPerm = finRotate n := by
  induction n with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ n ih =>
      have hrest : (zeroCode (n + 1)).restrict = zeroCode n := rfl
      have htarg : (zeroCode (n + 1)).target (Fin.last n) = 0 := rfl
      rw [toPerm_succ, hrest, htarg, ih]
      cases n with
      | zero =>
          ext i
          rw [Fin.eq_zero i]
          simp
      | succ m =>
          ext j
          cases j using Fin.lastCases with
          | last => simp
          | cast i =>
              cases i using Fin.lastCases with
              | last =>
                  rw [_root_.Equiv.Perm.mul_apply, embedSucc_castSucc, finRotate_last,
                    Fin.castSucc_zero, _root_.Equiv.swap_apply_right,
                    coe_finRotate_of_ne_last (Fin.castSucc_ne_last (Fin.last m))]
                  simp only [Fin.val_castSucc, Fin.val_last]
              | cast k =>
                  have hne_last :
                      (finRotate (m + 1) k.castSucc).castSucc ≠ Fin.last (m + 1) :=
                    Fin.castSucc_ne_last _
                  have hne_zero : (finRotate (m + 1) k.castSucc).castSucc ≠ 0 := by
                    rw [Fin.ne_iff_vne, Fin.val_castSucc,
                      coe_finRotate_of_ne_last (Fin.castSucc_ne_last k), Fin.val_zero]
                    omega
                  rw [_root_.Equiv.Perm.mul_apply, embedSucc_castSucc,
                    _root_.Equiv.swap_apply_of_ne_of_ne hne_last hne_zero, Fin.val_castSucc,
                    coe_finRotate_of_ne_last (Fin.castSucc_ne_last k),
                    coe_finRotate_of_ne_last (Fin.castSucc_ne_last k.castSucc)]
                  simp only [Fin.val_castSucc]

/-- The subexceedant code of `finRotate n` is `Subexceedant.zeroCode n`. -/
@[simp]
theorem ofPerm_finRotate (n : ℕ) : ofPerm (finRotate n) = zeroCode n := by
  rw [← toPerm_zeroCode, ofPerm_toPerm]

end Subexceedant

/-- Non-trivial $3$-cycle witness on `Fin 3`: the subexceedant code `(0, 0, 1)` (i.e., `(1, 1, 2)`
in $1$-based indexing) maps to the $3$-cycle sending `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`, and recovers
itself under `Subexceedant.ofPerm`. -/
theorem exists_subexceedant_toPerm_cycle_fin3 :
    ∃ f : Subexceedant 3,
      (∀ i : Fin 3, f.val1 i = ![1, 1, 2] i) ∧
      f.toPerm 0 = 2 ∧ f.toPerm 1 = 0 ∧ f.toPerm 2 = 1 ∧
      Subexceedant.ofPerm f.toPerm = f := by
  let f : Subexceedant 3 :=
    Subexceedant.ofVal1 ![1, 1, 2]
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
  refine ⟨f, Subexceedant.val1_ofVal1 _ _ _, ?_, ?_, ?_, Subexceedant.ofPerm_toPerm f⟩ <;>
    simp [f, Subexceedant.toPerm_eq_list_foldl, List.finRange_succ, Subexceedant.target,
      Subexceedant.ofVal1, _root_.Equiv.swap_apply_def]

/-- Non-trivial $4$-cycle witness on `Fin 4`: the subexceedant code `(0, 0, 1, 1)` (i.e.,
`(1, 1, 2, 2)` in $1$-based indexing) maps to the $4$-cycle sending `0 ↦ 2 ↦ 3 ↦ 1 ↦ 0`
(distinct from `1`), and recovers itself under `Subexceedant.ofPerm`. -/
theorem exists_subexceedant_toPerm_witness_fin4 :
    ∃ f : Subexceedant 4,
      (∀ i : Fin 4, f.val1 i = ![1, 1, 2, 2] i) ∧
      f.toPerm ≠ 1 ∧
      f.toPerm 0 = 2 ∧ f.toPerm 1 = 0 ∧ f.toPerm 2 = 3 ∧ f.toPerm 3 = 1 ∧
      Subexceedant.ofPerm f.toPerm = f := by
  let f : Subexceedant 4 :=
    Subexceedant.ofVal1 ![1, 1, 2, 2]
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
  have h0 : f.toPerm 0 = 2 := by
    simp [f, Subexceedant.toPerm_eq_list_foldl, List.finRange_succ, Subexceedant.target,
      Subexceedant.ofVal1, _root_.Equiv.swap_apply_def]
  refine ⟨f, Subexceedant.val1_ofVal1 _ _ _, ?_, h0, ?_, ?_, ?_, Subexceedant.ofPerm_toPerm f⟩
  · intro h
    have h0' := DFunLike.congr_fun h 0
    rw [h0] at h0'
    exact absurd h0' (by decide)
  · simp [f, Subexceedant.toPerm_eq_list_foldl, List.finRange_succ, Subexceedant.target,
      Subexceedant.ofVal1, _root_.Equiv.swap_apply_def]
  · simp [f, Subexceedant.toPerm_eq_list_foldl, List.finRange_succ, Subexceedant.target,
      Subexceedant.ofVal1, _root_.Equiv.swap_apply_def]
  · simp [f, Subexceedant.toPerm_eq_list_foldl, List.finRange_succ, Subexceedant.target,
      Subexceedant.ofVal1, _root_.Equiv.swap_apply_def]

/-- Explicit inverse evaluation on `Fin 4`: the order-reversing involution `Fin.revPerm` has
subexceedant code `(0, 1, 1, 0)` (i.e., `(1, 2, 2, 1)` in $1$-based indexing). -/
theorem subexceedant_ofPerm_revPerm_fin4 :
    (∀ i : Fin 4,
      (Subexceedant.ofPerm (Fin.revPerm : Perm (Fin 4)) i).val = ![0, 1, 1, 0] i) ∧
    (∀ i : Fin 4,
      (Subexceedant.ofPerm (Fin.revPerm : Perm (Fin 4))).val1 i = ![1, 2, 2, 1] i) := by
  let h : Subexceedant 4 :=
    Subexceedant.ofVal1 ![1, 2, 2, 1]
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
  have hrev : h.toPerm = Fin.revPerm := by
    ext i
    rw [Subexceedant.toPerm_eq_list_foldl]
    fin_cases i <;>
      simp [h, List.finRange_succ, Subexceedant.target, Subexceedant.ofVal1,
        _root_.Equiv.swap_apply_def, Fin.revPerm_apply]
  have hof : Subexceedant.ofPerm (Fin.revPerm : Perm (Fin 4)) = h := by
    rw [← hrev, Subexceedant.ofPerm_toPerm]
  rw [hof]
  refine ⟨fun i ↦ ?_, Subexceedant.val1_ofVal1 _ _ _⟩
  fin_cases i <;> rfl

example : Fintype.card (Subexceedant 4) = 24 := by
  rw [Subexceedant.card_eq]
  decide

example (f : Subexceedant 4) : (subexceedantEquiv 4).symm (subexceedantEquiv 4 f) = f := by
  simp

end ExtremeCodesAndWitnesses

end PaperLib.Equiv.Perm

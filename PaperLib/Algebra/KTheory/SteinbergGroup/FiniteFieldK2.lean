module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Steinberg Symbols, Bruhat Decomposition, and Vanishing of `K₂` of Finite Fields

Over any field `F`, this module develops the Weyl elements `w_{ij}(u)`, diagonal elements
`h_{ij}(u)`, and Steinberg symbols `{u, v} ∈ K₂(F)` inside `PaperLib.Algebra.KTheory.SteinbergGroup
F`, proves that
Steinberg symbols generate `PaperLib.Algebra.KTheory.AlgebraicK2 F` via a Bruhat decomposition of
`lowerIndexSubgroup n F`, and deduces Steinberg's theorem that `K₂(F)` is trivial for every finite
field `F` (Steinberg 1962; Milnor 1971, §§8–9, Corollary 9.9), all under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicKTheory.steinbergWeyl`, `PaperLib.AlgebraicKTheory.steinbergDiag`,
  `PaperLib.AlgebraicKTheory.steinbergSymbol`: Weyl elements `w_{ij}(u)`, diagonal elements
  `h_{ij}(u)`, and Steinberg symbols `{u, v} ∈ PaperLib.Algebra.KTheory.AlgebraicK2 F`.

## Main results

* `PaperLib.AlgebraicKTheory.closure_range_steinbergSymbol`: Steinberg symbols generate
  `PaperLib.Algebra.KTheory.AlgebraicK2 F` for every field `F`.
* `PaperLib.AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field_proof`: Steinberg's vanishing
  theorem that `PaperLib.Algebra.KTheory.AlgebraicK2 F` is a subsingleton for every finite field
  `F`.

## References

* R. Steinberg, *Générateurs, relations et revêtements de groupes algébriques*, Colloque sur la
  Théorie des Groupes Algébriques (Bruxelles, 1962), 113–127.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press, 1971, §§8–9, Corollary 9.9.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (CC BY 4.0). -/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open TauCeti
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen gen_mul_gen gen_zero gen_inv commute_gen
  commutatorElement_gen gen_congr)
open scoped commutatorElement

universe u

namespace PaperLib.AlgebraicKTheory

/-! ## Step 1: Weyl elements `w_{ij}(u)` and diagonal elements `h_{ij}(u)` -/
section WeylAndDiag

variable {F : Type u} [Field F]

/-- The Weyl element `w_{ij}(u) = x_{ij}(u) x_{ji}(-u⁻¹) x_{ij}(u)` in
`PaperLib.Algebra.KTheory.SteinbergGroup F`
for distinct indices `i ≠ j : ℕ` and a unit `u : Fˣ`. -/
def steinbergWeyl {i j : ℕ} (hij : i ≠ j) (u : Fˣ) : SteinbergGroup F :=
  gen hij (u : F) * gen hij.symm (-(u : F)⁻¹) * gen hij (u : F)

/-- Explicit formula for `steinbergWeyl`. -/
theorem steinbergWeyl_def {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    steinbergWeyl hij u = gen hij (u : F) * gen hij.symm (-(u : F)⁻¹) * gen hij (u : F) := (rfl)

/-- The diagonal element `h_{ij}(u) = w_{ij}(u) w_{ij}(-1)` in
`PaperLib.Algebra.KTheory.SteinbergGroup F` for
distinct indices `i ≠ j : ℕ` and a unit `u : Fˣ`. -/
def steinbergDiag {i j : ℕ} (hij : i ≠ j) (u : Fˣ) : SteinbergGroup F :=
  steinbergWeyl hij u * steinbergWeyl hij (-1)

/-- Explicit formula for `steinbergDiag`. -/
theorem steinbergDiag_def {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    steinbergDiag hij u = steinbergWeyl hij u * steinbergWeyl hij (-1) := (rfl)

private lemma conj_by_mul {G : Type*} [Group G] (a b x : G) :
    (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
private lemma conj_mul {G : Type*} [Group G] (g a b : G) :
    g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
private lemma conj_inv {G : Type*} [Group G] (g a : G) : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
private lemma conj_commutatorElement {G : Type*} [Group G] (g a b : G) :
    g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by simp only [commutatorElement_def]; group
private lemma conj_of_commute {G : Type*} [Group G] {a x : G} (h : Commute a x) : a * x * a⁻¹ = x :=
  by rw [h.eq, mul_inv_cancel_right]
private lemma gen_conj_gen_left {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : F) :
    gen hij r * gen hjk s * (gen hij r)⁻¹ = gen hik (r * s) * gen hjk s := by
  rw [show gen hij r * gen hjk s * (gen hij r)⁻¹ = ⁅gen hij r, gen hjk s⁆ * gen hjk s by
    rw [commutatorElement_def]; group, commutatorElement_gen hij hjk hik r s]
private lemma gen_conj_gen_right {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : F) :
    gen hjk s * gen hij r * (gen hjk s)⁻¹ = gen hik (-(r * s)) * gen hij r := by
  rw [show gen hjk s * gen hij r * (gen hjk s)⁻¹ = ⁅gen hij r, gen hjk s⁆⁻¹ * gen hij r by
    rw [← commutatorElement_inv, commutatorElement_def]; group,
    commutatorElement_gen hij hjk hik r s, gen_inv]
private lemma weyl_inv {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    (steinbergWeyl hij u)⁻¹ = steinbergWeyl hij (-u) := by
  rw [steinbergWeyl_def, steinbergWeyl_def]
  simp only [mul_inv_rev, gen_inv, Units.val_neg, inv_neg, neg_neg, mul_assoc]
private lemma weyl_congr {i j i' j' : ℕ} (hi : i = i') (hj : j = j') (hij : i ≠ j) (hi'j' : i' ≠ j')
    {u v : Fˣ} (huv : u = v) : steinbergWeyl hij u = steinbergWeyl hi'j' v := by
  subst hi; subst hj; subst huv; rfl
private lemma weyl_conj_gen_ik {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hik r * (steinbergWeyl hij u)⁻¹ = gen hjk (-(u : F)⁻¹ * r) := by
  rw [steinbergWeyl_def, conj_by_mul, conj_by_mul]
  have h1 := commute_gen hij hik hij.symm hik (u : F) r
  rw [conj_of_commute h1, gen_conj_gen_left hij.symm hik hjk (-(u : F)⁻¹) r, conj_mul,
    conj_of_commute h1, gen_conj_gen_left hij hjk hik (u : F) (-(u : F)⁻¹ * r),
    show (u : F) * (-(u : F)⁻¹ * r) = -r by have := u.ne_zero; field_simp [this],
    mul_assoc, (commute_gen hjk hik hik.symm hjk (-(u : F)⁻¹ * r) r).eq, ← mul_assoc,
    gen_mul_gen, neg_add_cancel, gen_zero, one_mul]
private lemma weyl_conj_gen_jk {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hjk r * (steinbergWeyl hij u)⁻¹ = gen hik ((u : F) * r) := by
  rw [steinbergWeyl_def, conj_by_mul, conj_by_mul, gen_conj_gen_left hij hjk hik (u : F) r,
    conj_mul (gen hij.symm _), conj_of_commute (commute_gen hij.symm hjk hij hjk (-(u : F)⁻¹) r),
    gen_conj_gen_left hij.symm hik hjk (-(u : F)⁻¹) ((u : F) * r),
    show -(u : F)⁻¹ * ((u : F) * r) = -r by have := u.ne_zero; field_simp [this],
    show gen hjk (-r) * gen hik ((u : F) * r) * gen hjk r = gen hik ((u : F) * r) by
      rw [mul_assoc, (commute_gen hik hjk hjk.symm hik ((u : F) * r) r).eq, ← mul_assoc,
        gen_mul_gen, neg_add_cancel, gen_zero, one_mul]]
  exact conj_of_commute (commute_gen hij hik hij.symm hik (u : F) ((u : F) * r))
private lemma weyl_conj_gen_ki {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hki r * (steinbergWeyl hij u)⁻¹ = gen hkj (-(r * (u : F))) := by
  rw [steinbergWeyl_def, conj_by_mul, conj_by_mul, gen_conj_gen_right hki hij hkj r (u : F),
    conj_mul (gen hij.symm _),
    conj_of_commute (commute_gen hij.symm hki hki.symm hij.symm (-(u : F)⁻¹) r),
    gen_conj_gen_right hkj hij.symm hki (-(r * (u : F))) (-(u : F)⁻¹),
    show -(-(r * (u : F)) * -(u : F)⁻¹) = -r by have := u.ne_zero; field_simp [this],
    show gen hki (-r) * gen hkj (-(r * (u : F))) * gen hki r = gen hkj (-(r * (u : F))) by
      rw [mul_assoc, (commute_gen hkj hki hkj.symm hki (-(r * (u : F))) r).eq, ← mul_assoc,
        gen_mul_gen, neg_add_cancel, gen_zero, one_mul]]
  exact conj_of_commute (commute_gen hij hkj hkj.symm hij (u : F) (-(r * (u : F))))
private lemma weyl_conj_gen_kj {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hkj r * (steinbergWeyl hij u)⁻¹ = gen hki (r * (u : F)⁻¹) := by
  rw [steinbergWeyl_def, conj_by_mul, conj_by_mul]
  have h1 := commute_gen hij hkj hkj.symm hij (u : F) r
  rw [conj_of_commute h1, gen_conj_gen_right hkj hij.symm hki r (-(u : F)⁻¹), conj_mul,
    conj_of_commute h1, gen_conj_gen_right hki hij hkj (-(r * -(u : F)⁻¹)) (u : F),
    show -(r * -(u : F)⁻¹) = r * (u : F)⁻¹ by ring,
    show -(r * (u : F)⁻¹ * (u : F)) = -r by have := u.ne_zero; field_simp [this],
    mul_assoc, (commute_gen hki hkj hki.symm hkj (r * (u : F)⁻¹) r).eq, ← mul_assoc,
    gen_mul_gen, neg_add_cancel, gen_zero, one_mul]
private lemma commute_weyl_gen {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (u : Fˣ) (r : F) :
    Commute (steinbergWeyl hij u) (gen hkl r) := by
  rw [steinbergWeyl_def]
  exact ((commute_gen hij hkl hjk hil (u : F) r).mul_left
    (commute_gen hij.symm hkl hik hjl (-(u : F)⁻¹) r)).mul_left
    (commute_gen hij hkl hjk hil (u : F) r)
private lemma weyl_conj_gen_ij {i j : ℕ} (hij : i ≠ j) (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hij r * (steinbergWeyl hij u)⁻¹ =
      gen hij.symm (-(u : F)⁻¹ * r * (u : F)⁻¹) := by
  let k := max i j + 1; have hik : i ≠ k := (by omega); have hjk : j ≠ k := by omega
  rw [show gen hij r = ⁅gen hik r, gen hjk.symm (1 : F)⁆ by
      rw [commutatorElement_gen hik hjk.symm hij r 1, mul_one],
    conj_commutatorElement, weyl_conj_gen_ik hij hik hjk u r,
    weyl_conj_gen_kj hij hik.symm hjk.symm u 1, commutatorElement_gen hjk hik.symm hij.symm,
    one_mul]
private lemma weyl_conj_gen_ji {i j : ℕ} (hij : i ≠ j) (u : Fˣ) (r : F) :
    steinbergWeyl hij u * gen hij.symm r * (steinbergWeyl hij u)⁻¹ =
      gen hij (-((u : F) * r * (u : F))) := by
  let k := max i j + 1; have hik : i ≠ k := (by omega); have hjk : j ≠ k := by omega
  rw [show gen hij.symm r = ⁅gen hjk r, gen hik.symm (1 : F)⁆ by
      rw [commutatorElement_gen hjk hik.symm hij.symm r 1, mul_one],
    conj_commutatorElement, weyl_conj_gen_jk hij hik hjk u r,
    weyl_conj_gen_ki hij hik.symm hjk.symm u 1, commutatorElement_gen hik hjk.symm hij]
  congr 1; ring
private lemma weyl_symm {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    steinbergWeyl hij.symm (-u⁻¹) = steinbergWeyl hij u := by
  symm
  rw [show steinbergWeyl hij u =
    steinbergWeyl hij u * (gen hij (u : F) * gen hij.symm (-(u : F)⁻¹) *
      gen hij (u : F)) * (steinbergWeyl hij u)⁻¹ by rw [← steinbergWeyl_def]; group,
    conj_mul, conj_mul, weyl_conj_gen_ij, weyl_conj_gen_ji, steinbergWeyl_def,
    show -(u : F)⁻¹ * (u : F) * (u : F)⁻¹ = ((-u⁻¹ : Fˣ) : F) by simp,
    show -((u : F) * -(u : F)⁻¹ * (u : F)) = -((-u⁻¹ : Fˣ) : F)⁻¹ by simp]
private lemma weyl_conj_weyl_same {i j : ℕ} (hij : i ≠ j) (u v : Fˣ) :
    steinbergWeyl hij u * steinbergWeyl hij v * (steinbergWeyl hij u)⁻¹ =
      steinbergWeyl hij (u * v⁻¹ * u) := by
  have hu := u.ne_zero; have hv := v.ne_zero
  rw [steinbergWeyl_def hij v, conj_mul, conj_mul, weyl_conj_gen_ij, weyl_conj_gen_ji,
    ← weyl_symm hij (u * v⁻¹ * u), steinbergWeyl_def,
    show -(u : F)⁻¹ * (v : F) * (u : F)⁻¹ = ((-(u * v⁻¹ * u)⁻¹ : Fˣ) : F) by
      simp; field_simp [hu, hv],
    show -((u : F) * -(v : F)⁻¹ * (u : F)) = -((-(u * v⁻¹ * u)⁻¹ : Fˣ) : F)⁻¹ by simp]
private lemma diag_one {i j : ℕ} (hij : i ≠ j) : steinbergDiag hij (1 : Fˣ) = 1 := by
  rw [steinbergDiag_def, ← weyl_inv, mul_inv_cancel]
private lemma diag_symm {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    steinbergDiag hij.symm u = (steinbergDiag hij u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h3 : steinbergWeyl hij 1 * steinbergWeyl hij u * steinbergWeyl hij (-1) =
      steinbergWeyl hij u⁻¹ := by
    simpa only [weyl_inv, one_mul, mul_one] using weyl_conj_weyl_same hij (1 : Fˣ) u
  rw [steinbergDiag_def, steinbergDiag_def,
    show steinbergWeyl hij.symm u = steinbergWeyl hij (-u⁻¹) by simpa using weyl_symm hij (-u⁻¹),
    show steinbergWeyl hij.symm (-1 : Fˣ) = steinbergWeyl hij 1 by
      simpa only [inv_one] using weyl_symm hij (1 : Fˣ),
    show steinbergWeyl hij (-u⁻¹) * steinbergWeyl hij 1 * (steinbergWeyl hij u *
      steinbergWeyl hij (-1)) = steinbergWeyl hij (-u⁻¹) * (steinbergWeyl hij 1 *
      steinbergWeyl hij u * steinbergWeyl hij (-1)) by group, h3, ← weyl_inv, inv_mul_cancel]
private lemma diag_conj_gen_ik {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Fˣ) (r : F) :
    steinbergDiag hij u * gen hik r * (steinbergDiag hij u)⁻¹ = gen hik ((u : F) * r) := by
  rw [steinbergDiag_def, conj_by_mul, weyl_conj_gen_ik hij hik hjk (-1) r,
    weyl_conj_gen_jk hij hik hjk u]; congr 1; simp
private lemma diag_conj_gen_ki {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Fˣ) (r : F) :
    steinbergDiag hij u * gen hki r * (steinbergDiag hij u)⁻¹ = gen hki (r * (u : F)⁻¹) := by
  rw [steinbergDiag_def, conj_by_mul, weyl_conj_gen_ki hij hki hkj (-1) r,
    weyl_conj_gen_kj hij hki hkj u]; congr 1; simp
private lemma diag_conj_weyl_ik {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : Fˣ) :
    steinbergDiag hij u * steinbergWeyl hik v * (steinbergDiag hij u)⁻¹ =
      steinbergWeyl hik (u * v) := by
  rw [steinbergWeyl_def hik v, conj_mul, conj_mul, diag_conj_gen_ik hij hik hjk u,
    diag_conj_gen_ki hij hik.symm hjk.symm u, steinbergWeyl_def]
  simp only [Units.val_mul, mul_inv_rev]; congr 2; ring_nf
private lemma commutator_diag_ik {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : Fˣ) :
    ⁅steinbergDiag hij u, steinbergDiag hik v⁆ =
      steinbergDiag hik (u * v) * (steinbergDiag hik u)⁻¹ * (steinbergDiag hik v)⁻¹ := by
  rw [commutatorElement_def]; congr 1
  rw [steinbergDiag_def hik v, conj_mul, diag_conj_weyl_ik hij hik hjk u v,
    diag_conj_weyl_ik hij hik hjk u (-1), mul_neg, mul_one, steinbergDiag_def, steinbergDiag_def,
    mul_inv_rev, weyl_inv, weyl_inv, neg_neg, show steinbergWeyl hik (u * v) *
      steinbergWeyl hik (-1) * (steinbergWeyl hik 1 * steinbergWeyl hik (-u)) =
      steinbergWeyl hik (u * v) * ((steinbergWeyl hik 1)⁻¹ * steinbergWeyl hik 1) *
      steinbergWeyl hik (-u) by rw [weyl_inv]; group, inv_mul_cancel, mul_one]
private lemma weyl_neg_one_conj_diag_ik {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Fˣ) :
    steinbergWeyl hij (-1) * steinbergDiag hik u * (steinbergWeyl hij (-1))⁻¹ =
      steinbergDiag hjk u := by
  have hw (a : Fˣ) : steinbergWeyl hij (-1) * steinbergWeyl hik a * (steinbergWeyl hij (-1))⁻¹ =
      steinbergWeyl hjk a := by
    rw [steinbergWeyl_def hik a, conj_mul, conj_mul, weyl_conj_gen_ik hij hik hjk (-1),
      weyl_conj_gen_ki hij hik.symm hjk.symm (-1), steinbergWeyl_def]; simp
  rw [steinbergDiag_def, steinbergDiag_def, conj_mul, hw u, hw (-1)]
private lemma weyl_neg_one_conj_diag_ki {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Fˣ) :
    steinbergWeyl hij (-1) * steinbergDiag hki u * (steinbergWeyl hij (-1))⁻¹ =
      steinbergDiag hkj u := by
  have hw (a : Fˣ) : steinbergWeyl hij (-1) * steinbergWeyl hki a * (steinbergWeyl hij (-1))⁻¹ =
      steinbergWeyl hkj a := by
    rw [steinbergWeyl_def hki a, conj_mul, conj_mul, weyl_conj_gen_ki hij hki hkj (-1),
      weyl_conj_gen_ik hij hki.symm hkj.symm (-1), steinbergWeyl_def]; simp
  rw [steinbergDiag_def, steinbergDiag_def, conj_mul, hw u, hw (-1)]

/-! ### Monomial matrices and `toStableGL` on `w_{ij}(u)` and `h_{ij}(u)` -/

private def monomialMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    Matrix (Fin n) (Fin n) F := Matrix.of fun p q ↦ if p = σ q then (d q : F) else 0
private lemma monomialMatrix_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n → Fˣ) :
    monomialMatrix σ₁ d₁ * monomialMatrix σ₂ d₂ =
      monomialMatrix (σ₁ * σ₂) (fun q ↦ d₁ (σ₂ q) * d₂ q) := by
  ext p q
  simp only [Matrix.mul_apply, monomialMatrix, Matrix.of_apply, Equiv.Perm.mul_apply, Units.val_mul]
  rw [Finset.sum_eq_single (σ₂ q)]
  · by_cases hp : p = σ₁ (σ₂ q) <;> simp [hp]
  · intro r _ hr; simp [hr]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
private lemma monomialMatrix_one {n : ℕ} :
    monomialMatrix (1 : Equiv.Perm (Fin n)) (fun _ ↦ (1 : Fˣ)) =
      (1 : Matrix (Fin n) (Fin n) F) := by
  ext p q; by_cases h : p = q <;> simp [monomialMatrix, Matrix.one_apply, h]
private def monomialUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) : GL (Fin n) F where
  val := monomialMatrix σ d
  inv := monomialMatrix σ⁻¹ (fun q ↦ (d (σ⁻¹ q))⁻¹)
  val_inv := by rw [monomialMatrix_mul, mul_inv_cancel]; convert monomialMatrix_one (n := n) using 1
                congr 1; funext q; simp
  inv_val := by rw [monomialMatrix_mul, inv_mul_cancel]; convert monomialMatrix_one (n := n) using 1
                congr 1; funext q; simp
private lemma monomialUnit_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n → Fˣ) :
    monomialUnit σ₁ d₁ * monomialUnit σ₂ d₂ =
      monomialUnit (σ₁ * σ₂) (fun q ↦ d₁ (σ₂ q) * d₂ q) := Units.ext (monomialMatrix_mul ..)
private lemma monomialUnit_one {n : ℕ} :
    monomialUnit (1 : Equiv.Perm (Fin n)) (fun _ ↦ (1 : Fˣ)) = (1 : GL (Fin n) F) :=
  Units.ext monomialMatrix_one
private lemma monomialUnit_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    (monomialUnit σ d)⁻¹ = monomialUnit σ⁻¹ (fun q ↦ (d (σ⁻¹ q))⁻¹) := Units.ext rfl
private lemma monomialUnit_eq_iff {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} {d₁ d₂ : Fin n → Fˣ}
    (h : monomialUnit σ₁ d₁ = monomialUnit σ₂ d₂) : σ₁ = σ₂ ∧ d₁ = d₂ := by
  have hmat : monomialMatrix σ₁ d₁ = monomialMatrix σ₂ d₂ := congrArg Units.val h
  have hpair (q : Fin n) : σ₁ q = σ₂ q ∧ d₁ q = d₂ q := by
    have hq := congr_fun (congr_fun hmat (σ₁ q)) q
    simp only [monomialMatrix, Matrix.of_apply, ↓reduceIte] at hq
    split_ifs at hq with heq; · exact ⟨heq, Units.ext hq⟩
    exact False.elim ((d₁ q).ne_zero hq)
  exact ⟨Equiv.ext fun q ↦ (hpair q).1, funext fun q ↦ (hpair q).2⟩
private def weylDiagVec {n : ℕ} (i j : Fin n) (u : Fˣ) : Fin n → Fˣ :=
  fun q ↦ if q = j then u else if q = i then -u⁻¹ else 1
private lemma toStableGL_weyl {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (u : Fˣ) :
    SteinbergGroup.toStableGL F (steinbergWeyl hij u) =
      StableGeneralLinearGroup.of F n
        (monomialUnit (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨j, hj⟩) (weylDiagVec ⟨i, hi⟩ ⟨j, hj⟩ u)) := by
  set i' : Fin n := ⟨i, hi⟩; set j' : Fin n := ⟨j, hj⟩
  have hij' : i' ≠ j' := Fin.ne_of_val_ne hij; have hu := u.ne_zero
  rw [steinbergWeyl_def, map_mul, map_mul, SteinbergGroup.toStableGL_gen_of_lt hi hj hij,
    SteinbergGroup.toStableGL_gen_of_lt hj hi hij.symm, ← map_mul, ← map_mul]
  congr 1; apply Units.ext
  have hexpand : ((transvectionUnit hij' (u : F) * transvectionUnit hij'.symm (-(u : F)⁻¹) *
        transvectionUnit hij' (u : F) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (1 : Matrix (Fin n) (Fin n) F) + Matrix.single i' i' (-1) + Matrix.single j' j' (-1) +
        Matrix.single i' j' (u : F) + Matrix.single j' i' (-(u : F)⁻¹) := by
    simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, one_mul,
      mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij'.symm,
      add_zero]
    rw [show (u : F) * -(u : F)⁻¹ = -1 by field_simp [hu],
      show -(u : F)⁻¹ * (u : F) = -1 by field_simp [hu]]
    ext p q; simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]; split_ifs <;> ring
  rw [hexpand]; ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, monomialUnit,
    monomialMatrix, Matrix.of_apply, weylDiagVec]
  rcases eq_or_ne q i' with rfl | hqi
  · rw [Equiv.swap_apply_left]; by_cases hpi : p = i'; · subst hpi; simp [hij', hij'.symm]
    by_cases hpj : p = j'; · subst hpj; simp [hij', hij'.symm]
    simp [hpi, hpj, Ne.symm hpi, Ne.symm hpj]
  · rcases eq_or_ne q j' with rfl | hqj
    · rw [Equiv.swap_apply_right]; by_cases hpi : p = i'; · subst hpi; simp [hij', hij'.symm]
      by_cases hpj : p = j'; · subst hpj; simp [hij', hij'.symm]
      simp [hpi, hpj, Ne.symm hpi, Ne.symm hpj]
    · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]; by_cases hpq : p = q
      · subst hpq; simp [hqi, hqj, hqi.symm, hqj.symm]
      · simp [hpq, hqi.symm, hqj.symm]
private def diagVec {n : ℕ} (i j : Fin n) (u : Fˣ) : Fin n → Fˣ :=
  fun q ↦ if q = i then u else if q = j then u⁻¹ else 1
private lemma toStableGL_diag {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (u : Fˣ) :
    SteinbergGroup.toStableGL F (steinbergDiag hij u) =
      StableGeneralLinearGroup.of F n (monomialUnit 1 (diagVec ⟨i, hi⟩ ⟨j, hj⟩ u)) := by
  let i' : Fin n := ⟨i, hi⟩; let j' : Fin n := ⟨j, hj⟩; have hij' : i' ≠ j' := Fin.ne_of_val_ne hij
  rw [steinbergDiag_def, map_mul, toStableGL_weyl hi hj hij u, toStableGL_weyl hi hj hij (-1),
    ← map_mul, monomialUnit_mul, Equiv.swap_mul_self]
  congr 2; funext q
  change weylDiagVec i' j' u (Equiv.swap i' j' q) * weylDiagVec i' j' (-1) q = diagVec i' j' u q
  simp only [weylDiagVec, diagVec]
  rcases eq_or_ne q i' with rfl | hqi; · simp [hij', Equiv.swap_apply_left]
  rcases eq_or_ne q j' with rfl | hqj; · simp [hij', hij'.symm, Equiv.swap_apply_right]
  simp [hqi, hqj, Equiv.swap_apply_of_ne_of_ne hqi hqj]
private lemma commute_toStableGL_diag {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) (u v : Fˣ) :
    Commute (SteinbergGroup.toStableGL F (steinbergDiag hij u))
      (SteinbergGroup.toStableGL F (steinbergDiag hkl v)) := by
  let n := max (max i j) (max k l) + 1
  rw [toStableGL_diag (n := n) (by omega) (by omega) hij u,
    toStableGL_diag (n := n) (by omega) (by omega) hkl v]
  exact (show Commute (monomialUnit (1 : Equiv.Perm (Fin n)) (diagVec ⟨i, by omega⟩ ⟨j,
    by omega⟩ u))
      (monomialUnit (1 : Equiv.Perm (Fin n)) (diagVec ⟨k, by omega⟩ ⟨l, by omega⟩ v)) by
    rw [Commute, SemiconjBy, monomialUnit_mul, monomialUnit_mul]
    congr 1; funext q; simp [mul_comm]).map _

end WeylAndDiag

/-! ## Step 2: Steinberg symbols and their algebraic identities -/
section SteinbergSymbol

variable {F : Type u} [Field F]

private lemma commutator_diag_mem_ker {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) (u v : Fˣ) :
    ⁅steinbergDiag hij u, steinbergDiag hkl v⁆ ∈ (SteinbergGroup.toStableGL F).ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (commute_toStableGL_diag hij hkl u v)

/-- The **Steinberg symbol** `{u, v} = [h_{01}(u), h_{02}(v)] ∈
PaperLib.Algebra.KTheory.AlgebraicK2 F` associated
to two units `u, v : Fˣ` of a field `F`. -/
def steinbergSymbol (u v : Fˣ) : AlgebraicK2 F :=
  ⟨⁅steinbergDiag (show (0 : ℕ) ≠ 1 by decide) u, steinbergDiag (show (0 : ℕ) ≠ 2 by decide) v⁆,
    commutator_diag_mem_ker _ _ u v⟩

/-- Explicit underlying Steinberg-group formula for `steinbergSymbol`. -/
theorem steinbergSymbol_val (u v : Fˣ) :
    (steinbergSymbol u v).val =
      ⁅steinbergDiag (show (0 : ℕ) ≠ 1 by decide) u,
        steinbergDiag (show (0 : ℕ) ≠ 2 by decide) v⁆ := (rfl)

private lemma steinbergSymbol_val_mem_center (u v : Fˣ) :
    (steinbergSymbol u v).val ∈ Subgroup.center (SteinbergGroup F) :=
  SteinbergGroup.ker_toStableGL_eq_center F ▸ (steinbergSymbol u v).property
private def symVal {i k : ℕ} (hik : i ≠ k) (u v : Fˣ) : SteinbergGroup F :=
  steinbergDiag hik (u * v) * (steinbergDiag hik u)⁻¹ * (steinbergDiag hik v)⁻¹
private lemma symVal_mem_center {i k : ℕ} (hik : i ≠ k) (u v : Fˣ) :
    symVal hik u v ∈ Subgroup.center (SteinbergGroup F) := by
  let j := max i k + 1
  rw [show symVal hik u v = ⁅steinbergDiag (show i ≠ j by omega) u, steinbergDiag hik v⁆ from
      (commutator_diag_ik (by omega) hik (by omega) u v).symm,
    ← SteinbergGroup.ker_toStableGL_eq_center]
  exact commutator_diag_mem_ker _ hik u v
private lemma symVal_eq_left {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Fˣ) :
    symVal hik u v = symVal hjk u v := by
  have hc := Subgroup.mem_center_iff.mp (symVal_mem_center hik u v) (steinbergWeyl hij (-1))
  rw [← show steinbergWeyl hij (-1) * symVal hik u v * (steinbergWeyl hij (-1))⁻¹ = symVal hik u v
    by rw [hc, mul_inv_cancel_right]]
  simp only [symVal, conj_mul, conj_inv, weyl_neg_one_conj_diag_ik hij hik hjk]
private lemma symVal_eq_right {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u v : Fˣ) :
    symVal hki u v = symVal hkj u v := by
  have hc := Subgroup.mem_center_iff.mp (symVal_mem_center hki u v) (steinbergWeyl hij (-1))
  rw [← show steinbergWeyl hij (-1) * symVal hki u v * (steinbergWeyl hij (-1))⁻¹ = symVal hki u v
    by rw [hc, mul_inv_cancel_right]]
  simp only [symVal, conj_mul, conj_inv, weyl_neg_one_conj_diag_ki hij hki hkj]
private lemma steinbergSymbol_val_eq_symVal {i k : ℕ} (hik : i ≠ k) (u v : Fˣ) :
    (steinbergSymbol u v).val = symVal hik u v := by
  rw [steinbergSymbol_val, commutator_diag_ik (show (0 : ℕ) ≠ 1 by decide)
    (show (0 : ℕ) ≠ 2 by decide) (show (1 : ℕ) ≠ 2 by decide)]
  let m := max (max 0 2) (max i k) + 1; let l := m + 1
  calc symVal (show (0 : ℕ) ≠ 2 by decide) u v
      = symVal (show 0 ≠ m by omega) u v := symVal_eq_right (by omega) _ _ u v
    _ = symVal (show l ≠ m by omega) u v := symVal_eq_left (by omega) _ _ u v
    _ = symVal (show i ≠ m by omega) u v := (symVal_eq_left (by omega) _ _ u v).symm
    _ = symVal hik u v := (symVal_eq_right (by omega) hik _ u v).symm
private lemma commutator_diag_eq_steinbergSymbol {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (u v : Fˣ) :
    ⁅steinbergDiag hij u, steinbergDiag hik v⁆ = (steinbergSymbol u v).val := by
  rw [commutator_diag_ik hij hik hjk u v, steinbergSymbol_val_eq_symVal hik u v]; rfl
private lemma diag_mul_eq_symbol {i j : ℕ} (hij : i ≠ j) (u v : Fˣ) :
    steinbergDiag hij (u * v) =
      (steinbergSymbol u v).val * steinbergDiag hij v * steinbergDiag hij u := by
  have h := steinbergSymbol_val_eq_symVal hij u v; simp only [symVal] at h; rw [h]; group
private lemma commutator_mul_right_of_center {G : Type*} [Group G] {a b c z : G}
    (hz : z ∈ Subgroup.center G) (hcc : ⁅a, c⁆ ∈ Subgroup.center G) :
    ⁅a, z * b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have hdrop : ⁅a, z * (b * c)⁆ = ⁅a, b * c⁆ := by
    simp only [commutatorElement_def]
    rw [show a * (z * (b * c)) = (a * z) * (b * c) by group, Subgroup.mem_center_iff.mp hz a,
      show z * a * (b * c) * a⁻¹ * (z * (b * c))⁻¹ =
        (z * (a * (b * c) * a⁻¹ * (b * c)⁻¹)) * z⁻¹ by group,
      ← Subgroup.mem_center_iff.mp hz, mul_inv_cancel_right]
  rw [mul_assoc, hdrop, show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by
    simp only [commutatorElement_def]; group, Subgroup.mem_center_iff.mp hcc b,
      mul_inv_cancel_right]

/-- `steinbergSymbol` is multiplicative in its second argument. -/
theorem steinbergSymbol_mul_right (u v₁ v₂ : Fˣ) :
    steinbergSymbol u (v₁ * v₂) = steinbergSymbol u v₁ * steinbergSymbol u v₂ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, steinbergSymbol_val, diag_mul_eq_symbol (show (0 : ℕ) ≠ 2 by decide) v₁ v₂,
    commutator_mul_right_of_center (steinbergSymbol_val_mem_center v₁ v₂)
      (steinbergSymbol_val_mem_center u v₁), ← steinbergSymbol_val, ← steinbergSymbol_val]
  exact Subgroup.mem_center_iff.mp (steinbergSymbol_val_mem_center u v₁) _

/-- `steinbergSymbol` is skew-symmetric: `{u, v} = {v, u}⁻¹`. -/
theorem steinbergSymbol_skew (u v : Fˣ) : steinbergSymbol u v = (steinbergSymbol v u)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv, steinbergSymbol_val, ← commutatorElement_inv,
    commutator_diag_eq_steinbergSymbol (show (0 : ℕ) ≠ 2 by decide)
      (show (0 : ℕ) ≠ 1 by decide) (show (2 : ℕ) ≠ 1 by decide)]

/-- `steinbergSymbol` is multiplicative in its first argument. -/
theorem steinbergSymbol_mul_left (u₁ u₂ v : Fˣ) :
    steinbergSymbol (u₁ * u₂) v = steinbergSymbol u₁ v * steinbergSymbol u₂ v := by
  rw [steinbergSymbol_skew, steinbergSymbol_mul_right, mul_inv_rev, ← steinbergSymbol_skew,
    ← steinbergSymbol_skew]
  exact Subtype.ext (Subgroup.mem_center_iff.mp (steinbergSymbol_val_mem_center u₁ v) _)

/-- `steinbergSymbol u 1 = 1`. -/
@[simp] theorem steinbergSymbol_one_right (u : Fˣ) : steinbergSymbol u 1 = 1 :=
  Subtype.ext (by simp [steinbergSymbol_val, diag_one])

/-- `steinbergSymbol 1 v = 1`. -/
@[simp] theorem steinbergSymbol_one_left (v : Fˣ) : steinbergSymbol 1 v = 1 :=
  Subtype.ext (by simp [steinbergSymbol_val, diag_one])

/-- `steinbergSymbol` inverts in its first argument: `{u⁻¹, v} = {u, v}⁻¹`. -/
theorem steinbergSymbol_inv_left (u v : Fˣ) : steinbergSymbol u⁻¹ v = (steinbergSymbol u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← steinbergSymbol_mul_left, inv_mul_cancel]; simp)

/-- `steinbergSymbol` inverts in its second argument: `{u, v⁻¹} = {u, v}⁻¹`. -/
theorem steinbergSymbol_inv_right (u v : Fˣ) : steinbergSymbol u v⁻¹ = (steinbergSymbol u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← steinbergSymbol_mul_right, inv_mul_cancel]; simp)

private lemma gen_eq_gen_symm_weyl {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    gen hij (u : F) = gen hij.symm (u : F)⁻¹ * steinbergWeyl hij u * gen hij.symm (u : F)⁻¹ := by
  rw [show steinbergWeyl hij u =
      gen hij.symm (-(u : F)⁻¹) * gen hij (u : F) * gen hij.symm (-(u : F)⁻¹) by
    rw [← weyl_symm hij u, steinbergWeyl_def]
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg]]
  simp only [← mul_assoc, gen_mul_gen, add_neg_cancel, gen_zero, one_mul]
  rw [mul_assoc, gen_mul_gen, neg_add_cancel, gen_zero, mul_one]
private lemma gen_symm_eq_gen_weyl {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    gen hij.symm (u : F) = gen hij (u : F)⁻¹ * steinbergWeyl hij (-u⁻¹) * gen hij (u : F)⁻¹ := by
  rw [steinbergWeyl_def]
  simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg, ← mul_assoc,
    gen_mul_gen, add_neg_cancel, gen_zero, one_mul]
  rw [mul_assoc, gen_mul_gen, neg_add_cancel, gen_zero, mul_one]

/-- The **Steinberg relation**: if `u, v : Fˣ` satisfy `(u : F) + (v : F) = 1`, then
`steinbergSymbol u v = 1`. -/
theorem steinbergSymbol_eq_one_of_add_eq_one {u v : Fˣ} (huv : (u : F) + (v : F) = 1) :
    steinbergSymbol u v = 1 := by
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have hu := u.ne_zero; have hv := v.ne_zero
  have hv_eq : (v : F) = 1 - (u : F) := eq_sub_of_add_eq' huv
  let w : Fˣ → SteinbergGroup F := steinbergWeyl h02
  let x : F → SteinbergGroup F := gen h02; let y : F → SteinbergGroup F := gen h02.symm
  have hw_def (a : Fˣ) : w a = x (a : F) * y (-(a : F)⁻¹) * x (a : F) := steinbergWeyl_def h02 a
  have h_wy (a : Fˣ) (r : F) : w a * y r = x (-((a : F) * r * (a : F))) * w a :=
    eq_mul_of_mul_inv_eq (weyl_conj_gen_ji h02 a r)
  have h_xw (a : Fˣ) (r : F) : x r * w a = w a * y (-(a : F)⁻¹ * r * (a : F)⁻¹) := by
    have h := weyl_conj_gen_ij h02 (-a) r; rw [← weyl_inv h02 a] at h
    rw [show x r * w a = w a * ((w a)⁻¹ * x r * ((w a)⁻¹)⁻¹) by group, h]
    congr 2; simp only [Units.val_neg, inv_neg]; ring
  have h_yw (a : Fˣ) (r : F) : y r * w a = w a * x (-((a : F) * r * (a : F))) := by
    have h := weyl_conj_gen_ji h02 (-a) r; rw [← weyl_inv h02 a] at h
    rw [show y r * w a = w a * ((w a)⁻¹ * y r * ((w a)⁻¹)⁻¹) by group, h]
    congr 2; simp only [Units.val_neg]; ring
  have h_w_mul : w (-u) * w 1 = w (-(u * v)) * w v := by
    have h1 : w (-u) * w 1 =
        x (-(u : F)) * y ((u * v : Fˣ) : F)⁻¹ * (w v * y ((u : F) * (v : F)⁻¹)) * x 1 := by
      rw [hw_def (-u), hw_def 1]
      simp only [Units.val_neg, Units.val_one, inv_neg, neg_neg, inv_one]
      rw [show x (-(u : F)) * y (u : F)⁻¹ * x (-(u : F)) * (x 1 * y (-1) * x 1) =
        x (-(u : F)) * y (u : F)⁻¹ * (x (-(u : F)) * x 1) * y (-1) * x 1 by group,
        gen_mul_gen, show -(u : F) + 1 = (v : F) by rw [hv_eq]; ring, gen_eq_gen_symm_weyl h02 v,
        show x (-(u : F)) * y (u : F)⁻¹ * (y (v : F)⁻¹ * w v * y (v : F)⁻¹) * y (-1) * x 1 =
        x (-(u : F)) * (y (u : F)⁻¹ * y (v : F)⁻¹) * w v * (y (v : F)⁻¹ * y (-1)) * x 1 by group,
        gen_mul_gen, gen_mul_gen,
        show (u : F)⁻¹ + (v : F)⁻¹ = ((u * v : Fˣ) : F)⁻¹ by
          simp only [Units.val_mul]; field_simp [hu, hv]; linear_combination huv,
        show (v : F)⁻¹ + (-1 : F) = (u : F) * (v : F)⁻¹ by field_simp [hv]; rw [hv_eq]; ring]
      dsimp only [y]; group
    have hyx : y ((u * v : Fˣ) : F)⁻¹ * x (-((u : F) * (v : F))) =
        x ((u : F) * (v : F)) * w (-(u * v)) := by
      rw [hw_def]; simp only [x, y, Units.val_neg, Units.val_mul, inv_neg, neg_neg,
        ← mul_assoc, gen_mul_gen, add_neg_cancel, gen_zero, one_mul]
    rw [h1, h_wy v ((u : F) * (v : F)⁻¹),
      show -((v : F) * ((u : F) * (v : F)⁻¹) * (v : F)) = -((u : F) * (v : F)) by field_simp [hv],
      show x (-(u : F)) * y ((u * v : Fˣ) : F)⁻¹ * (x (-((u : F) * (v : F))) * w v) * x 1 =
        x (-(u : F)) * (y ((u * v : Fˣ) : F)⁻¹ * x (-((u : F) * (v : F)))) * w v * x 1 by group,
      hyx, show x (-(u : F)) * (x ((u : F) * (v : F)) * w (-(u * v))) * w v * x 1 =
        (x (-(u : F)) * x ((u : F) * (v : F))) * w (-(u * v)) * w v * x 1 by group,
      gen_mul_gen, show -(u : F) + (u : F) * (v : F) = -((u : F) * (u : F)) by rw [hv_eq]; ring,
      h_xw (-(u * v)), show -((-(u * v) : Fˣ) : F)⁻¹ * (-((u : F) * (u : F))) *
        ((-(u * v) : Fˣ) : F)⁻¹ = (v : F)⁻¹ * (v : F)⁻¹ by simp; field_simp [hu, hv],
      mul_assoc (w (-(u * v))), h_yw v,
      show -((v : F) * ((v : F)⁻¹ * (v : F)⁻¹) * (v : F)) = -1 by field_simp [hv],
      show w (-(u * v)) * (w v * x (-1)) * x 1 = w (-(u * v)) * w v * (x (-1) * x 1) by group,
      gen_mul_gen, neg_add_cancel, gen_zero, mul_one]
  apply Subtype.ext; rw [steinbergSymbol_val_eq_symVal h02 u v, Subgroup.coe_one]
  simp only [symVal, steinbergDiag_def, mul_inv_rev, weyl_inv, neg_neg]
  change w (u * v) * w (-1) * (w 1 * w (-u)) * (w 1 * w (-v)) = 1
  rw [show w (u * v) * w (-1) * (w 1 * w (-u)) * (w 1 * w (-v)) =
      w (u * v) * ((w 1)⁻¹ * w 1) * (w (-u) * w 1) * w (-v) by
        dsimp only [w]; rw [weyl_inv h02]; group,
    inv_mul_cancel, mul_one, h_w_mul,
    show w (u * v) * (w (-(u * v)) * w v) * w (-v) = (w (u * v) * (w (u * v))⁻¹) *
      (w v * (w v)⁻¹) by dsimp only [w]; rw [weyl_inv h02, weyl_inv h02]; group]
  simp

/-- For every unit `u : Fˣ`, `steinbergSymbol u (-u) = 1`. -/
theorem steinbergSymbol_neg_self (u : Fˣ) : steinbergSymbol u (-u) = 1 := by
  rcases eq_or_ne u 1 with rfl | hu1
  · exact steinbergSymbol_one_left (-1)
  · let v : Fˣ := Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr fun h ↦ hu1 (Units.ext h.symm))
    let v' : Fˣ := Units.mk0 (1 - (u : F)⁻¹)
      (sub_ne_zero.mpr fun h ↦ hu1 (Units.ext (inv_eq_one.mp h.symm)))
    have hv_eq : v = (-u) * v' := Units.ext <| by
      have hu0 := u.ne_zero; simp only [v, v', Units.val_mul, Units.val_neg, Units.val_mk0]
      field_simp [hu0]; ring
    have h1 : steinbergSymbol u v = 1 := steinbergSymbol_eq_one_of_add_eq_one (by simp [v])
    have h2 : steinbergSymbol u⁻¹ v' = 1 :=
      steinbergSymbol_eq_one_of_add_eq_one (by simp [v', Units.val_inv_eq_inv_val])
    have h3 : steinbergSymbol u v' = 1 := by rw [← inv_inv u, steinbergSymbol_inv_left, h2, inv_one]
    rwa [hv_eq, steinbergSymbol_mul_right, h3, mul_one] at h1

/-- Every diagonal Steinberg symbol `{u, u}` has order dividing `2`. -/
theorem steinbergSymbol_self_mul_self (u : Fˣ) :
    steinbergSymbol u u * steinbergSymbol u u = 1 := by
  conv_rhs => rw [← mul_inv_cancel (steinbergSymbol u u)]
  exact congrArg (steinbergSymbol u u * ·) (steinbergSymbol_skew u u)

end SteinbergSymbol

/-! ## Step 3: Bruhat decomposition and generation of `K₂(F)` by Steinberg symbols -/
section BruhatAndGeneration

variable {F : Type u} [Field F]

private def leftStab {G : Type*} [Group G] (B : Set G) : Subgroup G where
  carrier := {a | (∀ x ∈ B, a * x ∈ B) ∧ (∀ x ∈ B, a⁻¹ * x ∈ B)}
  one_mem' := ⟨fun _ hx ↦ by simpa using hx, fun _ hx ↦ by simpa using hx⟩
  mul_mem' ha hb := ⟨fun x hx ↦ by rw [mul_assoc]; exact ha.1 _ (hb.1 x hx),
    fun x hx ↦ by rw [mul_inv_rev, mul_assoc]; exact hb.2 _ (ha.2 x hx)⟩
  inv_mem' ha := ⟨ha.2, fun _ hx ↦ by simpa using ha.1 _ hx⟩
private def rightStab {G : Type*} [Group G] (B : Set G) : Subgroup G where
  carrier := {a | (∀ x ∈ B, x * a ∈ B) ∧ (∀ x ∈ B, x * a⁻¹ ∈ B)}
  one_mem' := ⟨fun _ hx ↦ by simpa using hx, fun _ hx ↦ by simpa using hx⟩
  mul_mem' ha hb := ⟨fun x hx ↦ by rw [← mul_assoc]; exact hb.1 _ (ha.1 x hx),
    fun x hx ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ha.2 _ (hb.2 x hx)⟩
  inv_mem' ha := ⟨ha.2, fun _ hx ↦ by simpa using ha.1 _ hx⟩
private def upperTriSubgroup (n : ℕ) : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ (i j : ℕ) (hij : i < j), j < n ∧ ∃ r : F, gen hij.ne r = x}
private def monomialSubgroup (n : ℕ) : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ (i j : ℕ) (hij : i ≠ j), i < n ∧ j < n ∧
    ∃ u : Fˣ, steinbergWeyl hij u = x}
private def diagSubgroup (n : ℕ) : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ (i j : ℕ) (hij : i ≠ j), i < n ∧ j < n ∧
    ∃ u : Fˣ, steinbergDiag hij u = x}
private def symbolSubgroup : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ u v : Fˣ, (steinbergSymbol u v).val = x}
private lemma gen_mem_upperTri {n i j : ℕ} (hij : i < j) (hj : j < n) (r : F) :
    gen hij.ne r ∈ upperTriSubgroup (F := F) n := Subgroup.subset_closure ⟨i, j, hij, hj, r, rfl⟩
private lemma weyl_mem_monomial {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (u : Fˣ) :
    steinbergWeyl hij u ∈ monomialSubgroup (F := F) n :=
  Subgroup.subset_closure ⟨i, j, hij, hi, hj, u, rfl⟩
private lemma diag_mem_diag {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (u : Fˣ) :
    steinbergDiag hij u ∈ diagSubgroup (F := F) n :=
  Subgroup.subset_closure ⟨i, j, hij, hi, hj, u, rfl⟩
private lemma monomial_mono {m n : ℕ} (h : m ≤ n) :
    monomialSubgroup (F := F) m ≤ monomialSubgroup n :=
  (Subgroup.closure_le _).mpr fun _ ⟨_, _, hij, hi, hj, u, hx⟩ ↦
    hx ▸ weyl_mem_monomial (hi.trans_le h) (hj.trans_le h) hij u
private lemma diag_mono {m n : ℕ} (h : m ≤ n) : diagSubgroup (F := F) m ≤ diagSubgroup n :=
  (Subgroup.closure_le _).mpr fun _ ⟨_, _, hij, hi, hj, u, hx⟩ ↦
    hx ▸ diag_mem_diag (hi.trans_le h) (hj.trans_le h) hij u
private lemma diag_le_monomial (n : ℕ) : diagSubgroup (F := F) n ≤ monomialSubgroup n :=
  (Subgroup.closure_le _).mpr fun _ ⟨_, _, hij, hi, hj, u, hx⟩ ↦
    hx ▸ Subgroup.mul_mem _ (weyl_mem_monomial hi hj hij u) (weyl_mem_monomial hi hj hij (-1))
private lemma upperTri_le_lowerIndex (n : ℕ) :
    upperTriSubgroup (F := F) n ≤ SteinbergGroup.lowerIndexSubgroup n F :=
  (Subgroup.closure_le _).mpr fun _ ⟨_, _, hij, hj, r, hx⟩ ↦
    hx ▸ SteinbergGroup.gen_mem_lowerIndexSubgroup (hij.trans hj) hj hij.ne r
private lemma symbolSubgroup_le_ker : symbolSubgroup (F := F) ≤ (SteinbergGroup.toStableGL F).ker :=
  (Subgroup.closure_le _).mpr fun _ ⟨u, v, hx⟩ ↦ hx ▸ (steinbergSymbol u v).property
private lemma symbolSubgroup_le_center :
    symbolSubgroup (F := F) ≤ Subgroup.center (SteinbergGroup F) :=
  SteinbergGroup.ker_toStableGL_eq_center F ▸ symbolSubgroup_le_ker

/-! ### Monomial action of `monomialSubgroup n` -/

private def IsMonomialAction (n : ℕ) (m : SteinbergGroup F)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) : Prop :=
  SteinbergGroup.toStableGL F m = StableGeneralLinearGroup.of F n (monomialUnit σ d) ∧
  ∀ {p q : Fin n} (hpq : p ≠ q) (r : F), m * gen (Fin.val_injective.ne hpq) r * m⁻¹ =
    gen (Fin.val_injective.ne (σ.injective.ne hpq)) ((d p : F) * r * (d q : F)⁻¹)
private lemma isMonomialAction_mul {n : ℕ} {m₁ m₂ : SteinbergGroup F}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {d₁ d₂ : Fin n → Fˣ}
    (h₁ : IsMonomialAction n m₁ σ₁ d₁) (h₂ : IsMonomialAction n m₂ σ₂ d₂) :
    IsMonomialAction n (m₁ * m₂) (σ₁ * σ₂) (fun q ↦ d₁ (σ₂ q) * d₂ q) := by
  refine ⟨by rw [map_mul, h₁.1, h₂.1, ← map_mul, monomialUnit_mul], fun {p q} hpq r ↦ ?_⟩
  rw [conj_by_mul, h₂.2 hpq r, h₁.2 (σ₂.injective.ne hpq)]
  congr 1; simp only [Units.val_mul, mul_inv_rev]; ring
private lemma isMonomialAction_inv {n : ℕ} {m : SteinbergGroup F} {σ : Equiv.Perm (Fin n)}
    {d : Fin n → Fˣ} (hm : IsMonomialAction n m σ d) :
    IsMonomialAction n m⁻¹ σ⁻¹ (fun q ↦ (d (σ⁻¹ q))⁻¹) := by
  refine ⟨by rw [map_inv, hm.1, ← map_inv, monomialUnit_inv], fun {p q} hpq r ↦ ?_⟩
  set r' : F := ((d (σ⁻¹ p))⁻¹ : Fˣ) * r * (((d (σ⁻¹ q))⁻¹ : Fˣ) : F)⁻¹
  have hback := hm.2 (σ⁻¹.injective.ne hpq) r'
  have hval : (d (σ⁻¹ p) : F) * r' * (d (σ⁻¹ q) : F)⁻¹ = r := by
    have h1 := (d (σ⁻¹ p)).ne_zero; have h2 := (d (σ⁻¹ q)).ne_zero
    simp only [r', Units.val_inv_eq_inv_val, inv_inv]; field_simp [h1, h2]
  rw [show gen (Fin.val_injective.ne (σ.injective.ne (σ⁻¹.injective.ne hpq)))
      ((d (σ⁻¹ p) : F) * r' * (d (σ⁻¹ q) : F)⁻¹) = gen (Fin.val_injective.ne hpq) r by
    rw [hval]; exact gen_congr (by simp) (by simp) _ _ r] at hback
  rw [← hback, inv_inv]; group
private lemma isMonomialAction_weyl {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (u : Fˣ) :
    IsMonomialAction n (steinbergWeyl hij u) (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨j, hj⟩)
      (weylDiagVec ⟨i, hi⟩ ⟨j, hj⟩ u) := by
  set i' : Fin n := ⟨i, hi⟩; set j' : Fin n := ⟨j, hj⟩; have hij' : i' ≠ j' := Fin.ne_of_val_ne hij
  refine ⟨toStableGL_weyl hi hj hij u, fun {p q} hpq r ↦ ?_⟩
  have hgen {a b a' b' : ℕ} (hab : a ≠ b) (hab' : a' ≠ b') (ha : a = a') (hb : b = b')
      {r₁ r₂ : F} (hr : r₁ = r₂) : gen hab r₁ = gen hab' r₂ := by subst ha; subst hb; subst hr; rfl
  have hsw {x : Fin n} (h1 : x ≠ i') (h2 : x ≠ j') : (Equiv.swap i' j' x).val = x.val :=
    congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h1 h2)
  rcases eq_or_ne p i' with rfl | hpi
  · rcases eq_or_ne q j' with rfl | hqj
    · rw [hgen (Fin.val_injective.ne hpq) hij rfl rfl rfl, weyl_conj_gen_ij hij u r]
      exact hgen _ _ (by simp [i', j']) (by simp [i', j']) (by simp [weylDiagVec, hij'])
    · rw [weyl_conj_gen_ik hij (Fin.val_injective.ne hpq) (fun h ↦ hqj (Fin.ext h.symm)) u r]
      exact hgen _ _ (by simp [i', j']) (hsw hpq.symm hqj).symm
        (by simp [weylDiagVec, hij', hpq.symm, hqj])
  · rcases eq_or_ne p j' with rfl | hpj
    · rcases eq_or_ne q i' with rfl | hqi
      · rw [hgen (Fin.val_injective.ne hpq) hij.symm rfl rfl rfl, weyl_conj_gen_ji hij u r]
        exact hgen _ _ (by simp [i', j']) (by simp [i', j']) (by simp [weylDiagVec, hij'])
      · rw [weyl_conj_gen_jk hij (fun h ↦ hqi (Fin.ext h.symm)) (Fin.val_injective.ne hpq) u r]
        exact hgen _ _ (by simp [i', j']) (hsw hqi hpq.symm).symm
          (by simp [weylDiagVec, hqi, hpq.symm])
    · rcases eq_or_ne q i' with rfl | hqi
      · rw [weyl_conj_gen_ki hij (Fin.val_injective.ne hpq) (fun h ↦ hpj (Fin.ext h)) u r]
        exact hgen _ _ (hsw hpi hpj).symm (by simp [i', j'])
          (by simp [weylDiagVec, hpi, hpj, hij'])
      · rcases eq_or_ne q j' with rfl | hqj
        · rw [weyl_conj_gen_kj hij (fun h ↦ hpi (Fin.ext h)) (Fin.val_injective.ne hpq) u r]
          exact hgen _ _ (hsw hpi hpj).symm (by simp [i', j']) (by simp [weylDiagVec, hpi, hpj])
        · rw [conj_of_commute (commute_weyl_gen hij (Fin.val_injective.ne hpq)
            (fun h ↦ hpi (Fin.ext h.symm)) (fun h ↦ hqi (Fin.ext h.symm))
            (fun h ↦ hpj (Fin.ext h.symm)) (fun h ↦ hqj (Fin.ext h.symm)) u r)]
          exact hgen _ _ (hsw hpi hpj).symm (hsw hqi hqj).symm
            (by simp [weylDiagVec, hpi, hpj, hqi, hqj])
private lemma exists_monomialAction_of_mem {n : ℕ} {m : SteinbergGroup F}
    (hm : m ∈ monomialSubgroup (F := F) n) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ), IsMonomialAction n m σ d :=
  Subgroup.closure_induction
    (fun _ ⟨_, _, hij, hi, hj, u, hx⟩ ↦ ⟨_, _, hx ▸ isMonomialAction_weyl hi hj hij u⟩)
    ⟨1, fun _ ↦ 1, by rw [map_one, monomialUnit_one, map_one], fun _ _ ↦ by simp⟩
    (fun _ _ _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ ⟨_, _, isMonomialAction_mul h₁ h₂⟩)
    (fun _ _ ⟨_, _, h⟩ ↦ ⟨_, _, isMonomialAction_inv h⟩) hm
private lemma monomialAction_conj_weyl {n : ℕ} {m : SteinbergGroup F} {σ : Equiv.Perm (Fin n)}
    {d : Fin n → Fˣ} (hm : IsMonomialAction n m σ d) {p q : Fin n} (hpq : p ≠ q) (u : Fˣ) :
    m * steinbergWeyl (Fin.val_injective.ne hpq) u * m⁻¹ =
      steinbergWeyl (Fin.val_injective.ne (σ.injective.ne hpq)) (d p * u * (d q)⁻¹) := by
  rw [steinbergWeyl_def, conj_mul, conj_mul, hm.2 hpq, hm.2 hpq.symm, steinbergWeyl_def]
  have hp0 := (d p).ne_zero; have hq0 := (d q).ne_zero; have hu0 := u.ne_zero
  rw [show (d q : F) * -(u : F)⁻¹ * (d p : F)⁻¹ = -((d p * u * (d q)⁻¹ : Fˣ) : F)⁻¹ by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [hp0, hq0, hu0],
    show (d p : F) * (u : F) * (d q : F)⁻¹ = ((d p * u * (d q)⁻¹ : Fˣ) : F) by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]]
private lemma conj_mem_diagSubgroup_of_mem_monomial {n : ℕ} {m h : SteinbergGroup F}
    (hm : m ∈ monomialSubgroup (F := F) n) (hh : h ∈ diagSubgroup n) :
    m * h * m⁻¹ ∈ diagSubgroup n := by
  obtain ⟨σ, d, hma⟩ := exists_monomialAction_of_mem hm
  refine Subgroup.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [conj_mul]; exact Subgroup.mul_mem _ hx hy)
    (fun _ _ hx ↦ by rw [conj_inv]; exact Subgroup.inv_mem _ hx) hh
  rintro _ ⟨i, j, hij, hi, hj, u, rfl⟩
  let i' : Fin n := ⟨i, hi⟩; let j' : Fin n := ⟨j, hj⟩
  have hij' : i' ≠ j' := Fin.ne_of_val_ne hij; set c : Fˣ := d i' * (d j')⁻¹
  have hne := Fin.val_injective.ne (σ.injective.ne hij')
  change m * steinbergDiag (Fin.val_injective.ne hij') u * m⁻¹ ∈ diagSubgroup n
  rw [steinbergDiag_def, conj_mul, monomialAction_conj_weyl hma hij' u,
    monomialAction_conj_weyl hma hij' (-1),
    show d i' * u * (d j')⁻¹ = c * u by simp only [c, mul_right_comm],
    show d i' * (-1 : Fˣ) * (d j')⁻¹ = -c by simp only [c, mul_neg, mul_one, neg_mul],
    show steinbergWeyl hne (c * u) * steinbergWeyl hne (-c) =
      steinbergDiag hne (c * u) * (steinbergDiag hne c)⁻¹ by
      rw [steinbergDiag_def, steinbergDiag_def, mul_inv_rev, weyl_inv, weyl_inv, neg_neg,
        show steinbergWeyl hne (c * u) * steinbergWeyl hne (-1) *
          (steinbergWeyl hne 1 * steinbergWeyl hne (-c)) = steinbergWeyl hne (c * u) *
          ((steinbergWeyl hne 1)⁻¹ * steinbergWeyl hne 1) * steinbergWeyl hne (-c) by
          rw [weyl_inv]; group, inv_mul_cancel, mul_one]]
  exact Subgroup.mul_mem _ (diag_mem_diag (σ i').isLt (σ j').isLt _ _)
    (Subgroup.inv_mem _ (diag_mem_diag (σ i').isLt (σ j').isLt _ _))
private lemma conj_mem_upperTri_of_perm_eq_one {n : ℕ} {m u : SteinbergGroup F} {d : Fin n → Fˣ}
    (hm : IsMonomialAction n m 1 d) (hu : u ∈ upperTriSubgroup n) :
    m * u * m⁻¹ ∈ upperTriSubgroup n := by
  refine Subgroup.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [conj_mul]; exact Subgroup.mul_mem _ hx hy)
    (fun _ _ hx ↦ by rw [conj_inv]; exact Subgroup.inv_mem _ hx) hu
  rintro _ ⟨i, j, hij, hj, r, rfl⟩
  let i' : Fin n := ⟨i, hij.trans hj⟩; let j' : Fin n := ⟨j, hj⟩
  simpa only [Equiv.Perm.one_apply] using (hm.2 (Fin.ne_of_val_ne hij.ne : i' ≠ j') r).symm ▸
    gen_mem_upperTri hij hj ((d i' : F) * r * (d j' : F)⁻¹)

/-! ### Bruhat decomposition `lowerIndexSubgroup n F ≤ U n * M n * U n` -/

private def upperTriOmit (n k : ℕ) : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ (i j : ℕ) (hij : i < j), j < n ∧ ¬(i = k ∧ j = k + 1) ∧ ∃ r : F,
    gen hij.ne r = x}
private lemma conj_mem_upperTriOmit_of_adj_upper {n k : ℕ} (hk : k + 1 < n) (a : F)
    {u : SteinbergGroup F} (hu : u ∈ upperTriOmit n k) :
    gen (show k ≠ k + 1 by omega) a * u * (gen (show k ≠ k + 1 by omega) a)⁻¹ ∈
      upperTriOmit n k := by
  refine Subgroup.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [conj_mul]; exact Subgroup.mul_mem _ hx hy)
    (fun _ _ hx ↦ by rw [conj_inv]; exact Subgroup.inv_mem _ hx) hu
  rintro _ ⟨i, j, hij, hj, hne, r, rfl⟩
  rcases eq_or_ne (k + 1) i with rfl | h1
  · rw [gen_conj_gen_left (show k ≠ k + 1 by omega) hij.ne (show k ≠ j by omega) a r]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, j, by omega, hj, by omega, a * r, rfl⟩)
      (Subgroup.subset_closure ⟨k + 1, j, hij, hj, hne, r, rfl⟩)
  · rcases eq_or_ne k j with rfl | h2
    · rw [gen_conj_gen_right hij.ne (show k ≠ k + 1 by omega) (show i ≠ k + 1 by omega)]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨i, k + 1, by omega, hk, by omega, -(r * a), rfl⟩)
        (Subgroup.subset_closure ⟨i, k, hij, hj, hne, r, rfl⟩)
    · rw [conj_of_commute (commute_gen (show k ≠ k + 1 by omega) hij.ne h1 h2 a r)]
      exact Subgroup.subset_closure ⟨i, j, hij, hj, hne, r, rfl⟩
private lemma conj_mem_upperTriOmit_of_adj_lower {n k : ℕ} (hk : k + 1 < n) (r : F)
    {u : SteinbergGroup F} (hu : u ∈ upperTriOmit n k) :
    gen (show k + 1 ≠ k by omega) r * u * (gen (show k + 1 ≠ k by omega) r)⁻¹ ∈
      upperTriOmit n k := by
  refine Subgroup.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [conj_mul]; exact Subgroup.mul_mem _ hx hy)
    (fun _ _ hx ↦ by rw [conj_inv]; exact Subgroup.inv_mem _ hx) hu
  rintro _ ⟨i, j, hij, hj, hne, s, rfl⟩
  rcases eq_or_ne k i with rfl | h1
  · have hkj : k + 1 < j := by omega
    rw [gen_conj_gen_left (show k + 1 ≠ k by omega) hij.ne hkj.ne r s]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k + 1, j, hkj, hj, by omega, r * s, rfl⟩)
      (Subgroup.subset_closure ⟨k, j, hij, hj, hne, s, rfl⟩)
  · rcases eq_or_ne (k + 1) j with rfl | h2
    · have hik : i < k := by omega
      rw [gen_conj_gen_right hij.ne (show k + 1 ≠ k by omega) hik.ne s r]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨i, k, hik, by omega, by omega, -(s * r), rfl⟩)
        (Subgroup.subset_closure ⟨i, k + 1, hij, hj, hne, s, rfl⟩)
    · rw [conj_of_commute (commute_gen (show k + 1 ≠ k by omega) hij.ne h1 h2 r s)]
      exact Subgroup.subset_closure ⟨i, j, hij, hj, hne, s, rfl⟩
private lemma exists_upperTriOmit_mul_gen {n k : ℕ} (hk : k + 1 < n) {u : SteinbergGroup F}
    (hu : u ∈ upperTriSubgroup n) :
    ∃ u' ∈ upperTriOmit n k, ∃ a : F, u = u' * gen (show k ≠ k + 1 by omega) a := by
  have hkk : k ≠ k + 1 := by omega
  let S : Subgroup (SteinbergGroup F) :=
    { carrier := {x | ∃ u' ∈ upperTriOmit n k, ∃ a : F, x = u' * gen hkk a}
      one_mem' := ⟨1, Subgroup.one_mem _, 0, by simp⟩
      mul_mem' := fun ⟨u₁, hu₁, a₁, h₁⟩ ⟨u₂, hu₂, a₂, h₂⟩ ↦
        ⟨u₁ * (gen hkk a₁ * u₂ * (gen hkk a₁)⁻¹), Subgroup.mul_mem _ hu₁
          (conj_mem_upperTriOmit_of_adj_upper hk a₁ hu₂), a₁ + a₂,
          by rw [h₁, h₂, ← gen_mul_gen]; group⟩
      inv_mem' := fun ⟨u', hu', a, h'⟩ ↦ ⟨gen hkk (-a) * u'⁻¹ * (gen hkk (-a))⁻¹,
        conj_mem_upperTriOmit_of_adj_upper hk (-a) (Subgroup.inv_mem _ hu'), -a,
        by rw [h', ← gen_inv]; group⟩ }
  exact (show upperTriSubgroup (F := F) n ≤ S by
    rw [upperTriSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij, hj, r, rfl⟩
    by_cases h : i = k ∧ j = k + 1
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, Subgroup.one_mem _, r, by rw [one_mul]⟩
    · exact ⟨gen hij.ne r, Subgroup.subset_closure ⟨i, j, hij, hj, h, r, rfl⟩, 0, by simp⟩) hu
private def BruhatSet (n : ℕ) : Set (SteinbergGroup F) :=
  {x | ∃ u₁ ∈ upperTriSubgroup n, ∃ m ∈ monomialSubgroup n, ∃ u₂ ∈ upperTriSubgroup n,
    x = u₁ * m * u₂}
private lemma adj_lower_mul_monomial_mem_bruhat {n k : ℕ} (hk : k + 1 < n) (r : F)
    {m u₂ : SteinbergGroup F} (hm : m ∈ monomialSubgroup n) (hu₂ : u₂ ∈ upperTriSubgroup n) :
    gen (show k + 1 ≠ k by omega) r * m * u₂ ∈ BruhatSet n := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨1, Subgroup.one_mem _, m, hm, u₂, hu₂, by simp⟩
  · obtain ⟨σ, d, hma⟩ := exists_monomialAction_of_mem hm; have hma' := isMonomialAction_inv hma
    let k1 : Fin n := ⟨k + 1, hk⟩; let k0 : Fin n := ⟨k, by omega⟩
    have hne : k1 ≠ k0 := Fin.ne_of_val_ne (show k + 1 ≠ k by omega)
    rcases lt_or_gt_of_ne (σ⁻¹.injective.ne hne) with hlt | hgt
    · refine ⟨1, Subgroup.one_mem _, m, hm,
        (m⁻¹ * gen (show k + 1 ≠ k by omega) r * m⁻¹⁻¹) * u₂, Subgroup.mul_mem _ ?_ hu₂, by group⟩
      simpa only [hma'.2 hne r] using gen_mem_upperTri (Fin.lt_def.mp hlt) (σ⁻¹ k0).isLt _
    · let ru : Fˣ := Units.mk0 r hr; have hkk : k ≠ k + 1 := by omega
      have hge : gen hkk.symm r = gen hkk (r⁻¹) * steinbergWeyl hkk (-ru⁻¹) * gen hkk (r⁻¹) :=
        gen_symm_eq_gen_weyl hkk ru
      refine ⟨gen hkk (r⁻¹), gen_mem_upperTri (by omega) hk _, steinbergWeyl hkk (-ru⁻¹) * m,
        Subgroup.mul_mem _ (weyl_mem_monomial (by omega) hk hkk (-ru⁻¹)) hm,
        (m⁻¹ * gen hkk (r⁻¹) * m⁻¹⁻¹) * u₂, Subgroup.mul_mem _ ?_ hu₂, by rw [hge]; group⟩
      simpa only [hma'.2 hne.symm (r⁻¹)] using gen_mem_upperTri (Fin.lt_def.mp hgt) (σ⁻¹ k1).isLt _
private lemma adj_lower_mul_mem_bruhat {n k : ℕ} (hk : k + 1 < n) (r : F)
    {x : SteinbergGroup F} (hx : x ∈ BruhatSet n) :
    gen (show k + 1 ≠ k by omega) r * x ∈ BruhatSet n := by
  have hkk : k ≠ k + 1 := by omega
  rcases hx with ⟨u₁, hu₁, m, hm, u₂, hu₂, rfl⟩
  obtain ⟨u₁', hu₁', a, rfl⟩ := exists_upperTriOmit_mul_gen hk hu₁
  let u₁'' := gen hkk.symm r * u₁' * (gen hkk.symm r)⁻¹
  have hu₁'' : u₁'' ∈ upperTriSubgroup n :=
    (show upperTriOmit (F := F) n k ≤ upperTriSubgroup n by
      rw [upperTriOmit, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, hj, _, s, rfl⟩; exact gen_mem_upperTri hij hj s)
    (conj_mem_upperTriOmit_of_adj_lower hk r hu₁')
  rw [show gen hkk.symm r * (u₁' * gen hkk a * m * u₂) =
      u₁'' * (gen hkk.symm r * gen hkk a * m * u₂) by simp only [u₁'']; group]
  suffices h : gen hkk.symm r * gen hkk a * m * u₂ ∈ BruhatSet n by
    rcases h with ⟨v₁, hv₁, m', hm', v₂, hv₂, heq⟩
    exact ⟨u₁'' * v₁, Subgroup.mul_mem _ hu₁'' hv₁, m', hm', v₂, hv₂, by rw [heq]; group⟩
  by_cases hr : r = 0
  · subst hr; exact ⟨gen hkk a, gen_mem_upperTri (by omega) hk a, m, hm, u₂, hu₂, by simp⟩
  · by_cases ha : a = 0
    · subst ha; simpa only [gen_zero, mul_one] using adj_lower_mul_monomial_mem_bruhat hk r hm hu₂
    · by_cases har : 1 + a * r = 0
      · have hr_eq : r = -a⁻¹ := by
          have : a * r = -1 := eq_neg_of_add_eq_zero_right har
          field_simp [ha]; linear_combination this
        let au : Fˣ := Units.mk0 a ha
        have hstep : gen hkk.symm r * gen hkk a = gen hkk (-a) * steinbergWeyl hkk au := by
          rw [hr_eq, steinbergWeyl_def]
          simp only [au, Units.val_mk0, ← mul_assoc, gen_mul_gen, neg_add_cancel, gen_zero, one_mul]
        exact ⟨gen hkk (-a), gen_mem_upperTri (by omega) hk (-a), steinbergWeyl hkk au * m,
          Subgroup.mul_mem _ (weyl_mem_monomial (by omega) hk hkk au) hm, u₂, hu₂,
          by rw [hstep]; group⟩
      · let ru : Fˣ := Units.mk0 r hr; let d : F := a + r⁻¹
        have hd : d ≠ 0 := fun h0 ↦ har <| by
          have := congrArg (· * r) h0; simp only [d, add_mul, zero_mul] at this
          rw [inv_mul_cancel₀ hr] at this; linear_combination this
        let du : Fˣ := Units.mk0 d hd; let h₀ := steinbergWeyl hkk (-ru⁻¹) * steinbergWeyl hkk du
        let c : F := -(((-ru⁻¹ : Fˣ) : F) * d⁻¹ * ((-ru⁻¹ : Fˣ) : F))
        have hm₀ := isMonomialAction_mul (isMonomialAction_weyl (n := n) (by omega) hk hkk (-ru⁻¹))
          (isMonomialAction_weyl (n := n) (by omega) hk hkk du)
        rw [Equiv.swap_mul_self] at hm₀
        obtain ⟨v₁, hv₁, m', hm', v₂, hv₂, hsub⟩ :=
          adj_lower_mul_monomial_mem_bruhat hk (d⁻¹) hm hu₂
        refine ⟨gen hkk (r⁻¹) * gen hkk c * (h₀ * v₁ * h₀⁻¹), Subgroup.mul_mem _ (Subgroup.mul_mem _
            (gen_mem_upperTri (by omega) hk _) (gen_mem_upperTri (by omega) hk _))
            (conj_mem_upperTri_of_perm_eq_one hm₀ hv₁), h₀ * m',
              Subgroup.mul_mem _ (Subgroup.mul_mem _
            (weyl_mem_monomial (by omega) hk hkk (-ru⁻¹))
            (weyl_mem_monomial (by omega) hk hkk du)) hm', v₂, hv₂, ?_⟩
        have hstep : gen hkk.symm r * gen hkk a =
            gen hkk (r⁻¹) * gen hkk c * h₀ * gen hkk.symm (d⁻¹) := by
          rw [show gen hkk.symm r = gen hkk (r⁻¹) * steinbergWeyl hkk (-ru⁻¹) * gen hkk (r⁻¹) from
              gen_symm_eq_gen_weyl hkk ru,
            show gen hkk (r⁻¹) * steinbergWeyl hkk (-ru⁻¹) * gen hkk (r⁻¹) * gen hkk a =
              gen hkk (r⁻¹) * steinbergWeyl hkk (-ru⁻¹) * (gen hkk (r⁻¹) * gen hkk a) by group,
            gen_mul_gen, show r⁻¹ + a = (du : F) by simp only [du, d, Units.val_mk0, add_comm],
            gen_eq_gen_symm_weyl hkk du, show gen hkk (r⁻¹) * steinbergWeyl hkk (-ru⁻¹) *
              (gen hkk.symm (du : F)⁻¹ * steinbergWeyl hkk du * gen hkk.symm (du : F)⁻¹) =
              gen hkk (r⁻¹) * (steinbergWeyl hkk (-ru⁻¹) * gen hkk.symm (d⁻¹)) *
              steinbergWeyl hkk du * gen hkk.symm (d⁻¹) by simp only [du, Units.val_mk0]; group,
            eq_mul_of_mul_inv_eq (weyl_conj_gen_ji hkk (-ru⁻¹) (d⁻¹))]; simp only [h₀, c]; group
        rw [hstep, show gen hkk (r⁻¹) * gen hkk c * h₀ * gen hkk.symm (d⁻¹) * m * u₂ =
          gen hkk (r⁻¹) * gen hkk c * h₀ * (gen hkk.symm (d⁻¹) * m * u₂) by group, hsub]; group
private lemma lower_gen_mul_mem_bruhat {n : ℕ} (gap : ℕ) :
    ∀ {i j : ℕ} (hji : j < i), i < n → i - j = gap → ∀ (r : F) {x : SteinbergGroup F},
      x ∈ BruhatSet n → gen hji.ne' r * x ∈ BruhatSet n := by
  induction gap using Nat.strong_induction_on with
  | ind gap ih =>
    intro i j hji hi hgap r x hx
    by_cases h1 : i = j + 1
    · subst h1; exact adj_lower_mul_mem_bruhat hi r hx
    · have hgt : j + 1 < i := by omega
      have hsplit : gen hji.ne' r = gen hgt.ne' r * gen (show j + 1 ≠ j by omega) 1 *
          gen hgt.ne' (-r) * gen (show j + 1 ≠ j by omega) (-1) := by
        have hc := commutatorElement_gen hgt.ne' (show j + 1 ≠ j by omega) hji.ne' r (1 : F)
        rw [mul_one, commutatorElement_def, gen_inv, gen_inv] at hc; exact hc.symm
      rw [hsplit, mul_assoc, mul_assoc, mul_assoc]
      exact ih (i - (j + 1)) (by omega) hgt hi rfl r (adj_lower_mul_mem_bruhat (by omega) 1
        (ih (i - (j + 1)) (by omega) hgt hi rfl (-r) (adj_lower_mul_mem_bruhat (by omega) (-1) hx)))
private lemma mem_bruhat_of_mem_lowerIndexSubgroup {n : ℕ} {g : SteinbergGroup F}
    (hg : g ∈ SteinbergGroup.lowerIndexSubgroup n F) : g ∈ BruhatSet n := by
  have hgen {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (r : F) {x : SteinbergGroup F}
      (hx : x ∈ BruhatSet n) : gen hij r * x ∈ BruhatSet n := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases hx with ⟨u₁, hu₁, m, hm, u₂, hu₂, rfl⟩
      exact ⟨gen hij r * u₁, Subgroup.mul_mem _ (gen_mem_upperTri hlt hj r) hu₁, m, hm, u₂, hu₂,
        by group⟩
    · exact lower_gen_mul_mem_bruhat (i - j) hgt hi rfl r hx
  have hle : SteinbergGroup.lowerIndexSubgroup n F ≤ leftStab (BruhatSet (F := F) n) := by
    rw [SteinbergGroup.lowerIndexSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, s, rfl⟩
    exact ⟨fun _ hx ↦ hgen p.isLt q.isLt _ s hx,
      fun _ hx ↦ by rw [gen_inv]; exact hgen p.isLt q.isLt _ (-s) hx⟩
  simpa only [mul_one] using (hle hg).1 1
    ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩

/-! ### Injectivity on `upperTriSubgroup n` and reduction to `monomialSubgroup n` -/

private def IsUpperUnitri {n : ℕ} (A : GL (Fin n) F) : Prop :=
  (∀ p : Fin n, A.val p p = 1) ∧ (∀ p q : Fin n, q < p → A.val p q = 0)
private lemma isUpperUnitri_mul {n : ℕ} {A B : GL (Fin n) F}
    (hA : IsUpperUnitri A) (hB : IsUpperUnitri B) : IsUpperUnitri (A * B) := by
  refine ⟨fun p ↦ ?_, fun p q hqp ↦ ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [hA.1 p, hB.1 p, mul_one]
    · intro r _ hr; rcases lt_or_gt_of_ne hr with hlt | hgt
      · rw [hA.2 p r hlt, zero_mul]
      · rw [hB.2 r p hgt, mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · rw [Units.val_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrp : r < p; · rw [hA.2 p r hrp, zero_mul]
    rw [hB.2 r q (lt_of_lt_of_le hqp (not_lt.mp hrp)), mul_zero]
private lemma isUpperUnitri_inv {n : ℕ} {A : GL (Fin n) F} (hA : IsUpperUnitri A) :
    IsUpperUnitri A⁻¹ := by
  have hmain : ∀ (k : ℕ) (q : Fin n), q.val = k →
      (∀ p : Fin n, q < p → A⁻¹.val p q = 0) ∧ A⁻¹.val q q = 1 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hqk
      have hmat : A⁻¹.val * A.val = 1 := by simp
      have hterm (p : Fin n) (hqp : q ≤ p) : A⁻¹.val p q = (1 : Matrix (Fin n) (Fin n) F) p q := by
        have h := congr_fun (congr_fun hmat p) q
        rw [Matrix.mul_apply, Finset.sum_eq_single q] at h
        · rwa [hA.1 q, mul_one] at h
        · intro r _ hr; rcases lt_or_gt_of_ne hr with hlt | hgt
          · rw [(ih r.val (by omega) r rfl).1 p (lt_of_lt_of_le hlt hqp), zero_mul]
          · rw [hA.2 r q hgt, mul_zero]
        · exact fun h' ↦ False.elim (h' (Finset.mem_univ _))
      exact ⟨fun p hqp ↦ by simpa [Matrix.one_apply, hqp.ne'] using hterm p hqp.le,
        by simpa [Matrix.one_apply] using hterm q le_rfl⟩
  exact ⟨fun p ↦ (hmain p.val p rfl).2, fun p q hqp ↦ (hmain q.val q rfl).1 p hqp⟩
private lemma exists_upperUnitri_of_mem_upperTri {n : ℕ} {u : SteinbergGroup F}
    (hu : u ∈ upperTriSubgroup (F := F) n) :
    ∃ A : GL (Fin n) F, SteinbergGroup.toStableGL F u = StableGeneralLinearGroup.of F n A ∧
      IsUpperUnitri A := by
  refine Subgroup.closure_induction ?_
    ⟨1, by simp, fun _ ↦ by simp, fun _ _ h ↦ by simp [Matrix.one_apply_ne h.ne']⟩
    (fun _ _ _ _ ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩ ↦
      ⟨A * B, by rw [map_mul, hA1, hB1, ← map_mul], isUpperUnitri_mul hA2 hB2⟩)
    (fun _ _ ⟨A, hA1, hA2⟩ ↦ ⟨A⁻¹, by rw [map_inv, hA1, ← map_inv], isUpperUnitri_inv hA2⟩) hu
  rintro _ ⟨i, j, hij, hj, r, rfl⟩
  let i' : Fin n := ⟨i, hij.trans hj⟩; let j' : Fin n := ⟨j, hj⟩
  have hij' : i' ≠ j' := Fin.ne_of_val_ne hij.ne
  refine ⟨transvectionUnit hij' r, SteinbergGroup.toStableGL_gen_of_lt (hij.trans hj) hj hij.ne r,
    fun p ↦ by
      simp only [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.single_apply]; split_ifs with h; · exact False.elim (hij' (h.1.trans h.2.symm))
      rw [add_zero], fun p q hqp ↦ by
      simp only [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply_ne hqp.ne', zero_add, Matrix.single_apply]
      split_ifs with h; · exact False.elim (not_lt_of_gt hqp (h.1 ▸ h.2 ▸ Fin.lt_def.mpr hij))
      rfl⟩
private lemma exists_upperTri_mul_upperCol {n : ℕ} {u : SteinbergGroup F}
    (hu : u ∈ upperTriSubgroup (F := F) (n + 1)) :
    ∃ u₀ ∈ upperTriSubgroup n, ∃ p ∈ SteinbergGroup.upperColSubgroup n F, u = u₀ * p := by
  have hconj := @SteinbergGroup.conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup F _ n
  let S : Subgroup (SteinbergGroup F) :=
    { carrier := {x | ∃ u₀ ∈ upperTriSubgroup n, ∃ p ∈ SteinbergGroup.upperColSubgroup n F,
        x = u₀ * p}
      one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
      mul_mem' := by rintro _ _ ⟨u₁, hu₁, p₁, hp₁, rfl⟩ ⟨u₂, hu₂, p₂, hp₂, rfl⟩
                     exact ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, (u₂⁻¹ * p₁ * u₂⁻¹⁻¹) * p₂,
                       Subgroup.mul_mem _ (hconj (Subgroup.inv_mem _ (upperTri_le_lowerIndex n
                         hu₂)) hp₁) hp₂, by group⟩
      inv_mem' := by rintro _ ⟨u₀, hu₀, p, hp, rfl⟩
                     exact ⟨u₀⁻¹, Subgroup.inv_mem _ hu₀, u₀ * p⁻¹ * u₀⁻¹,
                       hconj (upperTri_le_lowerIndex n hu₀) (Subgroup.inv_mem _ hp), by group⟩ }
  exact (show upperTriSubgroup (F := F) (n + 1) ≤ S by
    rw [upperTriSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij, hj, r, rfl⟩
    rcases eq_or_ne j n with rfl | hjn
    · exact ⟨1, Subgroup.one_mem _, gen hij.ne r,
        SteinbergGroup.gen_mem_upperColSubgroup ⟨i, hij⟩ r, by rw [one_mul]⟩
    · exact ⟨gen hij.ne r, gen_mem_upperTri hij (by omega) r, 1, Subgroup.one_mem _,
        by rw [mul_one]⟩) hu
private lemma eq_one_of_mem_upperTri_of_ker {n : ℕ} :
    ∀ {u : SteinbergGroup F}, u ∈ upperTriSubgroup (F := F) n →
      SteinbergGroup.toStableGL F u = 1 → u = 1 := by
  induction n with
  | zero =>
    intro u hu _
    have hbot : upperTriSubgroup (F := F) 0 = ⊥ := by
      rw [eq_bot_iff, upperTriSubgroup, Subgroup.closure_le]; rintro _ ⟨_, _, _, _, _, _⟩; omega
    exact Subgroup.mem_bot.mp (hbot ▸ hu)
  | succ n ih =>
    intro u hu hker
    obtain ⟨u₀, hu₀, p, hp, rfl⟩ := exists_upperTri_mul_upperCol hu
    obtain ⟨A₀, hA₀, _⟩ := exists_upperUnitri_of_mem_upperTri hu₀
    have hcol_mul (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        (hN : ∀ r (j : Fin n), N r j.castSucc = (1 : Matrix _ _ F) r j.castSucc) (a : Fin (n + 1))
        (j : Fin n) : (M * N) a j.castSucc = M a j.castSucc := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
      · rw [hN j.castSucc j, Matrix.one_apply_eq, mul_one]
      · intro r _ hr; rw [hN r j, Matrix.one_apply_ne hr, mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have hP_cols : ∀ q ∈ SteinbergGroup.upperColSubgroup n F, ∃ P : GL (Fin (n + 1)) F,
        SteinbergGroup.toStableGL F q = StableGeneralLinearGroup.of F (n + 1) P ∧
        ∀ (r : Fin (n + 1)) (j : Fin n), P.val r j.castSucc = (1 : Matrix _ _ F) r j.castSucc := by
      intro q hq; rw [SteinbergGroup.upperColSubgroup_def] at hq
      refine Subgroup.closure_induction ?_ ⟨1, by simp, fun _ _ ↦ rfl⟩
        (fun _ _ _ _ ⟨P₁, hP₁, hc₁⟩ ⟨P₂, hP₂, hc₂⟩ ↦ ⟨P₁ * P₂, by rw [map_mul, hP₁, hP₂, ← map_mul],
          fun a j ↦ by rw [Units.val_mul, hcol_mul _ _ hc₂ a j, hc₁ a j]⟩)
        (fun _ _ ⟨P, hP, hc⟩ ↦ ⟨P⁻¹, by rw [map_inv, hP, ← map_inv], fun a j ↦ by
          have hmat : P⁻¹.val * P.val = 1 := by simp
          rw [← hcol_mul P⁻¹.val P.val hc a j, hmat]⟩) hq
      rintro _ ⟨i, r, rfl⟩
      exact ⟨transvectionUnit (Fin.castSucc_ne_last i) r, SteinbergGroup.toStableGL_gen_of_lt
        (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_self n) i.isLt.ne r, fun a j ↦ by
        simp [coe_transvectionUnit_eq_one_add_single, (Fin.castSucc_ne_last j).symm]⟩
    obtain ⟨P, hP, hPc⟩ := hP_cols p hp
    have hA₀_one : A₀ = 1 := Units.ext <| Matrix.ext fun i j ↦ by
      have hprod : stabilizeGL F (Nat.le_succ n) A₀ * P = 1 :=
        StableGeneralLinearGroup.of_injective (n + 1) <| by
          rw [map_mul, map_one, StableGeneralLinearGroup.of_stabilizeGL, ← hA₀, ← hP, ← map_mul,
            hker]
      have hmat : (stabilizeGL F (Nat.le_succ n) A₀).val * P.val = 1 := by
        simpa using congrArg Units.val hprod
      have h := congr_fun (congr_fun hmat i.castSucc) j.castSucc
      rw [hcol_mul _ _ hPc i.castSucc j] at h
      simpa [coe_stabilizeGL_apply, Matrix.one_apply, i.isLt, j.isLt, Fin.ext_iff] using h
    have hu₀_one : u₀ = 1 := ih hu₀ (by rw [hA₀, hA₀_one, map_one])
    subst hu₀_one; rw [one_mul] at hker ⊢
    exact SteinbergGroup.injOn_toStableGL_upperColSubgroup n F hp (Subgroup.one_mem _)
      (hker.trans (map_one _).symm)
private lemma mem_monomial_of_mem_lowerIndex_of_ker {n : ℕ} {z : SteinbergGroup F}
    (hz_low : z ∈ SteinbergGroup.lowerIndexSubgroup n F)
    (hz_ker : SteinbergGroup.toStableGL F z = 1) : z ∈ monomialSubgroup n := by
  obtain ⟨u₁, hu₁, m, hm, u₂, hu₂, rfl⟩ := mem_bruhat_of_mem_lowerIndexSubgroup hz_low
  obtain ⟨A₁, hA₁, hU₁⟩ := exists_upperUnitri_of_mem_upperTri hu₁
  obtain ⟨A₂, hA₂, hU₂⟩ := exists_upperUnitri_of_mem_upperTri hu₂
  obtain ⟨σ, d, hma⟩ := exists_monomialAction_of_mem hm
  have h0 : SteinbergGroup.toStableGL F u₁ * SteinbergGroup.toStableGL F m *
      SteinbergGroup.toStableGL F u₂ = 1 := by simpa only [map_mul] using hz_ker
  have hUm : IsUpperUnitri (monomialUnit σ d) :=
    (StableGeneralLinearGroup.of_injective n <| by
      rw [← hma.1, map_mul, map_inv, map_inv, ← hA₁, ← hA₂,
        show SteinbergGroup.toStableGL F m = (SteinbergGroup.toStableGL F u₁)⁻¹ *
          (SteinbergGroup.toStableGL F u₁ * SteinbergGroup.toStableGL F m *
          SteinbergGroup.toStableGL F u₂) * (SteinbergGroup.toStableGL F u₂)⁻¹ by group, h0,
        mul_one] : monomialUnit σ d = A₁⁻¹ * A₂⁻¹) ▸
      isUpperUnitri_mul (isUpperUnitri_inv hU₁) (isUpperUnitri_inv hU₂)
  have hm_ker : SteinbergGroup.toStableGL F m = 1 := by
    rw [hma.1, show monomialUnit σ d = 1 by
      apply Units.ext; ext p q
      have hdiag (r : Fin n) : σ r = r ∧ d r = 1 := by
        have hr := hUm.1 r; simp only [monomialUnit, monomialMatrix, Matrix.of_apply] at hr
        split_ifs at hr with h; · exact ⟨h.symm, Units.ext hr⟩
        exact False.elim (zero_ne_one hr)
      simp only [monomialUnit, monomialMatrix, Matrix.of_apply, Units.val_one, Matrix.one_apply,
        (hdiag q).1, (hdiag q).2, Units.val_one], map_one]
  have hu12_one : u₁ * u₂ = 1 := eq_one_of_mem_upperTri_of_ker (Subgroup.mul_mem _ hu₁ hu₂) <| by
    rw [map_mul]; rwa [hm_ker, mul_one] at h0
  rwa [show u₁ * m * u₂ = m by rw [Subgroup.mem_center_iff.mp
    (SteinbergGroup.ker_toStableGL_eq_center F ▸ hm_ker) u₁, mul_assoc, hu12_one, mul_one]]

/-! ### Reduction from `monomialSubgroup n ∩ ker` to `diagSubgroup n` -/

private lemma mem_diag_mul_monomial_mul_transversal (n : ℕ) {m : SteinbergGroup F}
    (hm : m ∈ monomialSubgroup (F := F) (n + 1)) :
    ∃ h ∈ diagSubgroup (n + 1), ∃ m₀ ∈ monomialSubgroup n,
      m = h * m₀ ∨ ∃ (a : ℕ) (ha : a < n),
        m = h * m₀ * steinbergWeyl (show a ≠ n by omega) 1 := by
  let K : Set (SteinbergGroup F) :=
    {x | ∃ h ∈ diagSubgroup (n + 1), ∃ m₀ ∈ monomialSubgroup n,
      x = h * m₀ ∨ ∃ (a : ℕ) (ha : a < n), x = h * m₀ * steinbergWeyl (show a ≠ n by omega) 1}
  have hK_mem {x : SteinbergGroup F} (hx : x ∈ K) : x ∈ monomialSubgroup (n + 1) := by
    rcases hx with ⟨h, hh, m₀, hm₀, rfl | ⟨a, ha, rfl⟩⟩
    · exact Subgroup.mul_mem _ (diag_le_monomial _ hh) (monomial_mono (Nat.le_succ n) hm₀)
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diag_le_monomial _ hh)
        (monomial_mono (Nat.le_succ n) hm₀)) (weyl_mem_monomial (by omega) (Nat.lt_succ_self n) _ 1)
  have hK_mul_diag {x d : SteinbergGroup F} (hx : x ∈ K) (hd : d ∈ diagSubgroup (n + 1)) :
      x * d ∈ K := by
    have hc := conj_mem_diagSubgroup_of_mem_monomial (hK_mem hx) hd
    rcases hx with ⟨h, hh, m₀, hm₀, rfl | ⟨a, ha, rfl⟩⟩
    · exact ⟨((h * m₀) * d * (h * m₀)⁻¹) * h, Subgroup.mul_mem _ hc hh, m₀, hm₀, Or.inl (by group)⟩
    · exact ⟨((h * m₀ * steinbergWeyl (show a ≠ n by omega) 1) * d *
          (h * m₀ * steinbergWeyl (show a ≠ n by omega) 1)⁻¹) * h,
        Subgroup.mul_mem _ hc hh, m₀, hm₀, Or.inr ⟨a, ha, by group⟩⟩
  have hweyl_u {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
      steinbergWeyl hij u = steinbergDiag hij u * steinbergWeyl hij 1 := by
    rw [steinbergDiag_def, mul_assoc, ← weyl_inv hij (1 : Fˣ), inv_mul_cancel, mul_one]
  have hK_mul_lt {x : SteinbergGroup F} (hx : x ∈ K) {i : ℕ} (hi : i < n) :
      x * steinbergWeyl (show i ≠ n by omega) 1 ∈ K := by
    rcases hx with ⟨h, hh, m₀, hm₀, rfl | ⟨a, ha, rfl⟩⟩
    · exact ⟨h, hh, m₀, hm₀, Or.inr ⟨i, hi, rfl⟩⟩
    · have han : a ≠ n := by omega
      rcases eq_or_ne i a with rfl | hia
      · rw [mul_assoc, show steinbergWeyl han 1 * steinbergWeyl han 1 =
            (steinbergDiag han (-1 : Fˣ))⁻¹ by
          rw [steinbergDiag_def, mul_inv_rev, weyl_inv, neg_neg]]
        exact hK_mul_diag ⟨h, hh, m₀, hm₀, Or.inl rfl⟩
          (Subgroup.inv_mem _ (diag_mem_diag (by omega) (Nat.lt_succ_self n) han (-1)))
      · have hpush := eq_mul_of_mul_inv_eq <| monomialAction_conj_weyl
          (isMonomialAction_weyl (F := F) (n := n + 1) (by omega) (Nat.lt_succ_self n) han (1 : Fˣ))
          (Fin.ne_of_val_ne (show i ≠ n by omega) :
            (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩) (1 : Fˣ)
        rw [weyl_congr (congrArg Fin.val <| Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hia)
            (Fin.ne_of_val_ne (show i ≠ n by omega)))
            (congrArg Fin.val (Equiv.swap_apply_right ..)) _ (show i ≠ a by omega) rfl] at hpush
        exact ⟨h, hh, m₀ * steinbergWeyl (show i ≠ a by omega) _,
          Subgroup.mul_mem _ hm₀ (weyl_mem_monomial hi ha (show i ≠ a by omega) _),
          Or.inr ⟨a, ha, by rw [mul_assoc (h * m₀), hpush, ← mul_assoc, mul_assoc h]⟩⟩
  have hK_mul_weyl1 {x : SteinbergGroup F} (hx : x ∈ K) {i j : ℕ} (hi : i < n + 1)
      (hj : j < n + 1) (hij : i ≠ j) : x * steinbergWeyl hij 1 ∈ K := by
    rcases eq_or_ne j n with rfl | hjn
    · exact hK_mul_lt hx (by omega)
    · by_cases hin : i = n
      · subst i
        rw [show steinbergWeyl hij (1 : Fˣ) = steinbergDiag (show j ≠ n by omega) (-1 : Fˣ) *
            steinbergWeyl (show j ≠ n by omega) (1 : Fˣ) by
          rw [← hweyl_u (show j ≠ n by omega) (-1 : Fˣ)]
          simpa only [inv_neg, inv_one, neg_neg] using weyl_symm (show j ≠ n by omega) (-1 : Fˣ),
          ← mul_assoc]
        exact hK_mul_lt (hK_mul_diag hx
          (diag_mem_diag (by omega) (Nat.lt_succ_self n) (show j ≠ n by omega) (-1))) (by omega)
      · rcases hx with ⟨h, hh, m₀, hm₀, rfl | ⟨a, ha, rfl⟩⟩
        · exact ⟨h, hh, m₀ * steinbergWeyl hij 1,
            Subgroup.mul_mem _ hm₀ (weyl_mem_monomial (by omega) (by omega) hij 1),
              Or.inl (by group)⟩
        · have han : a ≠ n := by omega
          have hwc := monomialAction_conj_weyl
            (isMonomialAction_weyl (F := F) (n := n + 1) hi hj hij (-1 : Fˣ))
            (Fin.ne_of_val_ne han : (⟨a, by omega⟩ : Fin (n + 1)) ≠
              ⟨n, Nat.lt_succ_self n⟩) (1 : Fˣ)
          let b : Fin (n + 1) := Equiv.swap (⟨i, hi⟩ : Fin (n + 1)) ⟨j, hj⟩ ⟨a, by omega⟩
          have hb_lt : b.val < n := by
            simp only [b]; rcases eq_or_ne a i with rfl | hia
            · simp [show j < n by omega]
            · rcases eq_or_ne a j with rfl | hja
              · simp [show i < n by omega]
              · rwa [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hia) (Fin.ne_of_val_ne hja)]
          rw [weyl_congr rfl (congrArg Fin.val <| Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (Ne.symm hin)) (Fin.ne_of_val_ne (Ne.symm hjn)))
            _ (show b.val ≠ n by omega) rfl] at hwc
          obtain ⟨u₀, hwc'⟩ : ∃ u₀ : Fˣ, steinbergWeyl hij (-1) * steinbergWeyl han 1 *
              (steinbergWeyl hij (-1))⁻¹ = steinbergWeyl (show b.val ≠ n by omega) u₀ := ⟨_, hwc⟩
          have hpush : steinbergWeyl han (1 : Fˣ) * steinbergWeyl hij 1 =
              steinbergWeyl hij 1 * steinbergWeyl (show b.val ≠ n by omega) u₀ := by
            rw [← hwc', ← weyl_inv hij (1 : Fˣ)]; group
          rw [mul_assoc, hpush, hweyl_u (show b.val ≠ n by omega) u₀, ← mul_assoc, ← mul_assoc]
          exact hK_mul_lt (hK_mul_diag ⟨h, hh, m₀ * steinbergWeyl hij 1,
            Subgroup.mul_mem _ hm₀ (weyl_mem_monomial (by omega) (by omega) hij 1),
              Or.inl (by group)⟩
            (diag_mem_diag (by omega) (Nat.lt_succ_self n) (show b.val ≠ n by omega) u₀)) hb_lt
  have hK_mul_weyl {x : SteinbergGroup F} (hx : x ∈ K) {i j : ℕ} (hi : i < n + 1)
      (hj : j < n + 1) (hij : i ≠ j) (u : Fˣ) : x * steinbergWeyl hij u ∈ K := by
    rw [hweyl_u hij u, ← mul_assoc]
    exact hK_mul_weyl1 (hK_mul_diag hx (diag_mem_diag hi hj hij u)) hi hj hij
  have hle : monomialSubgroup (F := F) (n + 1) ≤ rightStab K := by
    rw [monomialSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij, hi, hj, u, rfl⟩
    exact ⟨fun _ hx ↦ hK_mul_weyl hx hi hj hij u,
      fun _ hx ↦ by rw [weyl_inv]; exact hK_mul_weyl hx hi hj hij (-u)⟩
  have hmK : m ∈ K := by
    simpa only [one_mul] using (hle hm).1 1 ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _,
      Or.inl rfl⟩
  exact hmK
private lemma exists_diagMatrix_of_mem_diag {n : ℕ} {h : SteinbergGroup F}
    (hh : h ∈ diagSubgroup (F := F) n) :
    ∃ d : Fin n → Fˣ, SteinbergGroup.toStableGL F h =
      StableGeneralLinearGroup.of F n (monomialUnit 1 d) := by
  refine Subgroup.closure_induction ?_ ⟨fun _ ↦ 1, by rw [map_one, monomialUnit_one, map_one]⟩
    ?_ ?_ hh
  · rintro _ ⟨i, j, hij, hi, hj, u, rfl⟩; exact ⟨_, toStableGL_diag hi hj hij u⟩
  · rintro _ _ _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
    exact ⟨fun q ↦ d₁ q * d₂ q, by rw [map_mul, h₁, h₂, ← map_mul, monomialUnit_mul]; simp⟩
  · rintro _ _ ⟨d, hd⟩
    exact ⟨fun q ↦ (d q)⁻¹, by rw [map_inv, hd, ← map_inv, monomialUnit_inv]; simp⟩
private lemma stabilizeGL_monomialUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    ∃ (σ' : Equiv.Perm (Fin (n + 1))) (d' : Fin (n + 1) → Fˣ),
      stabilizeGL F (Nat.le_succ n) (monomialUnit σ d) = monomialUnit σ' d' ∧
      σ' (Fin.last n) = Fin.last n ∧ d' (Fin.last n) = 1 ∧
      ∀ i : Fin n, σ' i.castSucc = (σ i).castSucc := by
  let σ' : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ⁻¹ i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
  refine ⟨σ', Fin.lastCases 1 d, Units.ext (Matrix.ext fun p q ↦ ?_), by simp [σ'], by simp,
    fun i ↦ by simp [σ']⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) p <;> refine Fin.lastCases ?_ (fun j ↦ ?_) q <;>
    simp [coe_stabilizeGL_apply, monomialUnit, monomialMatrix, σ', Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj]
private lemma mem_diag_of_mem_monomial_of_perm_one :
    ∀ (n : ℕ) {m : SteinbergGroup F}, m ∈ monomialSubgroup (F := F) n →
      (∃ d : Fin n → Fˣ, SteinbergGroup.toStableGL F m =
        StableGeneralLinearGroup.of F n (monomialUnit 1 d)) → m ∈ diagSubgroup n := by
  intro n; induction n with
  | zero =>
    intro m hm _
    have hbot : monomialSubgroup (F := F) 0 = ⊥ := by
      rw [eq_bot_iff, monomialSubgroup, Subgroup.closure_le]; rintro _ ⟨_, _, _, hi, _, _, _⟩; omega
    exact (Subgroup.mem_bot.mp (hbot ▸ hm)).symm ▸ Subgroup.one_mem _
  | succ n ih =>
    intro m hm ⟨dm, hdm⟩
    obtain ⟨h, hh, m₀, hm₀, hcase⟩ := mem_diag_mul_monomial_mul_transversal n hm
    obtain ⟨dh, hdh⟩ := exists_diagMatrix_of_mem_diag hh
    obtain ⟨σ₀, d₀, hma₀⟩ := exists_monomialAction_of_mem hm₀
    obtain ⟨σ', d', hstab, _, _, hcast⟩ := stabilizeGL_monomialUnit σ₀ d₀
    rcases hcase with rfl | ⟨a, ha, rfl⟩
    · have hgl : monomialUnit (1 : Equiv.Perm (Fin (n + 1))) dm =
          monomialUnit (1 * σ') (fun q ↦ dh (σ' q) * d' q) :=
        StableGeneralLinearGroup.of_injective (n + 1) <| by
          rw [← hdm, map_mul, hdh, hma₀.1,
            ← StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n),
            hstab, ← map_mul, monomialUnit_mul]
      have hσ' : σ' = 1 := by simpa using (monomialUnit_eq_iff hgl).1.symm
      have hσ₀ : σ₀ = 1 := Equiv.ext fun i ↦ Fin.castSucc_injective n (by rw [← hcast i, hσ']; rfl)
      exact Subgroup.mul_mem _ hh (diag_mono (Nat.le_succ n) (ih hm₀ ⟨d₀, hσ₀ ▸ hma₀.1⟩))
    · have hgl : monomialUnit (1 : Equiv.Perm (Fin (n + 1))) dm =
          monomialUnit (1 * σ' * Equiv.swap ⟨a, by omega⟩ (Fin.last n))
            (fun q ↦ (dh (σ' (Equiv.swap ⟨a, by omega⟩ (Fin.last n) q)) *
              d' (Equiv.swap ⟨a, by omega⟩ (Fin.last n) q)) *
              weylDiagVec ⟨a, by omega⟩ (Fin.last n) 1 q) :=
        StableGeneralLinearGroup.of_injective (n + 1) <| by
          rw [← hdm, map_mul, map_mul, hdh, hma₀.1,
            ← StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n), hstab,
            toStableGL_weyl (by omega) (Nat.lt_succ_self n) (by omega) 1,
            ← map_mul, ← map_mul, monomialUnit_mul, monomialUnit_mul]; rfl
      have hperm := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) ↦ τ (Fin.last n))
        (monomialUnit_eq_iff hgl).1
      simp only [Equiv.Perm.one_apply, one_mul, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right] at hperm
      rw [show (⟨a, by omega⟩ : Fin (n + 1)) = (⟨a, ha⟩ : Fin n).castSucc from rfl, hcast] at hperm
      exact False.elim ((Fin.castSucc_ne_last (σ₀ ⟨a, ha⟩)).symm hperm)

/-! ### Reduction from `diagSubgroup n ∩ ker` to `symbolSubgroup` -/

private lemma diag_eq_mul_zero {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (u : Fˣ) :
    steinbergDiag hij u =
      steinbergDiag (show 0 ≠ i by omega) u⁻¹ * steinbergDiag (show 0 ≠ j by omega) u := by
  have h0i : (0 : ℕ) ≠ i := by omega
  have h0j : (0 : ℕ) ≠ j := by omega
  have h1 := weyl_neg_one_conj_diag_ik h0i h0j hij u
  have h2 := diag_conj_weyl_ik h0j h0i hij.symm u 1; rw [mul_one] at h2
  have h3 := weyl_conj_weyl_same h0i (-1 : Fˣ) u
  rw [show (-1 : Fˣ) * u⁻¹ * (-1 : Fˣ) = u⁻¹ by simp] at h3
  have hstep : steinbergDiag hij u * (steinbergDiag h0j u)⁻¹ = steinbergDiag h0i u⁻¹ := by
    rw [show steinbergDiag hij u * (steinbergDiag h0j u)⁻¹ = steinbergWeyl h0i (-1) *
      (steinbergDiag h0j u * steinbergWeyl h0i 1 * (steinbergDiag h0j u)⁻¹) by
        rw [← h1, weyl_inv, neg_neg]; group, h2,
      show steinbergWeyl h0i (-1) * steinbergWeyl h0i u =
        (steinbergWeyl h0i (-1) * steinbergWeyl h0i u * (steinbergWeyl h0i (-1))⁻¹) *
        steinbergWeyl h0i (-1) by group, h3, ← steinbergDiag_def]
  rw [← hstep, inv_mul_cancel_right]
private lemma diag_inv_eq_sym_mul_diag {i j : ℕ} (hij : i ≠ j) (u : Fˣ) :
    (steinbergDiag hij u)⁻¹ = (steinbergSymbol u u⁻¹).val * steinbergDiag hij u⁻¹ := by
  have h := diag_mul_eq_symbol hij u u⁻¹; rw [mul_inv_cancel, diag_one] at h
  exact (eq_inv_of_mul_eq_one_left h.symm).symm
private def zeroDiagSubgroup (n : ℕ) : Subgroup (SteinbergGroup F) :=
  Subgroup.closure {x | ∃ (k : ℕ) (hk0 : 0 ≠ k), k ≤ n ∧ ∃ u : Fˣ, steinbergDiag hk0 u = x}
private lemma diagSubgroup_le_zeroDiagSubgroup (n : ℕ) :
    diagSubgroup (F := F) (n + 1) ≤ zeroDiagSubgroup n := by
  rw [diagSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij, hi, hj, u, rfl⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · exact Subgroup.subset_closure ⟨j, hij, by omega, u, rfl⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [diag_symm hij.symm u]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, hij.symm, by omega, u, rfl⟩)
    · rw [diag_eq_mul_zero hi0 hj0 hij u]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, by omega, by omega, u⁻¹, rfl⟩)
        (Subgroup.subset_closure ⟨j, by omega, by omega, u, rfl⟩)
private lemma mem_symbolSubgroup_of_mem_zeroDiag_of_ker :
    ∀ (n : ℕ) {h : SteinbergGroup F}, h ∈ zeroDiagSubgroup (F := F) n →
      SteinbergGroup.toStableGL F h = 1 → h ∈ symbolSubgroup := by
  intro n; induction n with
  | zero =>
    intro h hh _
    have hbot : zeroDiagSubgroup (F := F) 0 = ⊥ := by
      rw [eq_bot_iff, zeroDiagSubgroup, Subgroup.closure_le]; rintro _ ⟨k, _, _, _, _⟩; omega
    exact (Subgroup.mem_bot.mp (hbot ▸ hh)).symm ▸ Subgroup.one_mem _
  | succ n ih =>
    intro h hh hker; have h0n : (0 : ℕ) ≠ n + 1 := by omega
    have hcomm_prev (v : Fˣ) {h₀ : SteinbergGroup F} (hh₀ : h₀ ∈ zeroDiagSubgroup n) :
        ∃ z ∈ symbolSubgroup, steinbergDiag h0n v * h₀ = z * h₀ * steinbergDiag h0n v := by
      refine Subgroup.closure_induction ?_ ⟨1, Subgroup.one_mem _, by simp⟩ ?_ ?_ hh₀
      · rintro _ ⟨k, hk0, hkle, w, rfl⟩
        exact ⟨(steinbergSymbol v w).val, Subgroup.subset_closure ⟨v, w, rfl⟩, by
          rw [← commutator_diag_eq_steinbergSymbol h0n hk0 (by omega) v w, commutatorElement_def]
          group⟩
      · rintro a b _ _ ⟨z₁, hz₁, ha⟩ ⟨z₂, hz₂, hb⟩
        exact ⟨z₁ * z₂, Subgroup.mul_mem _ hz₁ hz₂, by
          rw [← mul_assoc, ha, mul_assoc, hb, show z₁ * a * (z₂ * b * steinbergDiag h0n v) =
            z₁ * (a * z₂) * b * steinbergDiag h0n v by group,
            Subgroup.mem_center_iff.mp (symbolSubgroup_le_center hz₂) a]; group⟩
      · rintro a _ ⟨z, hz, ha⟩
        exact ⟨z⁻¹, Subgroup.inv_mem _ hz, by
          have hz' := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (symbolSubgroup_le_center hz))
          rw [show steinbergDiag h0n v * a⁻¹ = a⁻¹ * (z⁻¹ * (z * a * steinbergDiag h0n v)) * a⁻¹ by
            group, ← ha, show a⁻¹ * (z⁻¹ * (steinbergDiag h0n v * a)) * a⁻¹ =
            (a⁻¹ * z⁻¹) * steinbergDiag h0n v by group, hz' a⁻¹]⟩
    let Q : Set (SteinbergGroup F) :=
      {x | ∃ z ∈ symbolSubgroup, ∃ h₀ ∈ zeroDiagSubgroup n, ∃ u : Fˣ,
        x = z * h₀ * steinbergDiag h0n u}
    have hQ_prev {d x : SteinbergGroup F} (hd : d ∈ zeroDiagSubgroup n) (hx : x ∈ Q) :
        d * x ∈ Q := by
      rcases hx with ⟨z, hz, h₀, hh₀, u, rfl⟩
      exact ⟨z, hz, d * h₀, Subgroup.mul_mem _ hd hh₀, u, by
        rw [← mul_assoc, ← mul_assoc, Subgroup.mem_center_iff.mp (symbolSubgroup_le_center hz) d]
        group⟩
    have hQ_top (v : Fˣ) {x : SteinbergGroup F} (hx : x ∈ Q) : steinbergDiag h0n v * x ∈ Q := by
      rcases hx with ⟨z, hz, h₀, hh₀, u, rfl⟩; obtain ⟨z', hz', hcomm⟩ := hcomm_prev v hh₀
      let s := (steinbergSymbol u v).val
      refine ⟨z * z' * s⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hz hz')
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨u, v, rfl⟩)), h₀, hh₀, u * v, ?_⟩
      have hdv : steinbergDiag h0n v * steinbergDiag h0n u = s⁻¹ * steinbergDiag h0n (u * v) := by
        rw [diag_mul_eq_symbol h0n u v]; dsimp only [s]; group
      rw [← mul_assoc, ← mul_assoc,
        Subgroup.mem_center_iff.mp (symbolSubgroup_le_center hz) (steinbergDiag h0n v),
        show z * steinbergDiag h0n v * h₀ * steinbergDiag h0n u =
          z * (steinbergDiag h0n v * h₀) * steinbergDiag h0n u by group, hcomm,
        show z * (z' * h₀ * steinbergDiag h0n v) * steinbergDiag h0n u =
          z * z' * h₀ * (steinbergDiag h0n v * steinbergDiag h0n u) by group, hdv,
        show z * z' * h₀ * (s⁻¹ * steinbergDiag h0n (u * v)) =
          z * z' * (h₀ * s⁻¹) * steinbergDiag h0n (u * v) by group,
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (steinbergSymbol_val_mem_center u v)) h₀]
      dsimp only [s]; group
    have hle : zeroDiagSubgroup (F := F) (n + 1) ≤ leftStab Q := by
      rw [zeroDiagSubgroup, Subgroup.closure_le]; rintro _ ⟨k, hk0, hkle, u, rfl⟩
      rcases eq_or_ne k (n + 1) with rfl | hkn
      · exact ⟨fun _ ↦ hQ_top u, fun _ hx ↦ by
          obtain ⟨z', hz', h₀, hh₀, w, heq⟩ := hQ_top u⁻¹ hx
          rw [diag_inv_eq_sym_mul_diag, mul_assoc, heq]
          exact ⟨(steinbergSymbol u u⁻¹).val * z',
            Subgroup.mul_mem _ (Subgroup.subset_closure ⟨u, u⁻¹, rfl⟩) hz', h₀, hh₀, w, by group⟩⟩
      · have hmem : steinbergDiag hk0 u ∈ zeroDiagSubgroup n :=
          Subgroup.subset_closure ⟨k, hk0, by omega, u, rfl⟩
        exact ⟨fun _ ↦ hQ_prev hmem, fun _ ↦ hQ_prev (Subgroup.inv_mem _ hmem)⟩
    obtain ⟨z, hz, h₀, hh₀, u, rfl⟩ := by
      simpa only [mul_one] using (hle hh).1 1
        ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, by simp [diag_one]⟩
    obtain ⟨d₀, hd₀⟩ := exists_diagMatrix_of_mem_diag <|
      (show zeroDiagSubgroup (F := F) n ≤ diagSubgroup (n + 1) by
        rw [zeroDiagSubgroup, Subgroup.closure_le]
        rintro _ ⟨k, hk0, hkle, w, rfl⟩; exact diag_mem_diag (Nat.zero_lt_succ n) (by omega) hk0 w)
      hh₀
    obtain ⟨σ', d', hstab, hσ'last, hd'last, hcast⟩ := stabilizeGL_monomialUnit 1 d₀
    have hσ'1 : σ' = 1 := Equiv.ext fun q ↦ Fin.lastCases hσ'last (fun i ↦ by rw [hcast i]; rfl) q
    have hgl : monomialUnit (1 : Equiv.Perm (Fin (n + 2)))
        (fun q ↦ d' q * diagVec ⟨0, Nat.zero_lt_succ _⟩ (Fin.last (n + 1)) u q) =
        monomialUnit 1 (fun _ ↦ 1) := StableGeneralLinearGroup.of_injective (n + 2) <| by
      rw [monomialUnit_one, map_one, ← hker, map_mul, map_mul,
        MonoidHom.mem_ker.mp (symbolSubgroup_le_ker hz), one_mul, hd₀,
        ← StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ (n + 1)), hstab, hσ'1,
        toStableGL_diag (Nat.zero_lt_succ (n + 1)) (Nat.lt_succ_self (n + 1)) h0n u,
        ← map_mul, monomialUnit_mul]; rfl
    have hu1 : u = 1 := inv_eq_one.mp <| by
      have hne0 : (Fin.last (n + 1) : Fin (n + 2)) ≠ ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
        Fin.ne_of_val_ne (by simp)
      simpa [diagVec, hd'last, hne0] using congr_fun (monomialUnit_eq_iff hgl).2 (Fin.last (n + 1))
    rw [hu1, diag_one, mul_one] at hker ⊢
    exact Subgroup.mul_mem _ hz (ih hh₀ <| by
      rwa [map_mul, MonoidHom.mem_ker.mp (symbolSubgroup_le_ker hz), one_mul] at hker)

/-- Over any field `F`, the Steinberg symbols `{u, v}` (`u, v : Fˣ`) generate
`PaperLib.Algebra.KTheory.AlgebraicK2 F`. -/
theorem closure_range_steinbergSymbol :
    Subgroup.closure (Set.range (Function.uncurry (steinbergSymbol (F := F)))) = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨n, hn, hlow⟩ := SteinbergGroup.exists_gt_mem_lowerIndexSubgroup x.val 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hker : SteinbergGroup.toStableGL F x.val = 1 := MonoidHom.mem_ker.mp x.property
  have hsym : x.val ∈ symbolSubgroup := mem_symbolSubgroup_of_mem_zeroDiag_of_ker m
    (diagSubgroup_le_zeroDiagSubgroup m <| mem_diag_of_mem_monomial_of_perm_one (m + 1)
      (mem_monomial_of_mem_lowerIndex_of_ker hlow hker)
      ⟨fun _ ↦ 1, by rw [hker, monomialUnit_one, map_one]⟩) hker
  have hmap : symbolSubgroup (F := F) =
      (Subgroup.closure (Set.range (Function.uncurry (steinbergSymbol (F := F))))).map
        (AlgebraicK2.subtype F) := by
    rw [MonoidHom.map_closure, symbolSubgroup]; congr 1; ext y; simp [Function.uncurry]
  rw [hmap] at hsym; obtain ⟨y, hy, hyx⟩ := hsym
  exact (AlgebraicK2.subtype_injective F (hyx.trans (AlgebraicK2.subtype_apply x).symm)) ▸ hy

end BruhatAndGeneration

/-! ## Step 4: Steinberg's vanishing theorem for `K₂` of finite fields -/
section FiniteFieldVanishing

/-- **Steinberg's Vanishing Theorem** (Steinberg 1962; Milnor 1971, Corollary 9.9): for every
finite field `F`, the algebraic `K₂` group `PaperLib.Algebra.KTheory.AlgebraicK2 F` is trivial. -/
theorem subsingleton_algebraicK2_of_finite_field_proof (F : Type u) [Field F] [Finite F] :
    Subsingleton (AlgebraicK2 F) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let s : AlgebraicK2 F := steinbergSymbol g g
  have hsym_zpow (a b : ℤ) : steinbergSymbol (g ^ a) (g ^ b) = s ^ (a * b) := by
    let φ₁ : Fˣ →* AlgebraicK2 F :=
      ⟨⟨fun u ↦ steinbergSymbol u (g ^ b), steinbergSymbol_one_left _⟩,
        fun u₁ u₂ ↦ steinbergSymbol_mul_left u₁ u₂ _⟩
    let φ₂ : Fˣ →* AlgebraicK2 F :=
      ⟨⟨steinbergSymbol g, steinbergSymbol_one_right g⟩, steinbergSymbol_mul_right g⟩
    rw [show steinbergSymbol (g ^ a) (g ^ b) = (φ₂ (g ^ b)) ^ a from map_zpow φ₁ g a,
      map_zpow φ₂ g b, ← zpow_mul, mul_comm]; rfl
  have hs_one : s = 1 := by
    by_cases hchar2 : (-1 : F) = 1
    · exact (congrArg (steinbergSymbol g) (Units.ext <| by
        rw [Units.val_neg, ← neg_one_mul, hchar2, one_mul] : (-g : Fˣ) = g)).symm.trans
        (steinbergSymbol_neg_self g)
    · have hord : orderOf (-1 : Fˣ) = 2 :=
        orderOf_eq_prime (by simp) fun h ↦ hchar2 (congrArg Units.val h)
      have hg_nsq : ¬ IsSquare g := by
        rintro ⟨y, hy⟩; obtain ⟨k, hk⟩ := hord ▸ orderOf_dvd_card (G := Fˣ)
        have hord_g : orderOf g = Fintype.card Fˣ := by
          rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
        have hk_pos : 0 < k := by have := Fintype.card_pos (α := Fˣ); omega
        have := Nat.le_of_dvd hk_pos (hord_g ▸ orderOf_dvd_of_pow_eq_one
          (by rw [hy, ← sq, ← pow_mul, ← hk]; exact pow_card_eq_one : g ^ k = 1)); omega
      let sqSet : Finset Fˣ := Finset.univ.filter IsSquare
      let nsqSet : Finset Fˣ := Finset.univ.filter fun x ↦ ¬ IsSquare x
      have hodd {x : Fˣ} (hx : x ∈ nsqSet) {k : ℤ} (hk : g ^ k = x) : ∃ m : ℤ, k = 2 * m + 1 := by
        by_contra h; let m : ℤ := k / 2
        have hm : k = 2 * m := by
          have : k % 2 ≠ 1 := fun h1 ↦ h ⟨(k - 1) / 2, by omega⟩; omega
        exact (Finset.mem_filter.mp hx).2 ⟨g ^ m, by rw [← hk, hm, two_mul, zpow_add]⟩
      have hcard_eq : sqSet.card = nsqSet.card :=
        Finset.card_bij (fun x _ ↦ g * x) (fun x hx ↦ by
          simp only [sqSet, nsqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨a, rfl⟩; rintro ⟨b, hb⟩
          exact hg_nsq ⟨b * a⁻¹, by rw [mul_mul_mul_comm, ← hb]; group⟩)
          (fun _ _ _ _ h ↦ mul_left_cancel h) (fun y hy ↦ by
          obtain ⟨k, hk⟩ := hg y; dsimp only at hk; obtain ⟨m, rfl⟩ := hodd hy hk
          exact ⟨g⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g ^ m, by
            rw [← zpow_add, show m + m = -1 + (2 * m + 1) by ring, zpow_add, zpow_neg_one, hk]⟩⟩,
            mul_inv_cancel_left g y⟩)
      have hex_nsq : ∃ a ∈ nsqSet, ∃ b ∈ nsqSet, (a : F) + (b : F) = 1 := by
        by_contra hnone; push Not at hnone
        have hsub1 : ∀ a ∈ nsqSet, (1 : F) - (a : F) ≠ 0 := fun a ha h0 ↦
          (Finset.mem_filter.mp ha).2 <| (Units.ext (sub_eq_zero.mp h0).symm : a = 1) ▸ ⟨1, by simp⟩
        let img : Finset Fˣ :=
            nsqSet.attach.image fun a ↦ Units.mk0 (1 - (a.val : F)) (hsub1 a.val a.property)
        have himg_sub : img ⊆ sqSet := fun b hb ↦ by
          simp only [img, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hb
          obtain ⟨a, ha, rfl⟩ := hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnsq; exact hnone a ha _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsq⟩)
            (by simp)
        have himg_card : img.card = nsqSet.card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro a₁ a₂ h; apply Subtype.ext; apply Units.ext
          have hv := congrArg Units.val h; simp only [Units.val_mk0] at hv; linear_combination -hv
        have h1_mem : (1 : Fˣ) ∈ img :=
          (Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hcard_eq])).symm ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩
        simp only [img, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1_mem
        obtain ⟨a, _, ha1⟩ := h1_mem
        have hv := congrArg Units.val ha1; simp only [Units.val_mk0, Units.val_one] at hv
        exact a.ne_zero (by linear_combination -hv)
      obtain ⟨a, ha, b, hb, hab⟩ := hex_nsq
      obtain ⟨i, hi⟩ := hg a; dsimp only at hi; obtain ⟨m, rfl⟩ := hodd ha hi
      obtain ⟨j, hj⟩ := hg b; dsimp only at hj; obtain ⟨n, rfl⟩ := hodd hb hj
      have hs2 : s ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]
        exact steinbergSymbol_self_mul_self g
      have hsym1 : steinbergSymbol a b = 1 := steinbergSymbol_eq_one_of_add_eq_one hab
      rwa [← hi, ← hj, hsym_zpow, show (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 by
        ring, zpow_add, zpow_mul, hs2, one_zpow, one_mul, zpow_one] at hsym1
  have htop_bot : (⊤ : Subgroup (AlgebraicK2 F)) = ⊥ := closure_range_steinbergSymbol.symm.trans <|
    by rw [eq_bot_iff, Subgroup.closure_le]; rintro _ ⟨⟨u, v⟩, rfl⟩; obtain ⟨a, rfl⟩ := hg u
       obtain ⟨b, rfl⟩ := hg v
       rw [SetLike.mem_coe, Subgroup.mem_bot, Function.uncurry, hsym_zpow, hs_one, one_zpow]
  exact ⟨fun x y ↦ (Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top x)).trans
    (Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top y)).symm⟩
end FiniteFieldVanishing
end PaperLib.AlgebraicKTheory
end

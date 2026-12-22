module

public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PrimaryCentralizer

import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.LinearAlgebra.Charpoly.Cyclic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Invariant Factors, Rational Canonical Form, and Non-Derogatory Endomorphisms

This module develops the canonical invariant-factor decomposition of linear endomorphisms and square
matrices over an arbitrary field `K`, Chinese Remainder Theorem quotient splittings for polynomial
rings, the Frobenius Rational Canonical Form, and the characterization of non-derogatory
endomorphisms and matrices.

## Main declarations

- `PaperLib.Polynomial.IsInvariantFactorChain`, `PaperLib.Polynomial.quotientSpanMulEquivProd`,
  `PaperLib.Polynomial.quotientSpanProdEquivPi`: divisibility chains `f₁ ∣ ⋯ ∣ fᵣ` of
  positive-degree monic polynomials and `R[X]`-linear Chinese Remainder Theorem quotient splittings.
- `PaperLib.Module.End.IsInvariantFactorDecomp`,
  `PaperLib.Module.End.exists_isInvariantFactorDecomp`,
  `PaperLib.Module.End.IsInvariantFactorDecomp.eq_of_isInvariantFactorDecomp`,
  `PaperLib.Module.End.invariantFactors`: invariant-factor decompositions, existence and uniqueness
  via primary Frobenius recombination, and canonical invariant-factor chains (`charpoly`, `finrank`,
  `minpoly`).
- `PaperLib.Module.End.IsNonderogatory`, `PaperLib.Module.End.isNonderogatory_tfae`: non-derogatory
  endomorphisms, scalar-shift invariance, and four-way equivalence over finite-dimensional vector
  spaces.
- `PaperLib.Matrix.invariantFactors`, `PaperLib.Matrix.isConj_iff_invariantFactors_eq`,
  `PaperLib.Matrix.exists_equiv_isConj_blockDiagonal'_companion_invariantFactors`,
  `PaperLib.Matrix.IsNonderogatory`, `PaperLib.Matrix.IsNonderogatory.exists_isConj_companion`,
  `PaperLib.Matrix.IsNonderogatory.exists_equiv_isConj_companion`: matrix invariant factors,
  similarity classification, Frobenius Rational Canonical Form, and non-derogatory companion
  conjugacy.

## References

* Peter Danchev, Esther García, Miguel Gómez Lozano, *Matrices over finite fields of odd
  characteristic as sums of diagonalizable and square-zero matrices*, arXiv:2507.05762 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix

/-! ### Polynomial invariant-factor chains and Chinese Remainder quotient splittings -/

namespace PaperLib.Polynomial

section InvariantFactorChain

variable {K : Type*} [Field K]

/-- A list `f = [f₁, ..., fᵣ]` in `K[X]` is an invariant-factor chain if every entry is monic of
positive `natDegree` and consecutive entries satisfy `fᵢ ∣ fᵢ₊₁`. -/
@[expose] def IsInvariantFactorChain (f : List K[X]) : Prop :=
  (∀ p ∈ f, p.Monic ∧ 0 < p.natDegree) ∧ f.IsChain (· ∣ ·)

/-- Definitional expansion of `PaperLib.Polynomial.IsInvariantFactorChain`. -/
theorem isInvariantFactorChain_def (f : List K[X]) :
    IsInvariantFactorChain f = ((∀ p ∈ f, p.Monic ∧ 0 < p.natDegree) ∧ f.IsChain (· ∣ ·)) := rfl

@[grind =] theorem isInvariantFactorChain_iff {f : List K[X]} :
    IsInvariantFactorChain f ↔ (∀ p ∈ f, p.Monic ∧ 0 < p.natDegree) ∧ f.IsChain (· ∣ ·) := Iff.rfl

/-- The empty list of polynomials is vacuously an invariant-factor chain. -/
@[simp] theorem isInvariantFactorChain_nil : IsInvariantFactorChain ([] : List K[X]) :=
  ⟨by simp, .nil⟩

/-- `[p]` is an invariant-factor chain iff `p` is monic of positive `natDegree`. -/
@[simp] theorem isInvariantFactorChain_singleton_iff {p : K[X]} :
    IsInvariantFactorChain [p] ↔ p.Monic ∧ 0 < p.natDegree := by simp [isInvariantFactorChain_iff]

/-- Recursive characterization of an invariant-factor chain of length at least `2`. -/
theorem isInvariantFactorChain_cons_cons_iff {p q : K[X]} {l : List K[X]} :
    IsInvariantFactorChain (p :: q :: l) ↔
      p.Monic ∧ 0 < p.natDegree ∧ p ∣ q ∧ IsInvariantFactorChain (q :: l) := by
  simp only [isInvariantFactorChain_iff, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  tauto

/-- Every polynomial in an invariant-factor chain is monic. -/
theorem IsInvariantFactorChain.monic {f : List K[X]} (hf : IsInvariantFactorChain f) {p : K[X]}
    (hp : p ∈ f) : p.Monic := (hf.1 p hp).1

/-- Every polynomial in an invariant-factor chain has positive `natDegree`. -/
theorem IsInvariantFactorChain.natDegree_pos {f : List K[X]} (hf : IsInvariantFactorChain f)
    {p : K[X]} (hp : p ∈ f) : 0 < p.natDegree := (hf.1 p hp).2

/-- In an invariant-factor chain `f`, `i ≤ j` implies `f[i] ∣ f[j]`. -/
theorem IsInvariantFactorChain.dvd_of_le {f : List K[X]} (hf : IsInvariantFactorChain f)
    {i j : Fin f.length} (hij : i ≤ j) : f[i] ∣ f[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_rfl
  · have : IsTrans K[X] (· ∣ ·) := ⟨fun _ _ _ ↦ dvd_trans⟩
    exact List.pairwise_iff_getElem.mp
        (List.isChain_iff_pairwise.mp hf.2) i.val j.val i.isLt j.isLt hlt

/-- The initial entry of a nonempty invariant-factor chain divides every entry of the chain. -/
theorem IsInvariantFactorChain.head_dvd {f : List K[X]} (hf : IsInvariantFactorChain f)
    (hne : f ≠ []) {p : K[X]} (hp : p ∈ f) : f.head hne ∣ p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.head_eq_getElem hne]
  exact hf.dvd_of_le (i := ⟨0, List.length_pos_iff.mpr hne⟩) (j := ⟨i, hi⟩)
    (Fin.mk_le_mk.mpr (Nat.zero_le i))

/-- Every entry of a nonempty invariant-factor chain divides its last entry. -/
theorem IsInvariantFactorChain.dvd_getLast {f : List K[X]} (hf : IsInvariantFactorChain f)
    (hne : f ≠ []) {p : K[X]} (hp : p ∈ f) : p ∣ f.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getLast_eq_getElem hne]
  exact hf.dvd_of_le (i := ⟨i, hi⟩)
    (j := ⟨f.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩)
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- The product of an invariant-factor chain is monic. -/
theorem IsInvariantFactorChain.prod_monic {f : List K[X]} (hf : IsInvariantFactorChain f) :
    f.prod.Monic := by
  induction f with
  | nil => exact monic_one
  | cons p l ih =>
    rw [List.prod_cons]
    exact (hf.monic List.mem_cons_self).mul
      (ih ⟨fun q hq ↦ hf.1 q (List.mem_cons_of_mem p hq), List.IsChain.tail hf.2⟩)

/-- The sum of the degrees in an invariant-factor chain equals the degree of its product. -/
theorem IsInvariantFactorChain.sum_natDegree_eq_natDegree_prod {f : List K[X]}
    (hf : IsInvariantFactorChain f) :
    (f.map _root_.Polynomial.natDegree).sum = f.prod.natDegree := by
  induction f with
  | nil => simp
  | cons p l ih =>
    have hl : IsInvariantFactorChain l :=
      ⟨fun q hq ↦ hf.1 q (List.mem_cons_of_mem p hq), List.IsChain.tail hf.2⟩
    rw [List.map_cons, List.sum_cons, List.prod_cons, ih hl,
      natDegree_mul (hf.monic List.mem_cons_self).ne_zero hl.prod_monic.ne_zero]

end InvariantFactorChain

section CRT

variable {R : Type*} [CommRing R]

private lemma isCoprime_span_singleton {S : Type*} [CommRing S] {a b : S} (h : IsCoprime a b) :
    IsCoprime (Ideal.span ({a} : Set S)) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm u a⟩,
     v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm v b⟩, huv⟩

private lemma prod_dvd_iff_forall_dvd {S ι : Type*} [CommRing S] (s : Finset ι) (P : ι → S)
    (h : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime P)) (x : S) :
    (∏ i ∈ s, P i) ∣ x ↔ ∀ i ∈ s, P i ∣ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) :=
      IsCoprime.prod_right fun i hi ↦ h (Finset.mem_cons_self a t)
        (Finset.mem_cons_of_mem hi) (fun hai ↦ hat (hai ▸ hi))
    rw [Finset.prod_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp, ← ih (h.mono (Finset.subset_cons hat))]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right _ _).trans hab, (dvd_mul_left _ _).trans hab⟩,
      fun ⟨ha, ht⟩ ↦ hcop.mul_dvd ha ht⟩

/-- `R[X]`-linear Chinese Remainder Theorem isomorphism for coprime polynomials `p, q : R[X]`:
`(R[X] ⧸ Ideal.span {p * q}) ≃ₗ[R[X]] (R[X] ⧸ Ideal.span {p}) × (R[X] ⧸ Ideal.span {q})`. -/
@[expose] noncomputable def quotientSpanMulEquivProd {p q : R[X]} (h : IsCoprime p q) :
    (R[X] ⧸ Ideal.span {p * q}) ≃ₗ[R[X]] (R[X] ⧸ Ideal.span {p}) × (R[X] ⧸ Ideal.span {q}) :=
  have hEq : Ideal.span ({p * q} : Set R[X]) = Ideal.span {p} ⊓ Ideal.span {q} := by
    ext x; simp only [Submodule.mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right p q).trans hab, (dvd_mul_left q p).trans hab⟩,
      fun ⟨hp, hq⟩ ↦ h.mul_dvd hp hq⟩
  have hCop : IsCoprime (Ideal.span ({p} : Set R[X])) (Ideal.span {q}) := by
    exact isCoprime_span_singleton h
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfEquivQuotientProd _ _ hCop)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn x fun _ ↦ rfl }

@[simp, grind =] theorem quotientSpanMulEquivProd_mk {p q : R[X]} (h : IsCoprime p q) (g : R[X]) :
    quotientSpanMulEquivProd h (Ideal.Quotient.mk (Ideal.span {p * q}) g) =
      (Ideal.Quotient.mk (Ideal.span {p}) g, Ideal.Quotient.mk (Ideal.span {q}) g) := rfl

/-- `R[X]`-linear Chinese Remainder Theorem isomorphism for a finite family `P : ι → R[X]` of
pairwise coprime polynomials. -/
@[expose] noncomputable def quotientSpanProdEquivPi {ι : Type*} [Fintype ι] {P : ι → R[X]}
    (h : Pairwise (Function.onFun IsCoprime P)) :
    (R[X] ⧸ Ideal.span {∏ i, P i}) ≃ₗ[R[X]] ∀ i : ι, R[X] ⧸ Ideal.span {P i} :=
  have hEq : Ideal.span ({∏ i, P i} : Set R[X]) = ⨅ i, Ideal.span {P i} := by
    ext x; simp only [Ideal.mem_iInf, Ideal.mem_span_singleton]
    simpa using prod_dvd_iff_forall_dvd Finset.univ P (fun _ _ _ _ hij ↦ h hij) x
  have hId : Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span ({P i} : Set R[X])) := by
    exact fun _ _ hij ↦ isCoprime_span_singleton (h hij)
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfRingEquivPiQuotient _ hId)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn x fun _ ↦ rfl }

@[simp, grind =] theorem quotientSpanProdEquivPi_mk_apply {ι : Type*} [Fintype ι] {P : ι → R[X]}
    (h : Pairwise (Function.onFun IsCoprime P)) (g : R[X]) (i : ι) :
    quotientSpanProdEquivPi h (Ideal.Quotient.mk (Ideal.span {∏ j, P j}) g) i =
      Ideal.Quotient.mk (Ideal.span {P i}) g := rfl

end CRT

end PaperLib.Polynomial

/-! ### Invariant-factor decompositions, existence, uniqueness, and canonical laws -/

namespace PaperLib.Module.End

section InvariantFactorDecomp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A list `f : List K[X]` is an *invariant-factor decomposition* of `φ : Module.End K V` if `f` is
an invariant-factor chain and `Module.AEval K V φ` is `K[X]`-linearly isomorphic to
`∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]}`. -/
@[expose] def IsInvariantFactorDecomp (φ : _root_.Module.End K V) (f : List K[X]) : Prop :=
  Polynomial.IsInvariantFactorChain f ∧
    Nonempty (_root_.Module.AEval K V φ ≃ₗ[K[X]] ∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]})

/-- Definitional expansion of `PaperLib.Module.End.IsInvariantFactorDecomp`. -/
theorem isInvariantFactorDecomp_def (φ : _root_.Module.End K V) (f : List K[X]) :
    IsInvariantFactorDecomp φ f =
      (Polynomial.IsInvariantFactorChain f ∧
        Nonempty (_root_.Module.AEval K V φ ≃ₗ[K[X]]
          ∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]})) := rfl

@[grind =] theorem isInvariantFactorDecomp_iff {φ : _root_.Module.End K V} {f : List K[X]} :
    IsInvariantFactorDecomp φ f ↔
      Polynomial.IsInvariantFactorChain f ∧
        Nonempty (_root_.Module.AEval K V φ ≃ₗ[K[X]]
          ∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]}) :=
  Iff.rfl

/-- Extract the underlying `PaperLib.Polynomial.IsInvariantFactorChain` from
`IsInvariantFactorDecomp φ f`. -/
theorem IsInvariantFactorDecomp.isInvariantFactorChain {φ : _root_.Module.End K V} {f : List K[X]}
    (h : IsInvariantFactorDecomp φ f) : Polynomial.IsInvariantFactorChain f := h.1

/-- Chosen `K[X]`-linear isomorphism `Module.AEval K V φ ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {f[i]}`.
-/
@[expose] noncomputable def IsInvariantFactorDecomp.equiv {φ : _root_.Module.End K V}
    {f : List K[X]} (h : IsInvariantFactorDecomp φ f) :
    _root_.Module.AEval K V φ ≃ₗ[K[X]] ∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]} := h.2.some

/-- Induced `K`-linear isomorphism intertwining `φ` with coordinatewise `X`-multiplication. -/
noncomputable def IsInvariantFactorDecomp.linearEquivPi {φ : _root_.Module.End K V} {f : List K[X]}
    (h : IsInvariantFactorDecomp φ f) :
    V ≃ₗ[K] ∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]} :=
  (_root_.Module.AEval.of K V φ).trans (h.equiv.restrictScalars K)

lemma IsInvariantFactorDecomp.linearEquivPi_apply_endo {φ : _root_.Module.End K V} {f : List K[X]}
    (h : IsInvariantFactorDecomp φ f) (v : V) (i : Fin f.length) :
    h.linearEquivPi (φ v) i = Polynomial.mulXLinearMap f[i] (h.linearEquivPi v i) := by
  have hx : _root_.Module.AEval.of K V φ (φ v) = (X : K[X]) • _root_.Module.AEval.of K V φ v :=
    (_root_.Module.AEval.X_smul_of φ v).symm
  change h.equiv (_root_.Module.AEval.of K V φ (φ v)) i =
    (X : K[X]) • h.equiv (_root_.Module.AEval.of K V φ v) i
  rw [hx, map_smul, Pi.smul_apply]

lemma IsInvariantFactorDecomp.linearEquivPi_aeval {φ : _root_.Module.End K V} {f : List K[X]}
    (h : IsInvariantFactorDecomp φ f) (Q : K[X]) (v : V) (i : Fin f.length) :
    h.linearEquivPi (aeval φ Q v) i =
      aeval (Polynomial.mulXLinearMap f[i]) Q (h.linearEquivPi v i) := by
  rw [Polynomial.aeval_mulXLinearMap_apply]
  have hq : _root_.Module.AEval.of K V φ (aeval φ Q v) = Q • _root_.Module.AEval.of K V φ v :=
    _root_.Module.AEval.of_aeval_smul φ Q v
  change h.equiv (_root_.Module.AEval.of K V φ (aeval φ Q v)) i =
    Q • h.equiv (_root_.Module.AEval.of K V φ v) i
  rw [hq, map_smul, Pi.smul_apply]

/-- Invariant-factor decompositions transfer across intertwining `K`-linear equivalences. -/
theorem isInvariantFactorDecomp_of_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {φ₁ : _root_.Module.End K V} {φ₂ : _root_.Module.End K W} (E : V ≃ₗ[K] W)
    (hE : ∀ v, E (φ₁ v) = φ₂ (E v)) (f : List K[X]) :
    IsInvariantFactorDecomp φ₁ f ↔ IsInvariantFactorDecomp φ₂ f := by
  let eAE : _root_.Module.AEval K V φ₁ ≃ₗ[K[X]] _root_.Module.AEval K W φ₂ :=
    LinearEquiv.ofAEval φ₁ (E.trans (_root_.Module.AEval.of K W φ₂)) fun v ↦ by
      change _root_.Module.AEval.of K W φ₂ (E (φ₁ v)) =
        (X : K[X]) • _root_.Module.AEval.of K W φ₂ (E v)
      rw [hE v, _root_.Module.AEval.X_smul_of]; rfl
  exact ⟨fun ⟨hc, ⟨e₁⟩⟩ ↦ ⟨hc, ⟨eAE.symm.trans e₁⟩⟩, fun ⟨hc, ⟨e₂⟩⟩ ↦ ⟨hc, ⟨eAE.trans e₂⟩⟩⟩

/-- Invariant-factor decompositions are invariant under `K`-linear conjugation `E.conj φ`. -/
@[grind =] theorem isInvariantFactorDecomp_conj_iff {W : Type*} [AddCommGroup W] [Module K W]
    (E : V ≃ₗ[K] W) (φ : _root_.Module.End K V) (f : List K[X]) :
    IsInvariantFactorDecomp (E.conj φ) f ↔ IsInvariantFactorDecomp φ f :=
  (isInvariantFactorDecomp_of_linearEquiv E
    (fun v ↦ by rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]) f).symm

/-- An endomorphism `φ` admits the empty invariant-factor decomposition `[]` iff `Subsingleton V`.
-/
@[simp] theorem isInvariantFactorDecomp_nil_iff {φ : _root_.Module.End K V} :
    IsInvariantFactorDecomp φ [] ↔ Subsingleton V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨Polynomial.isInvariantFactorChain_nil, ⟨?_⟩⟩⟩
  · have : Subsingleton (∀ i : Fin ([] : List K[X]).length, K[X] ⧸ Ideal.span {[][i]}) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    exact h.linearEquivPi.injective.subsingleton
  · have : Subsingleton (_root_.Module.AEval K V φ) :=
      (_root_.Module.AEval.of K V φ).symm.injective.subsingleton
    exact { toFun := fun _ i ↦ Fin.elim0 i, invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
            map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
            left_inv := fun x ↦ Subsingleton.elim _ x
            right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }

/-! #### Primary recombination and uniqueness -/

private noncomputable def piProdCurryEquiv (R : Type*) {α β : Type*} [Semiring R]
    (M : α × β → Type*) [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)] :
    (∀ a : α, ∀ b : β, M (a, b)) ≃ₗ[R] ∀ p : α × β, M p :=
  { toFun := fun f p ↦ f p.1 p.2, invFun := fun g a b ↦ g (a, b)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def piSigmaCurryEquiv (R : Type*) {ι : Type*} [Semiring R] {κ : ι → Type*}
    (M : (Σ i, κ i) → Type*) [∀ x, AddCommMonoid (M x)] [∀ x, Module R (M x)] :
    (∀ i : ι, ∀ k : κ i, M ⟨i, k⟩) ≃ₗ[R] ∀ x : Σ i, κ i, M x :=
  { toFun := fun f x ↦ f x.1 x.2, invFun := fun g i k ↦ g ⟨i, k⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def quotSpanPiCongr {R α β : Type*} [CommRing R] (e : α ≃ β)
    {f : α → R} {g : β → R} (hfg : ∀ a, f a = g (e a)) :
    (∀ a : α, R ⧸ Ideal.span {f a}) ≃ₗ[R] ∀ b : β, R ⧸ Ideal.span {g b} :=
  (LinearEquiv.piCongrRight fun a ↦ Submodule.quotEquivOfEq _ _ (by rw [hfg a])).trans
    (LinearEquiv.piCongrLeft R (fun b ↦ R ⧸ Ideal.span {g b}) e)

private noncomputable def piDropSubsingletonEquiv {R α : Type*} [Semiring R] (p : α → Prop)
    [DecidablePred p] {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a : α, M a) ≃ₗ[R] ∀ a : {a // p a}, M a.val where
  toFun f a := f a.val
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ if ha : p a then dite_eq_left ha else
    (dite_eq_right ha).trans ((h0 a ha).elim 0 (f a))
  right_inv _ := funext fun ⟨_, ha⟩ ↦ dite_eq_left ha

/-- **Existence of Invariant Factors**: every linear endomorphism of a finite-dimensional `K`-vector
space admits an invariant-factor decomposition. -/
theorem exists_isInvariantFactorDecomp [FiniteDimensional K V] (φ : _root_.Module.End K V) :
    ∃ f : List K[X], IsInvariantFactorDecomp φ f := by
  classical
  obtain ⟨s, P, e, hprim⟩ := exists_isPrimaryFrobeniusDecomp φ
  let S : Finset K[X] := Finset.univ.image P
  let fib (Q : S) : Type _ := {j : Fin s // P j = Q.val}
  let k (Q : S) : ℕ := Fintype.card (fib Q)
  let e0 (Q : S) : Fin (k Q) ≃ fib Q := (Fintype.equivFin (fib Q)).symm
  let σ (Q : S) : Fin (k Q) ≃ fib Q :=
    (Tuple.sort fun a : Fin (k Q) ↦ e (e0 Q a).val).trans (e0 Q)
  have hmono : ∀ (Q : S) ⦃a b : Fin (k Q)⦄, a ≤ b → e (σ Q a).val ≤ e (σ Q b).val :=
    fun Q ↦ Tuple.monotone_sort (fun a : Fin (k Q) ↦ e (e0 Q a).val)
  let r : ℕ := Finset.univ.sup k
  have hk_le : ∀ Q : S, k Q ≤ r := fun Q ↦ Finset.le_sup (Finset.mem_univ Q)
  let E (i : Fin r) (Q : S) : ℕ :=
    if hi : r - k Q ≤ i.val then e (σ Q ⟨i.val - (r - k Q), by have := i.isLt; omega⟩).val else 0
  have hS_monic : ∀ Q : S, Q.val.Monic := fun Q ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.property; exact hj ▸ hprim.monic j
  have hS_irr : ∀ Q : S, Irreducible Q.val := fun Q ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.property; exact hj ▸ hprim.irreducible j
  let F (i : Fin r) : K[X] := ∏ Q : S, Q.val ^ E i Q
  have hF_monic : ∀ i : Fin r, (F i).Monic := fun i ↦
    monic_prod_of_monic _ _ fun Q _ ↦ (hS_monic Q).pow (E i Q)
  have hF_pos : ∀ i : Fin r, 0 < (F i).natDegree := fun i ↦ by
    have hr_pos : 0 < r := Nat.zero_lt_of_lt i.isLt
    have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : r = 0 := by simp [r, hempty]
      omega
    obtain ⟨Q₀, -, hQ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne k
    have hE₀ : 0 < E i Q₀ := by
      dsimp only [E]; rw [dite_eq_left (by omega : r - k Q₀ ≤ i.val)]; exact hprim.pos _
    have hle := natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ Q₀))
      (hF_monic i).ne_zero
    rw [natDegree_pow] at hle
    exact lt_of_lt_of_le (Nat.mul_pos hE₀ (hS_irr Q₀).natDegree_pos) hle
  have hE_le : ∀ {i i' : Fin r}, i ≤ i' → ∀ Q : S, E i Q ≤ E i' Q := fun {i i'} hii' Q ↦ by
    dsimp only [E]
    by_cases hi : r - k Q ≤ i.val
    · rw [dite_eq_left hi, dite_eq_left (le_trans hi hii')]
      exact hmono Q (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hii' _))
    · rw [dite_eq_right hi]; exact Nat.zero_le _
  let f : List K[X] := List.ofFn F
  have hf_chain : Polynomial.IsInvariantFactorChain f := by
    refine ⟨fun p hp ↦ ?_, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨hF_monic i, hF_pos i⟩
    · simp only [f, List.getElem_ofFn]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦
        pow_dvd_pow Q.val (hE_le (Fin.mk_le_mk.mpr (Nat.le_succ i)) Q)
  have hcop : ∀ i : Fin r, Pairwise (Function.onFun IsCoprime fun Q : S ↦ Q.val ^ E i Q) :=
    fun i Q₁ Q₂ hne ↦ Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hS_monic Q₁) (hS_irr Q₁) (hS_monic Q₂) (hS_irr Q₂) (Subtype.coe_ne_coe.mpr hne) _ _
  let eCRT : (∀ i : Fin r, K[X] ⧸ Ideal.span {F i}) ≃ₗ[K[X]]
      ∀ p : Fin r × S, K[X] ⧸ Ideal.span {p.2.val ^ E p.1 p.2} :=
    (LinearEquiv.piCongrRight fun i ↦ Polynomial.quotientSpanProdEquivPi (hcop i)).trans
      (piProdCurryEquiv K[X] fun p : Fin r × S ↦ K[X] ⧸ Ideal.span {p.2.val ^ E p.1 p.2})
  let Active := {p : Fin r × S // r - k p.2 ≤ p.1.val}
  have hsub0 : ∀ p : Fin r × S, ¬ (r - k p.2 ≤ p.1.val) →
      Subsingleton (K[X] ⧸ Ideal.span {p.2.val ^ E p.1 p.2}) := fun p hp ↦ by
    have h0 : E p.1 p.2 = 0 := dite_eq_right hp
    have htop : Ideal.span ({p.2.val ^ E p.1 p.2} : Set K[X]) = ⊤ := by
      rw [h0, pow_zero, Ideal.span_singleton_one]
    exact ⟨fun x y ↦ by
      obtain ⟨qx, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨qy, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm⟩
  let τ : Active ≃ Fin s :=
    { toFun := fun ⟨p, _⟩ ↦ (σ p.2 ⟨p.1.val - (r - k p.2), by omega⟩).val
      invFun := fun j ↦
        let Q : S := ⟨P j, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩
        let a : Fin (k Q) := (σ Q).symm ⟨j, rfl⟩
        ⟨(⟨(r - k Q) + a.val, by have := hk_le Q; omega⟩, Q), Nat.le_add_right _ _⟩
      left_inv := fun ⟨⟨i, Q⟩, hp⟩ ↦ by
        dsimp only at hp
        have hjQ : (⟨P (σ Q ⟨i.val - (r - k Q), by omega⟩).val,
            Finset.mem_image_of_mem P (Finset.mem_univ _)⟩ : S) = Q :=
          Subtype.ext (σ Q ⟨i.val - (r - k Q), by omega⟩).property
        refine Subtype.ext (Prod.ext (Fin.ext ?_) hjQ)
        have hstep : ∀ (Q' : S) (_ : Q' = Q) (hj : P (σ Q ⟨i.val - (r - k Q), by omega⟩).val =
            Q'.val),
            (r - k Q') + ((σ Q').symm ⟨(σ Q ⟨i.val - (r - k Q), by omega⟩).val, hj⟩).val =
                i.val := by
          intro Q' hQQ' hj; subst Q'
          change (r - k Q) + ((σ Q).symm (σ Q ⟨i.val - (r - k Q), _⟩)).val = i.val
          rw [(σ Q).symm_apply_apply, Nat.add_sub_of_le hp]
        exact hstep _ hjQ rfl
      right_inv := fun j ↦ by
        let Q : S := ⟨P j, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩
        let a : Fin (k Q) := (σ Q).symm ⟨j, rfl⟩
        change (σ Q ⟨(r - k Q) + a.val - (r - k Q), _⟩).val = j
        have ha : (⟨(r - k Q) + a.val - (r - k Q), by have := hk_le Q; omega⟩ : Fin (k Q)) = a :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [ha]; exact congrArg Subtype.val ((σ Q).apply_symm_apply ⟨j, rfl⟩) }
  have hτ_eq : ∀ u : Active, u.val.2.val ^ E u.val.1 u.val.2 = P (τ u) ^ e (τ u) := fun ⟨p, hp⟩ ↦
    congrArg₂ (· ^ ·) (σ p.2 ⟨p.1.val - (r - k p.2), by omega⟩).property.symm (dite_eq_left hp)
  let ePack := (piDropSubsingletonEquiv (fun p : Fin r × S ↦ r - k p.2 ≤ p.1.val) hsub0).trans
    (quotSpanPiCongr τ (g := fun j ↦ P j ^ e j) hτ_eq)
  let eFinList := quotSpanPiCongr (R := K[X])
    (finCongr List.length_ofFn : Fin f.length ≃ Fin r) (f := fun i : Fin f.length ↦ f[i])
    (g := F) (fun i ↦ by simp only [f, Fin.getElem_fin, List.getElem_ofFn]; rfl)
  exact ⟨f, hf_chain, ⟨hprim.equiv.trans (ePack.symm.trans (eCRT.symm.trans eFinList.symm))⟩⟩

private lemma prod_toFinset_normalizedFactors_eq [DecidableEq K] {q : K[X]} (hq : q.Monic) :
    (∏ p : (UniqueFactorizationMonoid.normalizedFactors q).toFinset,
      p.val ^ (UniqueFactorizationMonoid.normalizedFactors q).count p.val) = q := by
  have h1 := Finset.prod_coe_sort (UniqueFactorizationMonoid.normalizedFactors q).toFinset
    (fun p ↦ p ^ (UniqueFactorizationMonoid.normalizedFactors q).count p)
  rw [h1, ← Finset.prod_multiset_count]
  simpa [hq.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors q

private lemma exists_primaryFrobeniusDecomp_of_indexed_factors [DecidableEq K]
    {φ : _root_.Module.End K V} {f : List K[X]} (h : IsInvariantFactorDecomp φ f)
    (κ : Fin f.length → Type*) [∀ i, Fintype (κ i)]
    (q : ∀ i : Fin f.length, κ i → K[X]) (c : ∀ i : Fin f.length, κ i → ℕ)
    (hmem : ∀ (i : Fin f.length) (x : κ i), Irreducible (q i x) ∧ (q i x).Monic)
    (hc_pos : ∀ (i : Fin f.length) (x : κ i), 0 < c i x)
    (hq_inj : ∀ i : Fin f.length, Function.Injective (q i))
    (hprod : ∀ i : Fin f.length, f[i.val] = ∏ x : κ i, q i x ^ c i x) :
    ∃ (s : ℕ) (P : Fin s → K[X]) (e : Fin s → ℕ),
      IsPrimaryFrobeniusDecomp φ P e ∧
      (∀ (Q : K[X]) (m : ℕ),
        (Multiset.ofList (List.ofFn fun j ↦ (P j, e j))).count (Q, m) =
          Fintype.card {u : Σ i : Fin f.length, κ i // q u.1 u.2 = Q ∧ c u.1 u.2 = m}) := by
  classical
  have hcop : ∀ i : Fin f.length, Pairwise (Function.onFun IsCoprime fun x : κ i ↦ q i x ^ c i x) :=
    fun i x₁ x₂ hne ↦ Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmem i x₁).2 (hmem i x₁).1 (hmem i x₂).2 (hmem i x₂).1 ((hq_inj i).ne hne) _ _
  have hspan : ∀ i : Fin f.length,
      Ideal.span ({f[i]} : Set K[X]) = Ideal.span {∏ x : κ i, q i x ^ c i x} := fun i ↦ by
    rw [Fin.getElem_fin, hprod i]
  let Idx := Σ i : Fin f.length, κ i
  let s : ℕ := Fintype.card Idx
  let eIdx : Fin s ≃ Idx := (Fintype.equivFin Idx).symm
  let P (j : Fin s) : K[X] := q (eIdx j).1 (eIdx j).2
  let e (j : Fin s) : ℕ := c (eIdx j).1 (eIdx j).2
  let eReidx : (∀ u : Idx, K[X] ⧸ Ideal.span {q u.1 u.2 ^ c u.1 u.2}) ≃ₗ[K[X]]
      ∀ j : Fin s, K[X] ⧸ Ideal.span {P j ^ e j} :=
    quotSpanPiCongr eIdx.symm (fun u ↦ by
      dsimp only [P, e]; rw [eIdx.apply_symm_apply])
  let e1 : (∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]}) ≃ₗ[K[X]]
      ∀ j : Fin s, K[X] ⧸ Ideal.span {P j ^ e j} :=
    (LinearEquiv.piCongrRight fun i ↦
      (Submodule.quotEquivOfEq _ _ (hspan i)).trans
        (Polynomial.quotientSpanProdEquivPi (hcop i))).trans
      ((piSigmaCurryEquiv K[X] fun u : Idx ↦ K[X] ⧸ Ideal.span {q u.1 u.2 ^ c u.1 u.2}).trans
        eReidx)
  refine ⟨s, P, e, ⟨fun j ↦ (hmem _ _).2, fun j ↦ (hmem _ _).1, fun j ↦ hc_pos _ _,
    ⟨h.equiv.trans e1⟩⟩, fun Q m ↦ ?_⟩
  rw [Multiset.coe_count, List.count_ofFn, ← Fintype.card_subtype]
  exact Fintype.card_congr
    (Equiv.subtypeEquiv eIdx fun j ↦ by simp only [P, e, Prod.mk.injEq])

/-- **Uniqueness of Invariant Factors**: any two invariant-factor decompositions of `φ` are equal.
-/
theorem IsInvariantFactorDecomp.eq_of_isInvariantFactorDecomp {φ : _root_.Module.End K V}
    {f₁ f₂ : List K[X]} (h₁ : IsInvariantFactorDecomp φ f₁) (h₂ : IsInvariantFactorDecomp φ f₂) :
    f₁ = f₂ := by
  classical
  have mkPrim : ∀ {f : List K[X]} (hf : IsInvariantFactorDecomp φ f),
      ∃ (s : ℕ) (P : Fin s → K[X]) (e : Fin s → ℕ),
        IsPrimaryFrobeniusDecomp φ P e ∧
        ∀ (Q : K[X]) (m : ℕ), 0 < m →
          (Multiset.ofList (List.ofFn fun j ↦ (P j, e j))).count (Q, m) =
            (List.ofFn fun i : Fin f.length ↦
              (UniqueFactorizationMonoid.normalizedFactors f[i]).count Q).count m := by
    intro f hf
    let κ (i : Fin f.length) : Type _ := (UniqueFactorizationMonoid.normalizedFactors f[i]).toFinset
    let c (i : Fin f.length) (x : κ i) : ℕ :=
      (UniqueFactorizationMonoid.normalizedFactors f[i]).count x.val
    obtain ⟨s, P, e, hprim, hcnt⟩ := exists_primaryFrobeniusDecomp_of_indexed_factors hf κ
      (fun _ x ↦ x.val) c
      (fun i x ↦ by
        have hm := (_root_.Polynomial.mem_normalizedFactors_iff
          (hf.isInvariantFactorChain.monic (List.getElem_mem i.isLt)).ne_zero).mp
          (Multiset.mem_toFinset.mp x.property)
        exact ⟨hm.1, hm.2.1⟩)
      (fun _ x ↦ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp x.property))
      (fun _ ↦ Subtype.val_injective)
      (fun i ↦ (prod_toFinset_normalizedFactors_eq
        (hf.isInvariantFactorChain.monic (List.getElem_mem i.isLt))).symm)
    refine ⟨s, P, e, hprim, fun Q m hm ↦ (hcnt Q m).trans ?_⟩
    rw [List.count_ofFn, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨i, x⟩, hx⟩ ↦ ⟨i, hx.1 ▸ hx.2⟩
        invFun := fun ⟨i, hi⟩ ↦
          ⟨⟨i, ⟨Q, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hi ▸ hm))⟩⟩, ⟨rfl, hi⟩⟩
        left_inv := fun ⟨⟨i, ⟨x, hxS⟩⟩, hx⟩ ↦ by rcases hx with ⟨rfl, _⟩; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  obtain ⟨s₁, P₁, e₁, hp₁, hc₁⟩ := mkPrim h₁
  obtain ⟨s₂, P₂, e₂, hp₂, hc₂⟩ := mkPrim h₂
  have hmeq := hp₁.multiset_eq hp₂
  let L₁ (Q : K[X]) : List ℕ :=
    List.ofFn fun i : Fin f₁.length ↦ (UniqueFactorizationMonoid.normalizedFactors f₁[i]).count Q
  let L₂ (Q : K[X]) : List ℕ :=
    List.ofFn fun j : Fin f₂.length ↦ (UniqueFactorizationMonoid.normalizedFactors f₂[j]).count Q
  have hcount_pos : ∀ (Q : K[X]) {m : ℕ}, 0 < m → (L₁ Q).count m = (L₂ Q).count m :=
    fun Q {m} hm ↦ by rw [← hc₁ Q m hm, ← hc₂ Q m hm, hmeq]
  have hperm_pos : ∀ Q : K[X], ((L₁ Q).filter (· > 0)).Perm ((L₂ Q).filter (· > 0)) := fun Q ↦ by
    rw [List.perm_iff_count]; intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [List.count_eq_zero.mpr (by simp), List.count_eq_zero.mpr (by simp)]
    · rw [List.count_filter (by simpa using hm), List.count_filter (by simpa using hm),
        hcount_pos Q hm]
  have hlen_le : ∀ {a b : List K[X]} (ha : Polynomial.IsInvariantFactorChain a)
      (hfilter : ∀ Q : K[X],
        ((List.ofFn fun i : Fin a.length ↦
            (UniqueFactorizationMonoid.normalizedFactors a[i]).count Q).filter (· > 0)).length =
        ((List.ofFn fun j : Fin b.length ↦
            (UniqueFactorizationMonoid.normalizedFactors b[j]).count Q).filter (· > 0)).length),
      a.length ≤ b.length := by
    intro a b ha hfilter
    rcases Nat.eq_zero_or_pos a.length with h0 | hpos
    · omega
    · obtain ⟨Q, hQ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors
        (ha.monic (List.getElem_mem hpos)).ne_zero
        (not_isUnit_of_natDegree_pos a[0] (ha.natDegree_pos (List.getElem_mem hpos)))
      have hall : ∀ x ∈ (List.ofFn fun i : Fin a.length ↦
          (UniqueFactorizationMonoid.normalizedFactors a[i]).count Q), decide (x > 0) = true := by
        intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (ha.monic (List.getElem_mem hpos)).ne_zero
          (ha.monic (List.getElem_mem i.isLt)).ne_zero).mp
          (ha.dvd_of_le (i := ⟨0, hpos⟩) (j := i) (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
        exact decide_eq_true (lt_of_lt_of_le (Multiset.count_pos.mpr hQ)
          (Multiset.count_le_of_le Q hle))
      have hlen_eq := hfilter Q
      rw [List.filter_eq_self.mpr hall, List.length_ofFn] at hlen_eq
      exact hlen_eq.trans_le ((List.length_filter_le _ _).trans (by simp))
  have hlen : f₁.length = f₂.length := le_antisymm
    (hlen_le h₁.isInvariantFactorChain fun Q ↦ (hperm_pos Q).length_eq)
    (hlen_le h₂.isInvariantFactorChain fun Q ↦ (hperm_pos Q).symm.length_eq)
  have hcount_zero : ∀ Q : K[X], (L₁ Q).count 0 = (L₂ Q).count 0 := fun Q ↦ by
    have hsplit : ∀ L : List ℕ, L.length = L.count 0 + (L.filter (· > 0)).length := fun L ↦ by
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.count_cons, List.filter_cons]
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · simp [ih]; omega
        · have hx0 : (x == 0) = false := beq_eq_false_iff_ne.mpr hx.ne'
          simp [ih, hx, hx0]; omega
    have h1 := hsplit (L₁ Q); have h2 := hsplit (L₂ Q)
    have hl1 : (L₁ Q).length = f₁.length := List.length_ofFn
    have hl2 : (L₂ Q).length = f₂.length := List.length_ofFn
    have hfp := (hperm_pos Q).length_eq; omega
  have hpair : ∀ {f : List K[X]} (hf : Polynomial.IsInvariantFactorChain f) (Q : K[X]),
      (List.ofFn fun i : Fin f.length ↦
        (UniqueFactorizationMonoid.normalizedFactors f[i]).count Q).Pairwise (· ≤ ·) := by
    intro f hf Q; rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
    exact Multiset.count_le_of_le Q
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hf.monic (List.getElem_mem hi)).ne_zero (hf.monic (List.getElem_mem hj)).ne_zero).mp
        (hf.dvd_of_le (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.mk_le_mk.mpr hij.le)))
  have hL_eq : ∀ Q : K[X], L₁ Q = L₂ Q := fun Q ↦
    (List.perm_iff_count.mpr fun m ↦ Nat.eq_zero_or_pos m |>.elim
      (fun hm0 ↦ hm0 ▸ hcount_zero Q) (fun hm ↦ hcount_pos Q hm)).eq_of_pairwise
      (fun _ _ _ _ ↦ le_antisymm) (hpair h₁.isInvariantFactorChain Q)
      (hpair h₂.isInvariantFactorChain Q)
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hnf : UniqueFactorizationMonoid.normalizedFactors f₁[i] =
      UniqueFactorizationMonoid.normalizedFactors f₂[i] := by
    ext Q; simpa [L₁, L₂, hi₁, hi₂] using congrArg (fun L : List ℕ ↦ L[i]?) (hL_eq Q)
  have hp₁_eq := leadingCoeff_mul_prod_normalizedFactors f₁[i]
  have hp₂_eq := leadingCoeff_mul_prod_normalizedFactors f₂[i]
  rw [(h₁.isInvariantFactorChain.monic (List.getElem_mem hi₁)).leadingCoeff, map_one, one_mul]
    at hp₁_eq
  rw [(h₂.isInvariantFactorChain.monic (List.getElem_mem hi₂)).leadingCoeff, map_one, one_mul]
    at hp₂_eq
  rw [← hp₁_eq, ← hp₂_eq, hnf]

/-- Every endomorphism of a finite-dimensional `K`-vector space admits a unique invariant-factor
decomposition. -/
theorem existsUnique_isInvariantFactorDecomp [FiniteDimensional K V] (φ : _root_.Module.End K V) :
    ∃! f : List K[X], IsInvariantFactorDecomp φ f :=
  let ⟨f, hf⟩ := exists_isInvariantFactorDecomp φ
  ⟨f, hf, fun _ hf' ↦ hf'.eq_of_isInvariantFactorDecomp hf⟩

/-! #### Companion block-diagonal intertwining and canonical invariant factors -/

private noncomputable def piSigmaFunLinearEquiv (R : Type*) {ι : Type*} [Semiring R]
    (m : ι → Type*) : (∀ i : ι, m i → R) ≃ₗ[R] ((Σ i : ι, m i) → R) :=
  piSigmaCurryEquiv R fun _ : Σ i : ι, m i ↦ R

private lemma conj_piSigmaFunLinearEquiv_piMap_mulVecLin {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (M : ∀ i : ι, Matrix (m i) (m i) R) :
    (piSigmaFunLinearEquiv R m).conj (LinearMap.piMap fun i ↦ Matrix.mulVecLin (M i)) =
      Matrix.toLin' (Matrix.blockDiagonal' M) := by
  refine LinearMap.ext fun v ↦ funext fun ⟨i, j⟩ ↦ ?_
  change (M i *ᵥ fun k ↦ v ⟨i, k⟩) j = (Matrix.blockDiagonal' M *ᵥ v) ⟨i, j⟩
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sigma,
    Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · exact fun i' _ hii' ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hii'.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Any invariant-factor decomposition `f` of `φ` yields a `K`-linear equivalence
`V ≃ₗ[K] ((Σ i : Fin f.length, Fin f[i].natDegree) → K)` conjugating `φ` to the block-diagonal
matrix of Frobenius companion matrices of `f[i]`. -/
noncomputable def IsInvariantFactorDecomp.companionBlockLinearEquiv {φ : _root_.Module.End K V}
    {f : List K[X]} (h : IsInvariantFactorDecomp φ f) :
    V ≃ₗ[K] ((Σ i : Fin f.length, Fin f[i].natDegree) → K) :=
  h.linearEquivPi.trans <|
    (LinearEquiv.piCongrRight fun i ↦
      Polynomial.quotientSpanEquivFin
        (h.isInvariantFactorChain.monic (List.getElem_mem i.isLt))).trans
      (piSigmaFunLinearEquiv K fun i : Fin f.length ↦ Fin f[i].natDegree)

lemma IsInvariantFactorDecomp.companionBlockLinearEquiv_apply {φ : _root_.Module.End K V}
    {f : List K[X]} (h : IsInvariantFactorDecomp φ f) (v : V) (i : Fin f.length)
    (j : Fin f[i].natDegree) :
    h.companionBlockLinearEquiv v ⟨i, j⟩ =
      Polynomial.quotientSpanEquivFin
        (h.isInvariantFactorChain.monic (List.getElem_mem i.isLt))
        (h.linearEquivPi v i) j := by rfl

theorem IsInvariantFactorDecomp.conj_companionBlockLinearEquiv {φ : _root_.Module.End K V}
    {f : List K[X]} (h : IsInvariantFactorDecomp φ f) :
    h.companionBlockLinearEquiv.conj φ =
      Matrix.toLin' (Matrix.blockDiagonal' fun i : Fin f.length ↦
        Matrix.companion f[i].natDegree f[i]) := by
  let eQ := LinearEquiv.piCongrRight fun i : Fin f.length ↦
    Polynomial.quotientSpanEquivFin (h.isInvariantFactorChain.monic (List.getElem_mem i.isLt))
  let eS := piSigmaFunLinearEquiv K fun i : Fin f.length ↦ Fin f[i].natDegree
  have h1 : h.linearEquivPi.conj φ =
      LinearMap.piMap fun i : Fin f.length ↦ Polynomial.mulXLinearMap f[i] :=
    LinearMap.ext fun g ↦ funext fun i ↦ by
      rw [LinearEquiv.conj_apply_apply, h.linearEquivPi_apply_endo,
        h.linearEquivPi.apply_symm_apply, LinearMap.coe_piMap, Pi.map_apply]
  have h2 : eQ.conj (LinearMap.piMap fun i : Fin f.length ↦ Polynomial.mulXLinearMap f[i]) =
      LinearMap.piMap fun i : Fin f.length ↦
        Matrix.mulVecLin (Matrix.companion f[i].natDegree f[i]) :=
    LinearMap.ext fun g ↦ funext fun i ↦ by
      let hm : f[i].Monic := h.isInvariantFactorChain.monic (List.getElem_mem i.isLt)
      change (Polynomial.quotientSpanEquivFin hm).conj (Polynomial.mulXLinearMap f[i]) (g i) = _
      rw [Polynomial.conj_quotientSpanEquivFin_mulXLinearMap hm, LinearMap.coe_piMap, Pi.map_apply]
  have hcomp : h.companionBlockLinearEquiv.conj φ = eS.conj (eQ.conj (h.linearEquivPi.conj φ)) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hcomp, h1, h2, conj_piSigmaFunLinearEquiv_piMap_mulVecLin]

private lemma aeval_eq_zero_iff_forall_dvd_of_isInvariantFactorDecomp {φ : _root_.Module.End K V}
    {f : List K[X]} (h : IsInvariantFactorDecomp φ f) (Q : K[X]) :
    aeval φ Q = 0 ↔ ∀ i : Fin f.length, f[i] ∣ Q := by
  refine ⟨fun h0 i ↦ ?_, fun hdvd ↦ LinearMap.ext fun v ↦ ?_⟩
  · let v : V := h.linearEquivPi.symm (Pi.single i 1)
    have hv := h.linearEquivPi_aeval Q v i
    rw [h0, LinearMap.zero_apply, map_zero, Pi.zero_apply, Polynomial.aeval_mulXLinearMap_apply,
      h.linearEquivPi.apply_symm_apply, Pi.single_eq_same] at hv
    change (0 : K[X] ⧸ Ideal.span {f[i]}) = Ideal.Quotient.mk (Ideal.span {f[i]}) (Q * 1) at hv
    rw [mul_one] at hv
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv.symm)
  · apply h.linearEquivPi.injective; ext i
    rw [LinearMap.zero_apply, map_zero, Pi.zero_apply, h.linearEquivPi_aeval,
      Polynomial.aeval_mulXLinearMap_apply]
    obtain ⟨R, hR⟩ := Ideal.Quotient.mk_surjective (h.linearEquivPi v i)
    rw [← hR]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (hdvd i) R))

section FiniteDimensional

variable [FiniteDimensional K V]

/-- The canonical invariant-factor chain `[f₁, ..., fᵣ]` (`f₁ ∣ ⋯ ∣ fᵣ`, monic of positive degree)
of a linear endomorphism `φ : Module.End K V` on a finite-dimensional `K`-vector space `V`. -/
@[expose] noncomputable def invariantFactors (φ : _root_.Module.End K V) : List K[X] :=
  (exists_isInvariantFactorDecomp φ).choose

/-- Definitional unfolding of `PaperLib.Module.End.invariantFactors`. -/
theorem invariantFactors_def (φ : _root_.Module.End K V) :
    invariantFactors φ = (exists_isInvariantFactorDecomp φ).choose := rfl

/-- `invariantFactors φ` forms an invariant-factor decomposition of `φ`. -/
theorem isInvariantFactorDecomp_invariantFactors (φ : _root_.Module.End K V) :
    IsInvariantFactorDecomp φ (invariantFactors φ) :=
  (exists_isInvariantFactorDecomp φ).choose_spec

/-- `invariantFactors φ` is an invariant-factor chain in `K[X]`. -/
theorem isInvariantFactorChain_invariantFactors (φ : _root_.Module.End K V) :
    Polynomial.IsInvariantFactorChain (invariantFactors φ) :=
  (isInvariantFactorDecomp_invariantFactors φ).isInvariantFactorChain

/-- `invariantFactors φ` equals `f` if and only if `f` is an invariant-factor decomposition of `φ`.
-/
theorem invariantFactors_eq_iff {φ : _root_.Module.End K V} {f : List K[X]} :
    invariantFactors φ = f ↔ IsInvariantFactorDecomp φ f :=
  ⟨fun h ↦ h ▸ isInvariantFactorDecomp_invariantFactors φ,
   fun h ↦ (isInvariantFactorDecomp_invariantFactors φ).eq_of_isInvariantFactorDecomp h⟩

/-- Intertwining `K`-linear equivalences preserve `PaperLib.Module.End.invariantFactors`. -/
theorem invariantFactors_congr {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {φ₁ : _root_.Module.End K V} {φ₂ : _root_.Module.End K W} (E : V ≃ₗ[K] W)
    (hE : ∀ v, E (φ₁ v) = φ₂ (E v)) :
    invariantFactors φ₁ = invariantFactors φ₂ :=
  invariantFactors_eq_iff.mpr <|
    (isInvariantFactorDecomp_of_linearEquiv E hE _).mpr
      (isInvariantFactorDecomp_invariantFactors φ₂)

/-- `PaperLib.Module.End.invariantFactors` is invariant under conjugation by any `K`-linear
equivalence. -/
@[simp, grind =]
theorem invariantFactors_conj {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (E : V ≃ₗ[K] W) (φ : _root_.Module.End K V) :
    invariantFactors (E.conj φ) = invariantFactors φ :=
  invariantFactors_eq_iff.mpr
    ((isInvariantFactorDecomp_conj_iff E φ _).mpr (isInvariantFactorDecomp_invariantFactors φ))

/-- Two linear endomorphisms of finite-dimensional `K`-vector spaces are conjugate by a `K`-linear
equivalence if and only if their invariant-factor chains coincide. -/
theorem exists_conj_eq_iff_invariantFactors_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {φ₁ : _root_.Module.End K V} {φ₂ : _root_.Module.End K W} :
    (∃ E : V ≃ₗ[K] W, E.conj φ₁ = φ₂) ↔ invariantFactors φ₁ = invariantFactors φ₂ := by
  refine ⟨fun ⟨E, hE⟩ ↦ (hE ▸ invariantFactors_conj E φ₁).symm, fun heq ↦ ?_⟩
  have h₁ := isInvariantFactorDecomp_invariantFactors φ₁
  have h₂ : IsInvariantFactorDecomp φ₂ (invariantFactors φ₁) :=
    invariantFactors_eq_iff.mp heq.symm
  let eAE : _root_.Module.AEval K V φ₁ ≃ₗ[K[X]] _root_.Module.AEval K W φ₂ :=
    h₁.equiv.trans h₂.equiv.symm
  let E : V ≃ₗ[K] W :=
    (_root_.Module.AEval.of K V φ₁).trans
      ((eAE.restrictScalars K).trans (_root_.Module.AEval.of K W φ₂).symm)
  refine ⟨E, LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := E.surjective w
  rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
  have hx : _root_.Module.AEval.of K V φ₁ (φ₁ v) =
      (X : K[X]) • _root_.Module.AEval.of K V φ₁ v :=
    (_root_.Module.AEval.X_smul_of φ₁ v).symm
  change (_root_.Module.AEval.of K W φ₂).symm (eAE (_root_.Module.AEval.of K V φ₁ (φ₁ v))) =
    φ₂ ((_root_.Module.AEval.of K W φ₂).symm (eAE (_root_.Module.AEval.of K V φ₁ v)))
  rw [hx, map_smul, _root_.Module.AEval.of_symm_X_smul]; rfl

/-- `invariantFactors φ = []` if and only if `V` is a subsingleton. -/
@[simp] theorem invariantFactors_eq_nil_iff {φ : _root_.Module.End K V} :
    invariantFactors φ = [] ↔ Subsingleton V := by
  rw [invariantFactors_eq_iff, isInvariantFactorDecomp_nil_iff]

/-- The product of `invariantFactors φ` equals the characteristic polynomial `φ.charpoly`. -/
@[simp] theorem prod_invariantFactors_eq_charpoly (φ : _root_.Module.End K V) :
    (invariantFactors φ).prod = φ.charpoly := by
  have h := isInvariantFactorDecomp_invariantFactors φ
  have hc := congrArg LinearMap.charpoly h.conj_companionBlockLinearEquiv
  rw [LinearEquiv.charpoly_conj] at hc
  change φ.charpoly = (Matrix.mulVecLin (Matrix.blockDiagonal' fun i :
    Fin (invariantFactors φ).length ↦ Matrix.companion (invariantFactors φ)[i].natDegree
      (invariantFactors φ)[i])).charpoly at hc
  rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_blockDiagonal'] at hc
  rw [hc, ← Fin.prod_univ_getElem (invariantFactors φ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hm := h.isInvariantFactorChain.monic (List.getElem_mem i.isLt)
  rw [Fin.getElem_fin, Matrix.charpoly_companion hm (degree_eq_natDegree hm.ne_zero)]

/-- The sum of the degrees of `invariantFactors φ` equals `Module.finrank K V`. -/
@[simp] theorem sum_natDegree_invariantFactors_eq_finrank (φ : _root_.Module.End K V) :
    ((invariantFactors φ).map _root_.Polynomial.natDegree).sum = _root_.Module.finrank K V := by
  rw [(isInvariantFactorChain_invariantFactors φ).sum_natDegree_eq_natDegree_prod,
    prod_invariantFactors_eq_charpoly φ, φ.charpoly_natDegree]

/-- When `invariantFactors φ ≠ []`, its last entry equals `minpoly K φ`. -/
theorem getLast_invariantFactors_eq_minpoly {φ : _root_.Module.End K V}
    (hne : invariantFactors φ ≠ []) :
    (invariantFactors φ).getLast hne = minpoly K φ := by
  have h := isInvariantFactorDecomp_invariantFactors φ
  have hf := h.isInvariantFactorChain
  have hlast_dvd_min : (invariantFactors φ).getLast hne ∣ minpoly K φ := by
    have hall := (aeval_eq_zero_iff_forall_dvd_of_isInvariantFactorDecomp h (minpoly K φ)).mp
      (minpoly.aeval K φ)
    rw [List.getLast_eq_getElem hne]
    exact hall ⟨(invariantFactors φ).length - 1,
      Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩
  have hmin_dvd_last : minpoly K φ ∣ (invariantFactors φ).getLast hne :=
    minpoly.dvd K φ <|
      (aeval_eq_zero_iff_forall_dvd_of_isInvariantFactorDecomp h
        ((invariantFactors φ).getLast hne)).mpr fun i ↦ hf.dvd_getLast hne (List.getElem_mem i.isLt)
  exact eq_of_monic_of_associated (hf.monic (List.getLast_mem hne))
    (minpoly.monic (LinearMap.isIntegral φ)) (associated_of_dvd_dvd hlast_dvd_min hmin_dvd_last)

private lemma list_getLastD_eq_getLast {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []), l.getLastD d = l.getLast hl
  | [], _, hl => (hl rfl).elim
  | [_], _, _ => rfl
  | _ :: b :: rest, d, _ => list_getLastD_eq_getLast (b :: rest) d (List.cons_ne_nil b rest)

/-- Unconditionally (including `dim_K V = 0`), `(invariantFactors φ).getLastD 1 = minpoly K φ`. -/
theorem getLastD_invariantFactors_eq_minpoly (φ : _root_.Module.End K V) :
    (invariantFactors φ).getLastD 1 = minpoly K φ := by
  by_cases hne : invariantFactors φ = []
  · have : Subsingleton V := invariantFactors_eq_nil_iff.mp hne
    have : Subsingleton (_root_.Module.End K V) := inferInstance
    rw [hne, List.getLastD_nil, minpoly.subsingleton K φ]
  · rw [list_getLastD_eq_getLast _ _ hne, getLast_invariantFactors_eq_minpoly hne]

/-- Simp-normal form of `PaperLib.Module.End.getLastD_invariantFactors_eq_minpoly` via
`getLast?.getD 1`. -/
@[simp] theorem getLast?_getD_invariantFactors_eq_minpoly (φ : _root_.Module.End K V) :
    (invariantFactors φ).getLast?.getD 1 = minpoly K φ := by
  simpa only [List.getLastD_eq_getLast?] using getLastD_invariantFactors_eq_minpoly φ

/-- The initial invariant factor of `φ` divides every invariant factor of `φ`. -/
theorem head_invariantFactors_dvd {φ : _root_.Module.End K V} (hne : invariantFactors φ ≠ [])
    {p : K[X]} (hp : p ∈ invariantFactors φ) :
    (invariantFactors φ).head hne ∣ p :=
  (isInvariantFactorChain_invariantFactors φ).head_dvd hne hp

/-- The initial invariant factor of `φ` divides `minpoly K φ`. -/
theorem head_invariantFactors_dvd_minpoly {φ : _root_.Module.End K V}
    (hne : invariantFactors φ ≠ []) :
    (invariantFactors φ).head hne ∣ minpoly K φ := by
  rw [← getLast_invariantFactors_eq_minpoly hne]
  exact head_invariantFactors_dvd hne (List.getLast_mem hne)

/-- The initial invariant factor of `φ` divides `φ.charpoly`. -/
theorem head_invariantFactors_dvd_charpoly {φ : _root_.Module.End K V}
    (hne : invariantFactors φ ≠ []) :
    (invariantFactors φ).head hne ∣ φ.charpoly := by
  rw [← prod_invariantFactors_eq_charpoly]
  exact List.dvd_prod (List.head_mem hne)

end FiniteDimensional

end InvariantFactorDecomp

/-! ### Non-derogatory endomorphisms -/

section Nonderogatory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear endomorphism `φ : Module.End K V` over a field `K` is *non-derogatory* if `V` is a
cyclic `K[X]`-module under `φ` (`φ.IsCyclicEnd`). -/
@[expose] def IsNonderogatory (φ : _root_.Module.End K V) : Prop := φ.IsCyclicEnd

/-- Definitional expansion of `PaperLib.Module.End.IsNonderogatory`. -/
theorem isNonderogatory_def (φ : _root_.Module.End K V) : IsNonderogatory φ = φ.IsCyclicEnd := rfl

@[grind =] theorem isNonderogatory_iff_isCyclicEnd {φ : _root_.Module.End K V} :
    IsNonderogatory φ ↔ φ.IsCyclicEnd := Iff.rfl

private lemma krylovSubmodule_add_smul_one_le (φ : _root_.Module.End K V) (c : K) (v : V) :
    (φ + c • (1 : _root_.Module.End K V)).krylovSubmodule v ≤ φ.krylovSubmodule v := by
  have hinv : φ.krylovSubmodule v ∈ (φ + c • (1 : _root_.Module.End K V)).invtSubmodule :=
    fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
      exact add_mem (_root_.Module.End.apply_mem_krylovSubmodule hx) (Submodule.smul_mem _ c hx)
  exact (_root_.Module.End.krylovSubmodule_le_iff_mem hinv).mpr (φ.mem_krylovSubmodule_self v)

private lemma krylovSubmodule_add_smul_one (φ : _root_.Module.End K V) (c : K) (v : V) :
    (φ + c • (1 : _root_.Module.End K V)).krylovSubmodule v = φ.krylovSubmodule v := by
  refine le_antisymm (krylovSubmodule_add_smul_one_le φ c v) ?_
  have heq : φ = (φ + c • (1 : _root_.Module.End K V)) + (-c) • (1 : _root_.Module.End K V) := by
    rw [neg_smul, add_neg_cancel_right]
  conv_lhs => rw [heq]
  exact krylovSubmodule_add_smul_one_le (φ + c • 1) (-c) v

/-- Adding a scalar multiple of the identity preserves `PaperLib.Module.End.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_add_smul_one_iff (φ : _root_.Module.End K V) (c : K) :
    IsNonderogatory (φ + c • (1 : _root_.Module.End K V)) ↔ IsNonderogatory φ := by
  simp only [isNonderogatory_iff_isCyclicEnd, _root_.Module.End.isCyclicEnd_iff,
    _root_.Module.End.isCyclicVector_def, krylovSubmodule_add_smul_one]

/-- Subtracting a scalar multiple of the identity preserves `PaperLib.Module.End.IsNonderogatory`.
-/
@[simp, grind =] theorem isNonderogatory_sub_smul_one_iff (φ : _root_.Module.End K V) (c : K) :
    IsNonderogatory (φ - c • (1 : _root_.Module.End K V)) ↔ IsNonderogatory φ := by
  rw [sub_eq_add_neg, ← neg_smul, isNonderogatory_add_smul_one_iff]

section FiniteDimensional

variable [FiniteDimensional K V]

/-- On a finite-dimensional `K`-space, `φ` is non-derogatory iff `minpoly K φ = φ.charpoly`. -/
theorem isNonderogatory_iff_minpoly_eq_charpoly {φ : _root_.Module.End K V} :
    IsNonderogatory φ ↔ minpoly K φ = φ.charpoly :=
  _root_.Module.End.isCyclicEnd_iff_minpoly_eq_charpoly

/-- On a finite-dimensional `K`-space, `φ` is non-derogatory iff
`(minpoly K φ).natDegree = Module.finrank K V`. -/
theorem isNonderogatory_iff_natDegree_minpoly_eq_finrank {φ : _root_.Module.End K V} :
    IsNonderogatory φ ↔ (minpoly K φ).natDegree = _root_.Module.finrank K V :=
  _root_.Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank

/-- On a finite-dimensional `K`-vector space, `φ` is non-derogatory iff
`(invariantFactors φ).length ≤ 1`. -/
theorem isNonderogatory_iff_length_invariantFactors_le_one {φ : _root_.Module.End K V} :
    IsNonderogatory φ ↔ (invariantFactors φ).length ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · have hdeg := isNonderogatory_iff_natDegree_minpoly_eq_finrank.mp h
    by_contra hgt; push Not at hgt
    rcases hlist : invariantFactors φ with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hlist] at hgt
    · simp [hlist] at hgt
    · have hne : invariantFactors φ ≠ [] := hlist ▸ List.cons_ne_nil a (b :: rest)
      have ha_pos :=
        (isInvariantFactorChain_invariantFactors φ).natDegree_pos (hlist ▸ List.mem_cons_self)
      have hlast_eq : (b :: rest).getLast (List.cons_ne_nil b rest) = minpoly K φ := by
        simpa [hlist] using getLast_invariantFactors_eq_minpoly hne
      have hle_sum :
          (minpoly K φ).natDegree ≤ ((b :: rest).map _root_.Polynomial.natDegree).sum :=
        hlast_eq ▸ List.le_sum_of_mem (List.mem_map_of_mem (List.getLast_mem _))
      have hsum := sum_natDegree_invariantFactors_eq_finrank φ
      rw [hlist, List.map_cons, List.sum_cons] at hsum; omega
  · rcases hlist : invariantFactors φ with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · have : Subsingleton V := invariantFactors_eq_nil_iff.mp hlist
      exact _root_.Module.End.isCyclicEnd_of_subsingleton φ
    · apply isNonderogatory_iff_minpoly_eq_charpoly.mpr
      have hchar := prod_invariantFactors_eq_charpoly φ
      have hmin := getLastD_invariantFactors_eq_minpoly φ
      rw [hlist, List.prod_singleton] at hchar
      simp only [hlist, List.getLastD_cons, List.getLastD_nil] at hmin
      exact hmin.symm.trans hchar
    · simp [hlist] at hle

/-- Four-way equivalence for non-derogatory endomorphisms on a finite-dimensional `K`-space. -/
theorem isNonderogatory_tfae (φ : _root_.Module.End K V) :
    List.TFAE
      [IsNonderogatory φ, minpoly K φ = φ.charpoly,
       (minpoly K φ).natDegree = _root_.Module.finrank K V, (invariantFactors φ).length ≤ 1] := by
  tfae_have 1 ↔ 2 := isNonderogatory_iff_minpoly_eq_charpoly
  tfae_have 1 ↔ 3 := isNonderogatory_iff_natDegree_minpoly_eq_finrank
  tfae_have 1 ↔ 4 := isNonderogatory_iff_length_invariantFactors_le_one
  tfae_finish

end FiniteDimensional

end Nonderogatory

end PaperLib.Module.End

namespace PaperLib.LinearEquiv

/-- Conjugation by a `K`-linear equivalence preserves `PaperLib.Module.End.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_conj_iff {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) {φ : _root_.Module.End K V} :
    Module.End.IsNonderogatory (e.conj φ) ↔ Module.End.IsNonderogatory φ :=
  e.isCyclicEnd_conj_iff

end PaperLib.LinearEquiv

/-! ### Matrix invariant factors, Rational Canonical Form, and non-derogatory matrices -/

namespace PaperLib.Matrix

section MatrixInvariantFactors

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma conj_funCongrLeft_symm_toLin' {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (e : n ≃ m) (A : _root_.Matrix n n R) :
    (_root_.LinearEquiv.funCongrLeft R R e).symm.conj (_root_.Matrix.toLin' A) =
      _root_.Matrix.toLin' (A.reindex e e) := by
  refine LinearMap.ext fun f ↦ funext fun j ↦ ?_
  change (A *ᵥ fun i : n ↦ f (e i)) (e.symm j) = (A.reindex e e *ᵥ f) j
  rw [_root_.Matrix.mulVec, _root_.Matrix.mulVec, dotProduct, dotProduct]
  refine (Equiv.sum_comp e.symm fun i ↦ A (e.symm j) i * f (e i)).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [e.apply_symm_apply, _root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply]

private lemma isConj_iff_exists_linearEquiv_conj_toLin' {A B : _root_.Matrix n n K} :
    IsConj A B ↔
      ∃ e : (n → K) ≃ₗ[K] (n → K), e.conj (_root_.Matrix.toLin' A) = _root_.Matrix.toLin' B := by
  let ψ : GL n K ≃* ((n → K) ≃ₗ[K] (n → K)) :=
    (Units.mapEquiv _root_.Matrix.toLinAlgEquiv'.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K))
  have hkey : ∀ g : GL n K, (ψ g).conj (_root_.Matrix.toLin' A) =
      _root_.Matrix.toLin'
        ((g : _root_.Matrix n n K) * A * ((g⁻¹ : GL n K) : _root_.Matrix n n K)) := fun g ↦
    LinearMap.ext fun v ↦ by
      rw [_root_.LinearEquiv.conj_apply_apply, ← _root_.LinearEquiv.coe_inv, ← map_inv]
      simp [ψ, -map_inv, -_root_.LinearEquiv.coe_inv]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨ψ g, ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
  · rw [hkey, show (g : _root_.Matrix n n K) * A * ((g⁻¹ : GL n K) : _root_.Matrix n n K) = B from
      by rw [hg.eq, _root_.Matrix.mul_assoc, Units.mul_inv, _root_.Matrix.mul_one]]
  · obtain ⟨g, rfl⟩ := ψ.surjective e
    rw [hkey, _root_.Matrix.toLin'.injective.eq_iff] at he
    exact ⟨g, by rw [SemiconjBy, ← he, _root_.Matrix.mul_assoc, Units.inv_mul,
      _root_.Matrix.mul_one]⟩

/-- Reindexing along `e : n ≃ m` transports matrix conjugacy across `e` and `e.symm`. -/
theorem isConj_reindex_iff {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (e : n ≃ m) {A : _root_.Matrix n n R} {B : _root_.Matrix m m R} :
    IsConj (A.reindex e e) B ↔ IsConj A (B.reindex e.symm e.symm) := by
  let Φ : _root_.Matrix n n R ≃* _root_.Matrix m m R :=
    (_root_.Matrix.reindexRingEquiv R e).toMulEquiv
  exact ⟨fun h ↦ by simpa [Φ] using Φ.symm.toMonoidHom.map_isConj h,
    fun h ↦ by simpa [Φ] using Φ.toMonoidHom.map_isConj h⟩

/-- The canonical invariant-factor chain of a square matrix `A : Matrix n n K`. -/
@[expose] noncomputable def invariantFactors (A : _root_.Matrix n n K) : List K[X] :=
  Module.End.invariantFactors (_root_.Matrix.toLin' A)

/-- Definitional expansion of `PaperLib.Matrix.invariantFactors`. -/
theorem invariantFactors_def (A : _root_.Matrix n n K) :
    invariantFactors A = Module.End.invariantFactors (_root_.Matrix.toLin' A) := rfl

/-- `invariantFactors A` forms an invariant-factor chain in `K[X]`. -/
theorem isInvariantFactorChain_invariantFactors (A : _root_.Matrix n n K) :
    Polynomial.IsInvariantFactorChain (invariantFactors A) :=
  Module.End.isInvariantFactorChain_invariantFactors (_root_.Matrix.toLin' A)

/-- Two `n × n` matrices over `K` are conjugate (`IsConj A B`) iff they have the same invariant
factors. -/
theorem isConj_iff_invariantFactors_eq {A B : _root_.Matrix n n K} :
    IsConj A B ↔ invariantFactors A = invariantFactors B := by
  rw [isConj_iff_exists_linearEquiv_conj_toLin',
    Module.End.exists_conj_eq_iff_invariantFactors_eq, invariantFactors_def, invariantFactors_def]

/-- Conjugating `A` by `P : GL n K` preserves `PaperLib.Matrix.invariantFactors`. -/
@[simp, grind =] theorem invariantFactors_conj (P : GL n K) (A : _root_.Matrix n n K) :
    invariantFactors ((P : _root_.Matrix n n K) * A * (P : _root_.Matrix n n K)⁻¹) =
      invariantFactors A := by
  rw [← _root_.Matrix.coe_units_inv P]
  exact isConj_iff_invariantFactors_eq.mp ⟨P⁻¹, by simp [SemiconjBy, _root_.Matrix.mul_assoc]⟩

/-- Simultaneous row-column reindexing along `e : n ≃ m` preserves
`PaperLib.Matrix.invariantFactors`. -/
@[grind =] theorem invariantFactors_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : _root_.Matrix n n K) :
    invariantFactors (A.reindex e e) = invariantFactors A := by
  rw [invariantFactors_def, invariantFactors_def, ← conj_funCongrLeft_symm_toLin',
    Module.End.invariantFactors_conj]

/-- Simultaneous row-column submatrix reindexing along `e : m ≃ n` preserves
`PaperLib.Matrix.invariantFactors`. -/
@[simp, grind =] theorem invariantFactors_submatrix {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (A : _root_.Matrix n n K) :
    invariantFactors (A.submatrix e e) = invariantFactors A :=
  invariantFactors_reindex e.symm A

/-- The product of `invariantFactors A` equals `A.charpoly`. -/
@[simp] theorem prod_invariantFactors_eq_charpoly (A : _root_.Matrix n n K) :
    (invariantFactors A).prod = A.charpoly := by
  rw [invariantFactors_def, Module.End.prod_invariantFactors_eq_charpoly]
  exact _root_.Matrix.charpoly_mulVecLin A

/-- The sum of the degrees of `invariantFactors A` equals `Fintype.card n`. -/
@[simp] theorem sum_natDegree_invariantFactors_eq_card (A : _root_.Matrix n n K) :
    ((invariantFactors A).map _root_.Polynomial.natDegree).sum = Fintype.card n := by
  rw [invariantFactors_def, Module.End.sum_natDegree_invariantFactors_eq_finrank,
    _root_.Module.finrank_fintype_fun_eq_card]

/-- When `invariantFactors A ≠ []`, its last entry equals `minpoly K A`. -/
theorem getLast_invariantFactors_eq_minpoly {A : _root_.Matrix n n K}
    (hne : invariantFactors A ≠ []) :
    (invariantFactors A).getLast hne = minpoly K A := by
  rw [invariantFactors_def] at hne
  exact (Module.End.getLast_invariantFactors_eq_minpoly hne).trans
    (_root_.Matrix.minpoly_mulVecLin A)

/-- Unconditionally (including `Fintype.card n = 0`),
`(invariantFactors A).getLastD 1 = minpoly K A`. -/
theorem getLastD_invariantFactors_eq_minpoly (A : _root_.Matrix n n K) :
    (invariantFactors A).getLastD 1 = minpoly K A := by
  rw [invariantFactors_def, Module.End.getLastD_invariantFactors_eq_minpoly]
  exact _root_.Matrix.minpoly_mulVecLin A

/-- Simp-normal form of `PaperLib.Matrix.getLastD_invariantFactors_eq_minpoly` via
`getLast?.getD 1`. -/
@[simp] theorem getLast?_getD_invariantFactors_eq_minpoly (A : _root_.Matrix n n K) :
    (invariantFactors A).getLast?.getD 1 = minpoly K A := by
  simpa only [List.getLastD_eq_getLast?] using getLastD_invariantFactors_eq_minpoly A

/-- The initial invariant factor of `A` divides every invariant factor of `A`. -/
theorem head_invariantFactors_dvd {A : _root_.Matrix n n K} (hne : invariantFactors A ≠ [])
    {p : K[X]} (hp : p ∈ invariantFactors A) :
    (invariantFactors A).head hne ∣ p :=
  (isInvariantFactorChain_invariantFactors A).head_dvd hne hp

end MatrixInvariantFactors

section RationalCanonicalForm

variable {K : Type*} [Field K]

/-- If `p : Fin r → K[X]` defines an invariant-factor chain `List.ofFn p`, the block-diagonal
matrix of Frobenius companion matrices `Matrix.companion (p i).natDegree (p i)` has invariant
factors `List.ofFn p`. -/
theorem invariantFactors_blockDiagonal'_companion {r : ℕ} {p : Fin r → K[X]}
    (hp : Polynomial.IsInvariantFactorChain (List.ofFn p)) :
    invariantFactors (_root_.Matrix.blockDiagonal' fun i : Fin r ↦
      PaperLib.Matrix.companion (p i).natDegree (p i)) = List.ofFn p := by
  rw [invariantFactors_def, Module.End.invariantFactors_eq_iff]
  let f : List K[X] := List.ofFn p
  have hm : ∀ i : Fin r, (p i).Monic := fun i ↦ hp.monic (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let eFin : (∀ i : Fin f.length, K[X] ⧸ Ideal.span {f[i]}) ≃ₗ[K[X]]
      ∀ i : Fin r, K[X] ⧸ Ideal.span {p i} :=
    (_root_.LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (by
      simp only [f, Fin.getElem_fin, List.getElem_ofFn]; rfl)).trans
      (_root_.LinearEquiv.piCongrLeft K[X] (fun i : Fin r ↦ K[X] ⧸ Ideal.span {p i})
        (finCongr List.length_ofFn))
  let eQ := _root_.LinearEquiv.piCongrRight fun i : Fin r ↦ Polynomial.quotientSpanEquivFin (hm i)
  let eS := Module.End.piSigmaFunLinearEquiv K fun i : Fin r ↦ Fin (p i).natDegree
  let φ0 := LinearMap.piMap fun i : Fin r ↦ Polynomial.mulXLinearMap (p i)
  have hconj : (eQ.trans eS).conj φ0 =
      _root_.Matrix.toLin' (_root_.Matrix.blockDiagonal' fun i ↦
        PaperLib.Matrix.companion (p i).natDegree (p i)) := by
    have h2 : eQ.conj φ0 =
        LinearMap.piMap fun i : Fin r ↦
          _root_.Matrix.mulVecLin (PaperLib.Matrix.companion (p i).natDegree (p i)) :=
      LinearMap.ext fun g ↦ funext fun i ↦ by
        change (Polynomial.quotientSpanEquivFin (hm i)).conj (Polynomial.mulXLinearMap (p i))
          (g i) = _
        rw [Polynomial.conj_quotientSpanEquivFin_mulXLinearMap (hm i)]; rfl
    rw [show (eQ.trans eS).conj φ0 = eS.conj (eQ.conj φ0) from LinearMap.ext fun _ ↦ rfl, h2]
    exact Module.End.conj_piSigmaFunLinearEquiv_piMap_mulVecLin _
  have hinter : ∀ g : ∀ i : Fin r, K[X] ⧸ Ideal.span {p i},
      (eQ.trans eS) (fun i ↦ Polynomial.mulXLinearMap (p i) (g i)) =
        _root_.Matrix.toLin' (_root_.Matrix.blockDiagonal' fun i ↦
          PaperLib.Matrix.companion (p i).natDegree (p i)) ((eQ.trans eS) g) := fun g ↦ by
    rw [← hconj, _root_.LinearEquiv.conj_apply_apply, _root_.LinearEquiv.symm_apply_apply]; rfl
  exact (Module.End.isInvariantFactorDecomp_of_linearEquiv (eQ.trans eS) hinter f).mp
    ⟨hp, ⟨(_root_.LinearEquiv.ofAEval φ0 (_root_.LinearEquiv.refl K _) fun _ ↦ rfl).trans
      eFin.symm⟩⟩

/-- **Matrix Rational Canonical Form** (block-diagonal target): every matrix `A : Matrix n n K` over
a field `K` admits an index bijection `e : n ≃ Σ i : Fin f.length, Fin f[i].natDegree` (with
`f := invariantFactors A`) such that `A.reindex e e` is conjugate (`IsConj`) to the block-diagonal
matrix of Frobenius companion matrices `Matrix.companion f[i].natDegree f[i]`. -/
theorem exists_equiv_isConj_blockDiagonal'_companion_invariantFactors {n : Type*} [Fintype n]
    [DecidableEq n] (A : _root_.Matrix n n K) :
    ∃ e : n ≃ Σ i : Fin (invariantFactors A).length, Fin (invariantFactors A)[i].natDegree,
      IsConj (A.reindex e e)
        (_root_.Matrix.blockDiagonal' fun i : Fin (invariantFactors A).length ↦
          PaperLib.Matrix.companion (invariantFactors A)[i].natDegree (invariantFactors A)[i]) := by
  have h : Module.End.IsInvariantFactorDecomp (_root_.Matrix.toLin' A) (invariantFactors A) :=
    Module.End.isInvariantFactorDecomp_invariantFactors (_root_.Matrix.toLin' A)
  have hcard : Fintype.card n =
      Fintype.card
        (Σ i : Fin (invariantFactors A).length, Fin (invariantFactors A)[i].natDegree) := by
    have hf := h.companionBlockLinearEquiv.finrank_eq
    rwa [_root_.Module.finrank_fintype_fun_eq_card, _root_.Module.finrank_fintype_fun_eq_card] at hf
  let e : n ≃ Σ i : Fin (invariantFactors A).length, Fin (invariantFactors A)[i].natDegree :=
    Fintype.equivOfCardEq hcard
  refine ⟨e, isConj_iff_exists_linearEquiv_conj_toLin'.mpr
    ⟨(_root_.LinearEquiv.funCongrLeft K K e).trans h.companionBlockLinearEquiv, ?_⟩⟩
  rw [← conj_funCongrLeft_symm_toLin' e A, ← h.conj_companionBlockLinearEquiv]
  exact LinearMap.ext fun v ↦ by
    simp only [_root_.LinearEquiv.conj_apply_apply, _root_.LinearEquiv.trans_apply,
      _root_.LinearEquiv.symm_trans_apply, _root_.LinearEquiv.symm_symm,
      _root_.LinearEquiv.apply_symm_apply]

/-- **Matrix Rational Canonical Form** (`A`-indexed target): every matrix `A : Matrix n n K` over a
field `K` is conjugate (`IsConj`) on `Matrix n n K` to a reindexed block-diagonal matrix of
Frobenius companion matrices of `invariantFactors A`. -/
theorem exists_equiv_isConj_reindex_blockDiagonal'_companion_invariantFactors {n : Type*}
    [Fintype n] [DecidableEq n] (A : _root_.Matrix n n K) :
    ∃ e : n ≃ Σ i : Fin (invariantFactors A).length, Fin (invariantFactors A)[i].natDegree,
      IsConj A ((_root_.Matrix.blockDiagonal' fun i : Fin (invariantFactors A).length ↦
        PaperLib.Matrix.companion (invariantFactors A)[i].natDegree (invariantFactors A)[i]).reindex
          e.symm e.symm) :=
  let ⟨e, hconj⟩ := exists_equiv_isConj_blockDiagonal'_companion_invariantFactors A
  ⟨e, (isConj_reindex_iff e).mp hconj⟩

end RationalCanonicalForm

/-! ### Non-derogatory matrices -/

section MatrixNonderogatory

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- A square matrix `A : Matrix n n K` over a field `K` is *non-derogatory* if its minimal
polynomial coincides with its characteristic polynomial (`minpoly K A = A.charpoly`). -/
@[expose] def IsNonderogatory (A : _root_.Matrix n n K) : Prop := minpoly K A = A.charpoly

/-- Definitional expansion of `PaperLib.Matrix.IsNonderogatory`. -/
theorem isNonderogatory_def (A : _root_.Matrix n n K) :
    IsNonderogatory A = (minpoly K A = A.charpoly) := rfl

@[grind =] theorem isNonderogatory_iff_minpoly_eq_charpoly {A : _root_.Matrix n n K} :
    IsNonderogatory A ↔ minpoly K A = A.charpoly := Iff.rfl

/-- `A : Matrix n n K` is non-derogatory iff `Matrix.toLin' A` is non-derogatory. -/
theorem isNonderogatory_iff_isNonderogatory_toLin' {A : _root_.Matrix n n K} :
    IsNonderogatory A ↔ Module.End.IsNonderogatory (_root_.Matrix.toLin' A) := by
  rw [isNonderogatory_iff_minpoly_eq_charpoly, Module.End.isNonderogatory_iff_minpoly_eq_charpoly,
    show minpoly K (_root_.Matrix.toLin' A) = minpoly K A from _root_.Matrix.minpoly_mulVecLin A,
    show (_root_.Matrix.toLin' A).charpoly = A.charpoly from _root_.Matrix.charpoly_mulVecLin A]

/-- `A : Matrix n n K` is non-derogatory iff `Matrix.toLin' A` is a cyclic endomorphism. -/
theorem isNonderogatory_iff_isCyclicEnd_toLin' {A : _root_.Matrix n n K} :
    IsNonderogatory A ↔ _root_.Module.End.IsCyclicEnd (_root_.Matrix.toLin' A) :=
  isNonderogatory_iff_isNonderogatory_toLin'

/-- `A : Matrix n n K` is non-derogatory iff `(invariantFactors A).length ≤ 1`. -/
theorem isNonderogatory_iff_length_invariantFactors_le_one {A : _root_.Matrix n n K} :
    IsNonderogatory A ↔ (invariantFactors A).length ≤ 1 := by
  rw [isNonderogatory_iff_isNonderogatory_toLin',
    Module.End.isNonderogatory_iff_length_invariantFactors_le_one, invariantFactors_def]

/-- On a nonempty index type (`0 < Fintype.card n`), a non-derogatory matrix `A` has singleton
invariant-factor chain `[A.charpoly]`. -/
theorem invariantFactors_eq_singleton_charpoly {A : _root_.Matrix n n K} (hA : IsNonderogatory A)
    (hn : 0 < Fintype.card n) :
    invariantFactors A = [A.charpoly] := by
  have hle := isNonderogatory_iff_length_invariantFactors_le_one.mp hA
  rcases hlist : invariantFactors A with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · have hsum := sum_natDegree_invariantFactors_eq_card A
    rw [hlist, List.map_nil, List.sum_nil] at hsum; omega
  · have hprod := prod_invariantFactors_eq_charpoly A
    rw [hlist, List.prod_singleton] at hprod; rw [hprod]
  · simp [hlist] at hle

/-- Conjugating `A` by `P : GL n K` preserves `PaperLib.Matrix.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_conj_iff (P : GL n K) {A : _root_.Matrix n n K} :
    IsNonderogatory ((P : _root_.Matrix n n K) * A * (P : _root_.Matrix n n K)⁻¹) ↔
      IsNonderogatory A := by
  rw [← _root_.Matrix.coe_units_inv P, isNonderogatory_iff_length_invariantFactors_le_one,
    isNonderogatory_iff_length_invariantFactors_le_one, _root_.Matrix.coe_units_inv P,
    invariantFactors_conj]

/-- Simultaneous row and column reindexing preserves `PaperLib.Matrix.IsNonderogatory`. -/
@[grind =] theorem isNonderogatory_reindex_iff {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) {A : _root_.Matrix n n K} :
    IsNonderogatory (A.reindex e e) ↔ IsNonderogatory A := by
  rw [isNonderogatory_iff_length_invariantFactors_le_one,
    isNonderogatory_iff_length_invariantFactors_le_one, invariantFactors_reindex]

/-- Simultaneous row and column submatrix reindexing along `e : m ≃ n` preserves
`PaperLib.Matrix.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_submatrix_iff {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) {A : _root_.Matrix n n K} :
    IsNonderogatory (A.submatrix e e) ↔ IsNonderogatory A :=
  isNonderogatory_reindex_iff e.symm

/-- Adding a scalar multiple of the identity matrix preserves `PaperLib.Matrix.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_add_smul_one_iff (A : _root_.Matrix n n K) (c : K) :
    IsNonderogatory (A + c • (1 : _root_.Matrix n n K)) ↔ IsNonderogatory A := by
  rw [isNonderogatory_iff_isNonderogatory_toLin', isNonderogatory_iff_isNonderogatory_toLin',
    map_add, map_smul, show _root_.Matrix.toLin' (1 : _root_.Matrix n n K) = LinearMap.id from
      _root_.Matrix.mulVecLin_one]
  exact Module.End.isNonderogatory_add_smul_one_iff (_root_.Matrix.toLin' A) c

/-- Subtracting a scalar multiple of the identity matrix preserves
`PaperLib.Matrix.IsNonderogatory`. -/
@[simp, grind =] theorem isNonderogatory_sub_smul_one_iff (A : _root_.Matrix n n K) (c : K) :
    IsNonderogatory (A - c • (1 : _root_.Matrix n n K)) ↔ IsNonderogatory A := by
  rw [sub_eq_add_neg, ← neg_smul, isNonderogatory_add_smul_one_iff]

/-- Every Frobenius companion matrix `Matrix.companion d p` over a field `K` is non-derogatory. -/
theorem isNonderogatory_companion (d : ℕ) (p : K[X]) :
    IsNonderogatory (PaperLib.Matrix.companion d p) := by
  rw [isNonderogatory_iff_isCyclicEnd_toLin']
  rcases d with _ | m
  · exact _root_.Module.End.isCyclicEnd_of_subsingleton
      (_root_.Matrix.toLin' (PaperLib.Matrix.companion 0 p))
  · exact (_root_.Module.End.isCyclicVector_toLin'_companion m p).isCyclicEnd

/-- Every non-derogatory `d × d` matrix `A : Matrix (Fin d) (Fin d) K` is conjugate (`IsConj`) to
`Matrix.companion d A.charpoly`. -/
theorem IsNonderogatory.exists_isConj_companion {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) K}
    (hA : IsNonderogatory A) :
    IsConj A (PaperLib.Matrix.companion d A.charpoly) := by
  rw [isConj_iff_exists_linearEquiv_conj_toLin']
  apply (_root_.Module.End.exists_conj_eq_iff_charpoly_eq
    (isNonderogatory_iff_isCyclicEnd_toLin'.mp hA)
    (isNonderogatory_iff_isCyclicEnd_toLin'.mp (isNonderogatory_companion d A.charpoly))).mpr
  change A.mulVecLin.charpoly = (PaperLib.Matrix.companion d A.charpoly).mulVecLin.charpoly
  rw [_root_.Matrix.charpoly_mulVecLin, _root_.Matrix.charpoly_mulVecLin,
    PaperLib.Matrix.charpoly_companion A.charpoly_monic
      ((degree_eq_natDegree A.charpoly_monic.ne_zero).trans
        (by rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]))]

/-- Every non-derogatory matrix `A : Matrix n n K` admits `e : n ≃ Fin (Fintype.card n)` such that
`A.reindex e e` is conjugate (`IsConj`) to `Matrix.companion (Fintype.card n) A.charpoly`. -/
theorem IsNonderogatory.exists_equiv_isConj_companion {A : _root_.Matrix n n K}
    (hA : IsNonderogatory A) :
    ∃ e : n ≃ Fin (Fintype.card n),
      IsConj (A.reindex e e) (PaperLib.Matrix.companion (Fintype.card n) A.charpoly) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hre : IsNonderogatory (A.reindex e e) := (isNonderogatory_reindex_iff e).mpr hA
  exact ⟨e, by simpa only [_root_.Matrix.charpoly_reindex] using hre.exists_isConj_companion⟩

end MatrixNonderogatory

/-! ### Concrete witnesses over `ℚ` -/

section Witnesses

/-- Positive witness over `ℚ`: `Matrix.companion 2 (X ^ 2 + 1)` is non-derogatory. -/
theorem isNonderogatory_companion_X_sq_add_one :
    IsNonderogatory (PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])) :=
  isNonderogatory_companion 2 (X ^ 2 + 1)

/-- `Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])` has invariant-factor chain `[X ^ 2 + 1]`. -/
theorem invariantFactors_companion_X_sq_add_one :
    invariantFactors (PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])) = [X ^ 2 + 1] := by
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  have hdeg : (X ^ 2 + 1 : ℚ[X]).degree = (2 : ℕ) := by compute_degree!
  rw [invariantFactors_eq_singleton_charpoly isNonderogatory_companion_X_sq_add_one (by simp),
    PaperLib.Matrix.charpoly_companion hmon hdeg]

/-- The `2 × 2` identity matrix over `ℚ` has invariant-factor chain `[X - 1, X - 1]`. -/
theorem invariantFactors_one_fin_two_rat :
    invariantFactors (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) = [X - 1, X - 1] := by
  have hmin : minpoly ℚ (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) = X - 1 := by
    symm; rw [show (X - 1 : ℚ[X]) = X - C 1 by simp]
    exact minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C 1) (by simp) (monic_X_sub_C 1)
  have hchar : (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ).charpoly = (X - 1) ^ 2 := by
    simp [_root_.Matrix.charpoly_one]
  have hd1 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
  have hsum := sum_natDegree_invariantFactors_eq_card (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ)
  have hprod := prod_invariantFactors_eq_charpoly (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ)
  have hlast := getLastD_invariantFactors_eq_minpoly (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ)
  have hchain := isInvariantFactorChain_invariantFactors (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ)
  rw [Fintype.card_fin] at hsum; rw [hchar] at hprod; rw [hmin] at hlast
  rcases hf : invariantFactors (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) with
    _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [hf] at hsum
  · simp only [hf, List.getLastD_cons, List.getLastD_nil] at hlast
    rw [hf, hlast, List.map_singleton, List.sum_singleton, hd1] at hsum; omega
  · simp only [hf, List.getLastD_cons, List.getLastD_nil] at hlast; subst hlast
    rw [hf, List.prod_cons, List.prod_singleton, sq] at hprod
    have hm : (X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
    exact congrArg (· :: [X - 1]) (mul_right_cancel₀ hm.ne_zero hprod)
  · have ha := hchain.natDegree_pos (hf ▸ List.mem_cons_self)
    have hb := hchain.natDegree_pos (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
    have hc := hchain.natDegree_pos
      (hf ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
    simp only [hf, List.map_cons, List.sum_cons] at hsum; omega

/-- Negative separation witness over `ℚ`: `1 : Matrix (Fin 2) (Fin 2) ℚ` is not non-derogatory. -/
theorem not_isNonderogatory_one_fin_two_rat :
    ¬ IsNonderogatory (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [isNonderogatory_iff_length_invariantFactors_le_one, invariantFactors_one_fin_two_rat]
  decide

/-- `Matrix.blockDiagonal' ![companion 2 (X ^ 2 + 1), companion 2 (X ^ 2 + 1)]` over `ℚ` has
invariant-factor chain `[X ^ 2 + 1, X ^ 2 + 1]`. -/
theorem invariantFactors_blockDiagonal'_companion_X_sq_add_one :
    invariantFactors (_root_.Matrix.blockDiagonal' (m' := fun _ : Fin 2 ↦ Fin 2)
      ![PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X]),
        PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]) =
      [X ^ 2 + 1, X ^ 2 + 1] := by
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  let p : Fin 2 → ℚ[X] := ![X ^ 2 + 1, X ^ 2 + 1]
  have hchain : Polynomial.IsInvariantFactorChain (List.ofFn p) := by
    rw [show List.ofFn p = [X ^ 2 + 1, X ^ 2 + 1] from rfl,
      Polynomial.isInvariantFactorChain_cons_cons_iff,
      Polynomial.isInvariantFactorChain_singleton_iff]
    exact ⟨hmon, by omega, dvd_rfl, hmon, by omega⟩
  have hdeg_p : ∀ i : Fin 2, (p i).natDegree = 2 := fun i ↦ by fin_cases i <;> exact hdeg
  let eSigma : (Σ _ : Fin 2, Fin 2) ≃ Σ i : Fin 2, Fin (p i).natDegree :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (hdeg_p i).symm
  let B₀ := _root_.Matrix.blockDiagonal' (m' := fun _ : Fin 2 ↦ Fin 2)
    ![PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X]),
      PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]
  have hmat : B₀.reindex eSigma eSigma =
      _root_.Matrix.blockDiagonal' fun i : Fin 2 ↦
        PaperLib.Matrix.companion (p i).natDegree (p i) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    change B₀ ⟨i₁, finCongr (hdeg_p i₁) j₁⟩ ⟨i₂, finCongr (hdeg_p i₂) j₂⟩ = _
    by_cases hi : i₁ = i₂
    · subst hi; dsimp only [B₀]
      rw [_root_.Matrix.blockDiagonal'_apply_eq, _root_.Matrix.blockDiagonal'_apply_eq]
      have hcomp : ∀ {d : ℕ} {q : ℚ[X]} (hd : q.natDegree = d) (a b : Fin q.natDegree),
          PaperLib.Matrix.companion d q (finCongr hd a) (finCongr hd b) =
            PaperLib.Matrix.companion q.natDegree q a b := by rintro _ _ rfl _ _; rfl
      fin_cases i₁ <;> exact hcomp (hdeg_p _) j₁ j₂
    · dsimp only [B₀]
      rw [_root_.Matrix.blockDiagonal'_apply_ne _ _ _ hi,
        _root_.Matrix.blockDiagonal'_apply_ne _ _ _ hi]
  rw [← invariantFactors_reindex eSigma, hmat, invariantFactors_blockDiagonal'_companion hchain]
  rfl

/-- `Matrix.blockDiagonal' ![companion 2 (X ^ 2 + 1), companion 2 (X ^ 2 + 1)]` is not
non-derogatory. -/
theorem not_isNonderogatory_blockDiagonal'_companion_X_sq_add_one :
    ¬ IsNonderogatory (_root_.Matrix.blockDiagonal' (m' := fun _ : Fin 2 ↦ Fin 2)
        ![PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X]),
          PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]) := by
  rw [isNonderogatory_iff_length_invariantFactors_le_one,
    invariantFactors_blockDiagonal'_companion_X_sq_add_one]
  decide

private lemma aeval_blockDiagonal'_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (M : ∀ i : ι, _root_.Matrix (m i) (m i) R) (q : R[X]) (i : ι) (r c : m i) :
    (aeval (_root_.Matrix.blockDiagonal' M) q) ⟨i, r⟩ ⟨i, c⟩ = (aeval (M i) q) r c := by
  have hpow : ∀ (k : ℕ) (r c : m i),
      (_root_.Matrix.blockDiagonal' M ^ k) ⟨i, r⟩ ⟨i, c⟩ = (M i ^ k) r c := fun k ↦ by
    induction k with
    | zero => intro r c; simp [_root_.Matrix.one_apply]
    | succ l ih =>
      intro r c
      rw [pow_succ', pow_succ', _root_.Matrix.mul_apply, _root_.Matrix.mul_apply,
        Fintype.sum_sigma, Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun s _ ↦ by rw [_root_.Matrix.blockDiagonal'_apply_eq, ih s c]
      · exact fun j _ hji ↦ Finset.sum_eq_zero fun s _ ↦ by
          rw [_root_.Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  induction q using _root_.Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, _root_.Matrix.add_apply, _root_.Matrix.add_apply, h₁, h₂]
  | monomial k a => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, _root_.Matrix.smul_apply, hpow]

/-- Coprime recombination witness over `ℚ`:
`Matrix.blockDiagonal' ![companion 2 (X ^ 2 - 1), companion 2 (X ^ 2 + 1)]` has single invariant
factor `[X ^ 4 - 1]`. -/
theorem invariantFactors_blockDiagonal'_companion_coprime_rat :
    invariantFactors (_root_.Matrix.blockDiagonal' (m' := fun _ : Fin 2 ↦ Fin 2)
      ![PaperLib.Matrix.companion 2 (X ^ 2 - 1 : ℚ[X]),
        PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]) =
      [X ^ 4 - 1] := by
  have hm_sub : (X ^ 2 - 1 : ℚ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℚ) two_ne_zero
  have hm_add : (X ^ 2 + 1 : ℚ[X]).Monic := by simpa using monic_X_pow_add_C (1 : ℚ) two_ne_zero
  have hm4 : (X ^ 4 - 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℚ) (n := 4) (by decide)
  have hd_sub : (X ^ 2 - 1 : ℚ[X]).degree = (2 : ℕ) := by compute_degree!
  have hd_add : (X ^ 2 + 1 : ℚ[X]).degree = (2 : ℕ) := by compute_degree!
  have hcop : IsCoprime (X ^ 2 - 1 : ℚ[X]) (X ^ 2 + 1 : ℚ[X]) :=
    ⟨C (-1 / 2 : ℚ), C (1 / 2 : ℚ), by ext n; rcases n with _ | _ | _ | n <;> simp <;> ring⟩
  have hmul : (X ^ 2 - 1 : ℚ[X]) * (X ^ 2 + 1) = X ^ 4 - 1 := by ring
  let Mf : ∀ _ : Fin 2, _root_.Matrix (Fin 2) (Fin 2) ℚ :=
    ![PaperLib.Matrix.companion 2 (X ^ 2 - 1 : ℚ[X]),
      PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]
  let B := _root_.Matrix.blockDiagonal' Mf
  have hchar : B.charpoly = X ^ 4 - 1 := by
    rw [_root_.Matrix.charpoly_blockDiagonal', Fin.prod_univ_two]
    simp only [Mf, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
    rw [PaperLib.Matrix.charpoly_companion hm_sub hd_sub,
      PaperLib.Matrix.charpoly_companion hm_add hd_add, hmul]
  have hann_blk : ∀ i : Fin 2, aeval (Mf i) (minpoly ℚ B) = 0 := fun i ↦ by
    ext r c; rw [← aeval_blockDiagonal'_eq Mf (minpoly ℚ B) i r c, minpoly.aeval ℚ B,
      _root_.Matrix.zero_apply, _root_.Matrix.zero_apply]
  have hd1 := (PaperLib.Matrix.aeval_companion_eq_zero_iff_dvd hm_sub hd_sub _).mp (hann_blk 0)
  have hd2 := (PaperLib.Matrix.aeval_companion_eq_zero_iff_dvd hm_add hd_add _).mp (hann_blk 1)
  have hmin : minpoly ℚ B = X ^ 4 - 1 :=
    eq_of_monic_of_associated (minpoly.monic (_root_.Matrix.isIntegral B)) hm4
      (associated_of_dvd_dvd (hchar ▸ _root_.Matrix.minpoly_dvd_charpoly B)
        (hmul ▸ hcop.mul_dvd hd1 hd2))
  rw [invariantFactors_eq_singleton_charpoly (hmin.trans hchar.symm) (by simp), hchar]

/-- `Matrix.blockDiagonal' ![companion 2 (X ^ 2 - 1), companion 2 (X ^ 2 + 1)]` over `ℚ` is
non-derogatory. -/
theorem isNonderogatory_blockDiagonal'_companion_coprime_rat :
    IsNonderogatory (_root_.Matrix.blockDiagonal' (m' := fun _ : Fin 2 ↦ Fin 2)
      ![PaperLib.Matrix.companion 2 (X ^ 2 - 1 : ℚ[X]),
        PaperLib.Matrix.companion 2 (X ^ 2 + 1 : ℚ[X])]) := by
  rw [isNonderogatory_iff_length_invariantFactors_le_one,
    invariantFactors_blockDiagonal'_companion_coprime_rat]
  decide

end Witnesses

end PaperLib.Matrix

end

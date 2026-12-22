module

public import PaperLib.RingTheory.BigCohenMacaulay.Defs
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Hochster's Algebra Modification and Uniform Almost-Regularity Bounds

Given a commutative ring `R`, a list `x : List R`, and an `R`-algebra `B₀`, this file constructs
Hochster's iterated algebra modification `ColimMod R x B₀` in the same universe as `B₀`, proves
that `x` is weakly regular on `ColimMod R x B₀`, defines finite triangular modification witnesses
(`ModWitness`), and establishes the uniform weighted-degree denominator bound
(`ModWitness.pow_mem_of_almostRegular`).

## Main declarations

* `BadRel`: a syzygy witness `x[idx] * elem = ∑ j < idx, x[j] * coeffs j` in an `R`-algebra `B`.
* `AllMod`, `IterModRing`, `ColimMod`: simultaneous one-step and colimit algebra modifications.
* `isWeaklyRegular_colimMod`: `x` is weakly regular on `ColimMod R x B₀`.
* `ModWitness`, `ModWitness.witnessWeight`: finite triangular modification witness and its
  combinatorial weight depending only on the witness polynomials.
* `ModWitness.pow_mem_of_almostRegular`: if `(B₀, δ)` is `x`-almost regular, then
  `δ ^ witnessWeight w ∈ (Ideal.ofList x • ⊤ : Submodule R B₀)`.
* `ModWitness.one_mem_of_isWeaklyRegular`: pushes a finite `ModWitness` into any weakly
  `x`-regular `B₀`-algebra `C`.

## References

* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open RingTheory.Sequence

namespace AlgebraModification

section Helpers

variable {R : Type u} [CommRing R]

/-- Elements of `Ideal.ofList ys • ⊤` inside an `R`-algebra `B` are `B`-linear combinations of the
entries of `ys`. -/
theorem mem_ofList_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (ys : List R) (b : B) :
    b ∈ (Ideal.ofList ys • (⊤ : Submodule R B)) ↔
      ∃ r : Fin ys.length → B, b = ∑ j : Fin ys.length, algebraMap R B ys[j] * r j := by
  rw [Ideal.smul_top_eq_map]
  change b ∈ Ideal.map (algebraMap R B) (Ideal.ofList ys) ↔ _
  rw [Ideal.map_ofList, Ideal.ofList]
  have hset : {r | r ∈ ys.map (algebraMap R B)} =
      Set.range (fun j : Fin ys.length ↦ algebraMap R B ys[j]) := by
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ys[j], List.getElem_mem j.isLt, rfl⟩
  rw [hset, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- Variant of `mem_ofList_smul_top_iff` for `ys.take k`. -/
theorem mem_ofList_take_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (x : List R) (k : Fin x.length) (b : B) :
    b ∈ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R B)) ↔
      ∃ r : Fin k.val → B,
        b = ∑ j : Fin k.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
  have hlen : (x.take k.val).length = k.val := List.length_take_of_le (le_of_lt k.isLt)
  let e : Fin (x.take k.val).length ≃ Fin k.val := Fin.castOrderIso hlen |>.toEquiv
  rw [mem_ofList_smul_top_iff]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨fun j ↦ r (e.symm j), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).trans rfl
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    simp only [Equiv.symm_apply_apply, heq]
  · rintro ⟨r, rfl⟩
    refine ⟨fun i ↦ r (e i), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    rw [heq]

/-- A list `x : List R` is weakly regular on an `R`-algebra `C` iff every syzygy
`x[k] * a = ∑ j < k, x[j] * r j` has `a ∈ (x.take k) • C`. -/
theorem isWeaklyRegular_iff_syzygy {C : Type v} [CommRing C] [Algebra R C] (x : List R) :
    IsWeaklyRegular C x ↔
      ∀ (k : Fin x.length) (a : C) (r : Fin k.val → C),
        algebraMap R C x[k] * a =
          ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
        ∃ q : Fin k.val → C,
          a = ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j := by
  rw [isWeaklyRegular_iff_fin]
  constructor
  · intro h k a r hrel
    have hsmul : x[k] • (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Algebra.smul_def (A := C), hrel]
      exact (mem_ofList_take_smul_top_iff x k _).mpr ⟨r, rfl⟩
    have ha0 : (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 :=
      @h k _ 0 (by simpa only [smul_zero] using hsmul)
    rw [Submodule.Quotient.mk_eq_zero] at ha0
    exact (mem_ofList_take_smul_top_iff x k a).mp ha0
  · intro h k q₁ q₂ hq
    have hdiff : x[k] • (q₁ - q₂) = 0 := by
      dsimp only at hq
      rw [smul_sub, hq, sub_self]
    apply sub_eq_zero.mp
    induction hqd : q₁ - q₂ using Submodule.Quotient.induction_on with | H a =>
    rw [hqd, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Algebra.smul_def (A := C), mem_ofList_take_smul_top_iff] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    obtain ⟨q', hq'⟩ := h k a r hr
    rw [Submodule.Quotient.mk_eq_zero, mem_ofList_take_smul_top_iff]
    exact ⟨q', hq'⟩

end Helpers

/-! ### Simultaneous One-Step Modification and Colimit -/

section ModificationColimit

/-- A syzygy relation `x[idx] * elem = ∑ j < idx, x[j] * coeffs j` inside an `R`-algebra `B`. -/
structure BadRel (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] where
  /-- Index `idx` where regularity fails. -/
  idx : Fin x.length
  /-- Element `elem` killed modulo previous entries of `x`. -/
  elem : B
  /-- Coefficients witnessing `x[idx] * elem ∈ (x.take idx) • B`. -/
  coeffs : Fin idx.val → B
  /-- The syzygy equation in `B`. -/
  rel : algebraMap R B x[idx] * elem =
    ∑ j : Fin idx.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt idx.isLt⟩) * coeffs j

/-- Universal modification polynomial for a `BadRel`. -/
noncomputable def badRelPoly {R : Type u} [CommRing R] (x : List R)
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  MvPolynomial.C b.elem -
    ∑ j : Fin b.idx.val,
      MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩)) *
        MvPolynomial.X ⟨b, j⟩

/-- Defining ideal of the simultaneous one-step algebra modification of `B` relative to `x`. -/
noncomputable def allModIdeal (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Ideal (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  Ideal.span (Set.range (badRelPoly x (B := B)))

/-- Simultaneous one-step Hochster algebra modification of `B`, remaining in `Type u`. -/
abbrev AllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : Type u :=
  MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B ⧸ allModIdeal R x B

/-- Canonical `B`-algebra map `B →ₐ[R] AllMod R x B`. -/
noncomputable def toAllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : B →ₐ[R] AllMod R x B :=
  (Ideal.Quotient.mkₐ R (allModIdeal R x B)).comp
    (IsScalarTower.toAlgHom R B (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B))

lemma toAllMod_apply {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (a : B) :
    toAllMod R x B a = Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C a) := rfl

lemma toAllMod_badRel_mem {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    ∃ y : Fin b.idx.val → AllMod R x B,
      toAllMod R x B b.elem =
        ∑ j : Fin b.idx.val,
          algebraMap R (AllMod R x B) (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩) * y j := by
  refine ⟨fun j ↦ Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.X ⟨b, j⟩), ?_⟩
  have hmem : badRelPoly x b ∈ allModIdeal R x B := Ideal.subset_span ⟨b, rfl⟩
  have h0 : Ideal.Quotient.mk (allModIdeal R x B) (badRelPoly x b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [badRelPoly, map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, ← toAllMod_apply, AlgHom.commutes]

/-- Single-step helper packing `AllMod R x B` with its ring and `R`-algebra instances. -/
noncomputable def nextIterMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Σ (B' : Type u), Σ' (_ : CommRing B'), Algebra R B' :=
  ⟨AllMod R x B, ⟨inferInstance, inferInstance⟩⟩

/-- Recursive tower of simultaneous algebra modifications `B_n` over `B₀`. -/
noncomputable def IterModData (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    ℕ → Σ (B : Type u), Σ' (_ : CommRing B), Algebra R B
  | 0 => ⟨B₀, ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
    let prev := IterModData R x B₀ n
    @nextIterMod R _ x prev.1 prev.2.1 prev.2.2

/-- Carrier ring at stage `n` of the iterated modification tower. -/
abbrev IterModRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) : Type u :=
  (IterModData R x B₀ n).1

noncomputable instance iterModCommRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    CommRing (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.1

noncomputable instance iterModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    Algebra R (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.2

/-- Single transition map `IterModRing n →ₐ[R] IterModRing (n + 1)`. -/
noncomputable def iterModStep (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + 1) :=
  @toAllMod R _ x (IterModRing R x B₀ n) (iterModCommRing R x B₀ n)
    (iterModAlgebra R x B₀ n)

/-- Transition map shifted by `k` steps `IterModRing n →ₐ[R] IterModRing (n + k)`. -/
noncomputable def iterModShift (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    ∀ k : ℕ, IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + k)
  | 0 => AlgHom.id R _
  | k + 1 => (iterModStep R x B₀ (n + k)).comp (iterModShift R x B₀ n k)

/-- General transition map `IterModRing m →ₐ[R] IterModRing n` for `m ≤ n`. -/
noncomputable def iterModTrans (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {m n : ℕ} (h : m ≤ n) :
    IterModRing R x B₀ m →ₐ[R] IterModRing R x B₀ n :=
  (Nat.add_sub_of_le h) ▸ iterModShift R x B₀ m (n - m)

private lemma iterModStep_cast (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {u v : ℕ} (h : u = v)
    (z : IterModRing R x B₀ u) :
    iterModStep R x B₀ v (h ▸ z) = congrArg (· + 1) h ▸ iterModStep R x B₀ u z := by
  subst h; rfl

private lemma iterModShift_add (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m a b : ℕ) (z : IterModRing R x B₀ m) :
    iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z) =
      (Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z := by
  induction b with
  | zero => simp [iterModShift]
  | succ b ih =>
    calc iterModShift R x B₀ (m + a) (b + 1) (iterModShift R x B₀ m a z)
        = iterModStep R x B₀ (m + a + b)
            (iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z)) := rfl
      _ = iterModStep R x B₀ (m + a + b)
            ((Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z) := by rw [ih]
      _ = (Nat.add_assoc m a (b + 1)) ▸
            iterModStep R x B₀ (m + (a + b)) (iterModShift R x B₀ m (a + b) z) :=
            (iterModStep_cast R x B₀ (Nat.add_assoc m a b).symm _).symm ▸ rfl
      _ = (Nat.add_assoc m a (b + 1)) ▸ iterModShift R x B₀ m (a + b + 1) z := rfl

private lemma iterModShift_cast {R : Type u} [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m d : ℕ) {k : ℕ} (hk : m + d = k)
    (z : IterModRing R x B₀ m) :
    (hk ▸ iterModShift R x B₀ m d) z = hk ▸ (iterModShift R x B₀ m d z) := by
  subst hk; rfl

private lemma iterModTrans_succ (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) (z : IterModRing R x B₀ n) :
    iterModTrans R x B₀ (Nat.le_succ n) z = iterModStep R x B₀ n z := by
  have h : ∀ (d : ℕ) (hd : n + d = n + 1),
      (hd ▸ iterModShift R x B₀ n d) z = iterModStep R x B₀ n z := by
    intro d hd
    obtain rfl : d = 1 := by omega
    rfl
  exact h ((n + 1) - n) (Nat.add_sub_of_le (Nat.le_succ n))

instance iterModDirectedSystem (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    DirectedSystem (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) where
  map_self m z := by
    change ((Nat.add_sub_of_le (le_refl m)) ▸ iterModShift R x B₀ m (m - m)) z = z
    have haux : ∀ (d : ℕ) (hd : m + d = m), (hd ▸ iterModShift R x B₀ m d) z = z := by
      intro d hd
      obtain rfl : d = 0 := by omega
      rfl
    exact haux (m - m) (Nat.add_sub_of_le (le_refl m))
  map_map {k n m} hmn hnk z := by
    have hmk : m ≤ k := le_trans hmn hnk
    change ((Nat.add_sub_of_le hnk ▸ iterModShift R x B₀ n (k - n))
      ((Nat.add_sub_of_le hmn ▸ iterModShift R x B₀ m (n - m)) z)) =
      (Nat.add_sub_of_le hmk ▸ iterModShift R x B₀ m (k - m)) z
    have haux : ∀ (d₁ d₂ d₃ : ℕ) (h₁ : m + d₁ = n) (h₂ : n + d₂ = k) (h₃ : m + d₃ = k),
        ((h₂ ▸ iterModShift R x B₀ n d₂) ((h₁ ▸ iterModShift R x B₀ m d₁) z)) =
          (h₃ ▸ iterModShift R x B₀ m d₃) z := by
      intro d₁ d₂ d₃ h₁ h₂ h₃
      obtain rfl : d₃ = d₁ + d₂ := by omega
      subst h₁ h₂
      rw [iterModShift_add, iterModShift_cast]
    exact haux (n - m) (k - n) (k - m)
      (Nat.add_sub_of_le hmn) (Nat.add_sub_of_le hnk) (Nat.add_sub_of_le hmk)

/-- Hochster's colimit algebra modification `ColimMod R x B₀` in the same universe as `B₀`. -/
abbrev ColimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Type u :=
  Ring.DirectLimit (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom)

/-- Canonical `R`-algebra structure on `ColimMod R x B₀`. -/
@[instance_reducible]
noncomputable def colimModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Algebra R (ColimMod R x B₀) :=
  ((Ring.DirectLimit.of (IterModRing R x B₀)
      (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) 0).comp
    (algebraMap R B₀)).toAlgebra

lemma colimMod_of_algebraMap {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (n : ℕ) (r : R) :
    let _ := colimModAlgebra R x B₀
    Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (algebraMap R (IterModRing R x B₀ n) r) =
      algebraMap R (ColimMod R x B₀) r := by
  let _ := colimModAlgebra R x B₀
  have h0n : 0 ≤ n := Nat.zero_le n
  calc Ring.DirectLimit.of _ _ n (algebraMap R (IterModRing R x B₀ n) r)
      = Ring.DirectLimit.of _ _ n
          (iterModTrans R x B₀ h0n (algebraMap R (IterModRing R x B₀ 0) r)) := by
          rw [(iterModTrans R x B₀ h0n).commutes]
    _ = Ring.DirectLimit.of _ _ 0 (algebraMap R (IterModRing R x B₀ 0) r) :=
          Ring.DirectLimit.of_f (G := IterModRing R x B₀)
            (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h0n _
    _ = algebraMap R (ColimMod R x B₀) r := rfl

lemma colimMod_of_smul {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (n : ℕ) (r : R) (z : IterModRing R x B₀ n) :
    let _ := colimModAlgebra R x B₀
    Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (r • z) =
      r • Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n z := by
  let _ := colimModAlgebra R x B₀
  change Ring.DirectLimit.of _ _ n (r • z) = algebraMap R (ColimMod R x B₀) r *
    Ring.DirectLimit.of _ _ n z
  rw [Algebra.smul_def, map_mul, colimMod_of_algebraMap]

/-- Any finite tuple of elements in `ColimMod R x B₀` lifts to a single finite stage `n`. -/
lemma colimMod_exists_common_stage {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ {l : ℕ} (z : Fin l → ColimMod R x B₀),
      ∃ (n : ℕ) (y : Fin l → IterModRing R x B₀ n),
        ∀ a : Fin l,
          Ring.DirectLimit.of (IterModRing R x B₀)
            (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (y a) = z a
  | 0, _ => ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, z => by
    obtain ⟨n₁, y₁, hy₁⟩ := colimMod_exists_common_stage (fun a : Fin l ↦ z a.castSucc)
    obtain ⟨n₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (z (Fin.last l))
    let k := max n₁ n₂
    have h₁k : n₁ ≤ k := le_max_left _ _
    have h₂k : n₂ ≤ k := le_max_right _ _
    refine ⟨k, Fin.snoc (fun a ↦ iterModTrans R x B₀ h₁k (y₁ a))
      (iterModTrans R x B₀ h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₁k (y₁ b)).trans (hy₁ b)

/-- `x` is weakly regular on the colimit modification algebra `ColimMod R x B₀`. -/
theorem isWeaklyRegular_colimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    IsWeaklyRegular (ColimMod R x B₀) x := by
  let _ := colimModAlgebra R x B₀
  rw [isWeaklyRegular_iff_syzygy]
  intro k a r hrel
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  obtain ⟨n₁, a₁, ha₁⟩ := Ring.DirectLimit.exists_of a
  obtain ⟨n₂, r₂, hr₂⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let n₀ := max n₁ n₂
  let a₀ := iterModTrans R x B₀ (le_max_left n₁ n₂) a₁
  let r₀ := fun j ↦ iterModTrans R x B₀ (le_max_right n₁ n₂) (r₂ j)
  have ha₀ : ofC n₀ a₀ = a :=
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_left n₁ n₂) a₁).trans ha₁
  have hr₀ : ∀ j, ofC n₀ (r₀ j) = r j := fun j ↦
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_right n₁ n₂) (r₂ j)).trans
      (hr₂ j)
  have hzero : ofC n₀ (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
      ∑ j : Fin k.val,
        algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j) = 0 := by
    rw [map_sub, map_mul, map_sum, colimMod_of_algebraMap, ha₀]
    have hsum : (∑ j : Fin k.val, ofC n₀
        (algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hr₀]
    rw [hsum, hrel, sub_self]
  obtain ⟨n, hn₀, hdiff⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hnrel : algebraMap R (IterModRing R x B₀ n) x[k] * iterModTrans R x B₀ hn₀ a₀ =
      ∑ j : Fin k.val,
        algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
          iterModTrans R x B₀ hn₀ (r₀ j) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hn₀
        (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
          ∑ j : Fin k.val,
            algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
              r₀ j) = 0 := hdiff
    rw [map_sub, map_mul, map_sum, (iterModTrans R x B₀ hn₀).commutes] at hmap
    have hsum : (∑ j : Fin k.val,
        iterModTrans R x B₀ hn₀
          (algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            iterModTrans R x B₀ hn₀ (r₀ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hn₀).commutes]
    rw [hsum] at hmap
    exact hmap
  let b : BadRel R x (IterModRing R x B₀ n) :=
    ⟨k, iterModTrans R x B₀ hn₀ a₀, fun j ↦ iterModTrans R x B₀ hn₀ (r₀ j), hnrel⟩
  obtain ⟨y, hy⟩ := toAllMod_badRel_mem b
  let φ : AllMod R x (IterModRing R x B₀ n) →+* ColimMod R x B₀ := ofC (n + 1)
  refine ⟨fun j ↦ φ (y j), ?_⟩
  have hof_succ : ofC n b.elem = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := by
    change ofC n b.elem = ofC (n + 1) (iterModStep R x B₀ n b.elem)
    rw [← iterModTrans_succ]
    exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (Nat.le_succ n) b.elem).symm
  have hy_all : φ (toAllMod R x (IterModRing R x B₀ n) b.elem) =
      φ (∑ j : Fin k.val,
        algebraMap R (AllMod R x (IterModRing R x B₀ n))
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) :=
    congrArg φ hy
  calc a = ofC n₀ a₀ := ha₀.symm
    _ = ofC n b.elem :=
        (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
          (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) hn₀ a₀).symm
    _ = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := hof_succ
    _ = φ (∑ j : Fin k.val,
          algebraMap R (AllMod R x (IterModRing R x B₀ n))
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) := hy_all
    _ = ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            φ (y j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        exact congrArg (· * φ (y j)) (colimMod_of_algebraMap (n + 1) _)

end ModificationColimit

/-! ### Finite Modification Witnesses and Weighted-Degree Denominator Bound -/

section ModWitnessSection

/-- Index type for variables added during the first `k` steps of a finite modification witness. -/
abbrev VarIdx {xLen len : ℕ} (idx : Fin len → Fin xLen) (k : ℕ) (hk : k ≤ len) : Type 0 :=
  Σ s : Fin k, Fin (idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val

/-- Inclusion of variables from prefix `s` to prefix `t` (`s ≤ t ≤ len`). -/
def varLift {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) :
    VarIdx idx s hs → VarIdx idx t ht :=
  fun ⟨u, j⟩ ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩

/-- A finite triangular modification witness showing `1 ∈ Ideal.ofList x • ⊤` in a finite sequence
of single algebra modifications starting at `B₀`. -/
structure ModWitness (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] where
  /-- Number of modification steps. -/
  len : ℕ
  /-- Index `idx t < x.length` for step `t`. -/
  idx : Fin len → Fin x.length
  /-- Polynomial representing the killed element `a_t` in variables `< t`. -/
  stepA : ∀ t : Fin len, MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Polynomials representing the syzygy coefficients `r_{t, j}` in variables `< t`. -/
  stepR : ∀ t : Fin len, Fin (idx t).val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Cofactors witnessing `x[idx t] * a_t - ∑ x[j] * r_{t,j} ∈ (rel_0, ..., rel_{t-1})`. -/
  stepH : ∀ t : Fin len, Fin t.val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Exactness of each syzygy modulo prior modification relations. -/
  stepEq : ∀ t : Fin len,
    MvPolynomial.C (algebraMap R B₀ x[idx t]) * stepA t -
      ∑ j : Fin (idx t).val,
        MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
          stepR t j =
      ∑ s : Fin t.val,
        stepH t s *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (stepA ⟨s.val, lt_trans s.isLt t.isLt⟩) -
            ∑ j : Fin (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B₀
                    (x.get ⟨j.val, lt_trans j.isLt (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)
  /-- Solution polynomials `solQ` expressing `1` as `∑ x_k * solQ_k` modulo all relations. -/
  solQ : Fin x.length → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Cofactors witnessing `1 - ∑ x_k * solQ_k ∈ (rel_0, ..., rel_{len-1})`. -/
  solK : Fin len → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Exactness of `1 ∈ (x)` modulo the modification relations. -/
  solEq :
    (1 : MvPolynomial (VarIdx idx len (le_refl len)) B₀) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B₀ x[k]) * solQ k =
      ∑ t : Fin len,
        solK t *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt t.isLt) (ht := le_refl len) (le_of_lt t.isLt))
              (stepA t) -
            ∑ j : Fin (idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)

/-- Push a `ModWitness` forward along any `R`-algebra homomorphism `f : B₀ →ₐ[R] B₁`. -/
noncomputable def ModWitness.map {R : Type u} [CommRing R] {x : List R}
    {B₀ B₁ : Type u} [CommRing B₀] [Algebra R B₀] [CommRing B₁] [Algebra R B₁]
    (f : B₀ →ₐ[R] B₁) (w : ModWitness R x B₀) : ModWitness R x B₁ where
  len := w.len
  idx := w.idx
  stepA t := MvPolynomial.map f.toRingHom (w.stepA t)
  stepR t j := MvPolynomial.map f.toRingHom (w.stepR t j)
  stepH t s := MvPolynomial.map f.toRingHom (w.stepH t s)
  stepEq t := by
    have hf : ∀ r : R, f.toRingHom (algebraMap R B₀ r) = algebraMap R B₁ r := f.commutes
    have h := congrArg (MvPolynomial.map f.toRingHom) (w.stepEq t)
    simp only [map_sub, map_mul, map_sum, MvPolynomial.map_C, hf,
      MvPolynomial.map_rename, MvPolynomial.map_X] at h
    exact h
  solQ k := MvPolynomial.map f.toRingHom (w.solQ k)
  solK t := MvPolynomial.map f.toRingHom (w.solK t)
  solEq := by
    have hf : ∀ r : R, f.toRingHom (algebraMap R B₀ r) = algebraMap R B₁ r := f.commutes
    have h := congrArg (MvPolynomial.map f.toRingHom) w.solEq
    simp only [map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C, hf,
      MvPolynomial.map_rename, MvPolynomial.map_X] at h
    exact h

/-- A `ModWitness` over `B₀` yields `1 ∈ Ideal.ofList x • ⊤` in any weakly `x`-regular
`B₀`-algebra `C`. -/
theorem ModWitness.one_mem_of_isWeaklyRegular {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {C : Type v} [CommRing C] [Algebra R C] [Algebra B₀ C] [IsScalarTower R B₀ C]
    (hreg : IsWeaklyRegular C x) :
    (1 : C) ∈ (Ideal.ofList x • (⊤ : Submodule R C)) := by
  have hsyz := (isWeaklyRegular_iff_syzygy x).mp hreg
  have hprefix : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ y : VarIdx w.idx k hk → C,
        ∀ s : Fin k,
          MvPolynomial.eval₂ (algebraMap B₀ C)
              (fun v ↦ y (varLift w.idx (hs := le_of_lt (lt_of_lt_of_le s.isLt hk)) (ht := hk)
                (le_of_lt s.isLt) v))
              (w.stepA ⟨s.val, lt_of_lt_of_le s.isLt hk⟩) =
            ∑ j : Fin (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val,
              algebraMap R C
                  (x.get ⟨j.val, lt_trans j.isLt
                    (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).isLt⟩) *
                y ⟨s, j⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun ⟨s, _⟩ ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hk
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin w.len := ⟨k, hk⟩
      let aVal : C := MvPolynomial.eval₂ (algebraMap B₀ C) y₀ (w.stepA t)
      let rVal : Fin (w.idx t).val → C :=
        fun j ↦ MvPolynomial.eval₂ (algebraMap B₀ C) y₀ (w.stepR t j)
      have hrel : algebraMap R C x[w.idx t] * aVal =
          ∑ j : Fin (w.idx t).val,
            algebraMap R C (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * rVal j := by
        have heq := congrArg (MvPolynomial.eval₂ (algebraMap B₀ C) y₀) (w.stepEq t)
        simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename,
          ← IsScalarTower.algebraMap_apply R B₀ C] at heq
        have hzero : (∑ s : Fin t.val,
            MvPolynomial.eval₂ (algebraMap B₀ C) y₀ (w.stepH t s) *
              (MvPolynomial.eval₂ (algebraMap B₀ C)
                  (y₀ ∘ varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                    (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
                  (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩) -
                ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                  algebraMap R C
                      (x.get ⟨j.val, lt_trans j.isLt
                        (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                    y₀ ⟨s, j⟩)) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hs : MvPolynomial.eval₂ (algebraMap B₀ C)
              (y₀ ∘ varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
              (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩) =
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              algebraMap R C
                  (x.get ⟨j.val, lt_trans j.isLt
                    (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                y₀ ⟨s, j⟩ := hy₀ s
          rw [hs, sub_self, mul_zero]
        rw [hzero] at heq
        exact sub_eq_zero.mp heq
      obtain ⟨yk, hyk⟩ := hsyz (w.idx t) aVal rVal hrel
      let y₁ : VarIdx w.idx (k + 1) hk → C := fun ⟨s, j⟩ ↦
        if hs : s.val < k then y₀ ⟨⟨s.val, hs⟩, j⟩
        else yk (Fin.cast (by
          have hs_lt := s.isLt
          have : s.val = k := by omega
          congr 2; exact Fin.ext this) j)
      refine ⟨y₁, fun s ↦ ?_⟩
      by_cases hs : s.val < k
      · have hcast : MvPolynomial.eval₂ (algebraMap B₀ C)
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt (lt_of_lt_of_le s.isLt hk)) (ht := hk)
              (le_of_lt s.isLt) v))
            (w.stepA ⟨s.val, lt_of_lt_of_le s.isLt hk⟩) =
          MvPolynomial.eval₂ (algebraMap B₀ C)
            (fun v ↦ y₀ (varLift w.idx (hs := le_of_lt (lt_of_lt_of_le hs (Nat.le_of_succ_le hk)))
              (ht := Nat.le_of_succ_le hk) (le_of_lt hs) v))
            (w.stepA ⟨s.val, lt_of_lt_of_le hs (Nat.le_of_succ_le hk)⟩) := by
          congr 1
          ext ⟨u, ju⟩
          simp [y₁, varLift, lt_trans u.isLt hs]
        rw [hcast, hy₀ ⟨s.val, hs⟩]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, hs]
      · have hs_lt := s.isLt
        have hsk : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        subst hsk
        have heval : MvPolynomial.eval₂ (algebraMap B₀ C)
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt t.isLt) (ht := hk)
              (by dsimp only [t]; omega) v))
            (w.stepA t) = aVal := by
          dsimp only [aVal]
          congr 1
          ext ⟨u, ju⟩
          have hlt : u.val < k := by dsimp only [t] at u; exact u.isLt
          simp [y₁, varLift, hlt]
        rw [heval, hyk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁]
  obtain ⟨y, hy⟩ := hprefix w.len (le_refl w.len)
  have hsol := congrArg (MvPolynomial.eval₂ (algebraMap B₀ C) y) w.solEq
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename,
    ← IsScalarTower.algebraMap_apply R B₀ C] at hsol
  have hzero : (∑ t : Fin w.len,
      MvPolynomial.eval₂ (algebraMap B₀ C) y (w.solK t) *
        (MvPolynomial.eval₂ (algebraMap B₀ C)
            (y ∘ varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            algebraMap R C (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * y ⟨t, j⟩)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht : MvPolynomial.eval₂ (algebraMap B₀ C)
        (y ∘ varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
        (w.stepA t) =
      ∑ j : Fin (w.idx t).val,
        algebraMap R C (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * y ⟨t, j⟩ := hy t
    rw [ht, sub_self, mul_zero]
  have heq : (1 : C) - ∑ k : Fin x.length,
      algebraMap R C x[k] * MvPolynomial.eval₂ (algebraMap B₀ C) y (w.solQ k) = 0 :=
    hsol.trans hzero
  exact (mem_ofList_smul_top_iff x 1).mpr
    ⟨fun k ↦ MvPolynomial.eval₂ (algebraMap B₀ C) y (w.solQ k), (sub_eq_zero.mp heq)⟩

@[simp]
lemma varLift_apply {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) (u : Fin s)
    (j : Fin (idx ⟨u.val, lt_of_lt_of_le u.isLt hs⟩).val) :
    varLift idx (hs := hs) (ht := ht) hst ⟨u, j⟩ = ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩ := rfl

lemma modWitness_map_len {R : Type u} [CommRing R] {x : List R}
    {B₀ B₁ : Type u} [CommRing B₀] [Algebra R B₀] [CommRing B₁] [Algebra R B₁]
    (f : B₀ →ₐ[R] B₁) (w : ModWitness R x B₀) : (w.map f).len = w.len := by
  dsimp only [ModWitness.map]

end ModWitnessSection

/-! ### Weighted-Degree Uniform Denominator Bound -/

section AlmostRegularBound

/-- `(B₀, δ)` is `x`-almost regular if `δ` pushes every `x`-syzygy into `(x.take k) • B₀`. -/
def AlmostRegular {R : Type u} [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (δ : B₀) : Prop :=
  ∀ (k : Fin x.length) (a : B₀) (r : Fin k.val → B₀),
    algebraMap R B₀ x[k] * a =
      ∑ j : Fin k.val, algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
    ∃ q : Fin k.val → B₀,
      δ * a = ∑ j : Fin k.val, algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j

/-- Weighted degree of a monomial `α` with respect to stage weights `wt : ℕ → ℕ`. -/
def wdegMono {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) : ℕ :=
  α.sum fun v e ↦ wt v.1.val * e

lemma wdegMono_eq_sum {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) :
    wdegMono wt α = α.sum fun v e ↦ e * wt v.1.val := by
  dsimp only [wdegMono]
  congr 1; funext v e; exact mul_comm _ _

lemma wdegMono_zero {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} : wdegMono wt (0 : VarIdx idx k hk →₀ ℕ) = 0 := by
  simp [wdegMono]

lemma wdegMono_single {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (v : VarIdx idx k hk) :
    wdegMono wt (Finsupp.single v 1) = wt v.1.val := by
  simp [wdegMono]

lemma wdegMono_add {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α β : VarIdx idx k hk →₀ ℕ) :
    wdegMono wt (α + β) = wdegMono wt α + wdegMono wt β := by
  classical
  simp only [wdegMono]
  rw [Finsupp.sum_add_index'] <;> simp [mul_add]

lemma wdegMono_mapDomain_varLift {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len) (hst : s ≤ t) (α : VarIdx idx s hs →₀ ℕ) :
    wdegMono wt (α.mapDomain (varLift idx (ht := ht) hst)) = wdegMono wt α := by
  classical
  simp only [wdegMono]
  rw [Finsupp.sum_mapDomain_index]
  · simp [varLift]
  · simp
  · intro _ _ _; rw [mul_add]

/-- Weighted total degree of a multivariate polynomial over `B₀`. -/
noncomputable def wdegPoly {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P : MvPolynomial (VarIdx idx k hk) B₀) : ℕ :=
  P.support.sup (wdegMono wt)

lemma wdegPoly_C {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (c : B₀) :
    wdegPoly wt (MvPolynomial.C c : MvPolynomial (VarIdx idx k hk) B₀) = 0 := by
  classical
  by_cases hc : c = 0
  · simp [hc, wdegPoly]
  · simp [wdegPoly, MvPolynomial.support_C, hc, wdegMono_zero]

lemma wdegPoly_X {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (v : VarIdx idx k hk) :
    wdegPoly wt (MvPolynomial.X v : MvPolynomial (VarIdx idx k hk) B₀) ≤ wt v.1.val := by
  classical
  refine Finset.sup_le fun α hα ↦ ?_
  have h1 : α ∈ (MvPolynomial.monomial (Finsupp.single v 1) (1 : B₀)).support := hα
  have hsub := MvPolynomial.support_monomial_subset h1
  rw [Finset.mem_singleton] at hsub
  rw [hsub, wdegMono_single]

lemma wdegPoly_add {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P Q : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt (P + Q) ≤ max (wdegPoly wt P) (wdegPoly wt Q) := by
  classical
  refine Finset.sup_le fun α hα ↦ ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hP | hQ
  · exact le_trans (Finset.le_sup hP) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hQ) (le_max_right _ _)

lemma wdegPoly_mul {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P Q : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt (P * Q) ≤ wdegPoly wt P + wdegPoly wt Q := by
  classical
  refine Finset.sup_le fun γ hγ ↦ ?_
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [wdegMono_add]
  exact Nat.add_le_add (Finset.le_sup hα) (Finset.le_sup hβ)

lemma wdegPoly_rename_varLift {B₀ : Type u} [CommRing B₀] {xLen len : ℕ}
    {idx : Fin len → Fin xLen} (wt : ℕ → ℕ) {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len)
    (hst : s ≤ t) (P : MvPolynomial (VarIdx idx s hs) B₀) :
    wdegPoly wt (MvPolynomial.rename (varLift idx (ht := ht) hst) P) ≤ wdegPoly wt P := by
  classical
  refine Finset.sup_le fun β hβ ↦ ?_
  obtain ⟨α, rfl, hα⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hβ)
  rw [wdegMono_mapDomain_varLift]
  exact Finset.le_sup (MvPolynomial.mem_support_iff.mpr hα)

lemma wdegPoly_rename_varLift_eq {B₀ : Type u} [CommRing B₀] {xLen len : ℕ}
    {idx : Fin len → Fin xLen} (wt₁ wt₂ : ℕ → ℕ) {k : ℕ} {hk : k ≤ len}
    (hwt : ∀ s < k, wt₁ s = wt₂ s) (P : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt₁ P = wdegPoly wt₂ P := by
  simp only [wdegPoly]
  congr 1
  ext α
  simp only [wdegMono]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [hwt v.1.val v.1.isLt]

/-- Combinatorial stage weights assigned recursively up to prefix `k`. -/
noncomputable def stepWtUpTo {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let wt := stepWtUpTo w k
    if hk : k < w.len then
      let t : Fin w.len := ⟨k, hk⟩
      let d := max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val))
      fun n ↦ if n = k then d + 1 else wt n
    else wt

lemma stepWtUpTo_succ_of_lt {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k : ℕ} (hk : k < w.len) :
    let wt := stepWtUpTo w k
    let t : Fin w.len := ⟨k, hk⟩
    stepWtUpTo w (k + 1) k =
      max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
  dsimp only [stepWtUpTo]
  simp [hk]

lemma stepWtUpTo_agree {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k₁ k₂ s : ℕ} (h₁ : s < k₁) (h₂ : s < k₂) :
    stepWtUpTo w k₁ s = stepWtUpTo w k₂ s := by
  have hle : ∀ m k, k ≤ m → s < k → stepWtUpTo w k s = stepWtUpTo w m s := by
    intro m k hkm hsk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hk : k = m + 1
      · subst hk; rfl
      · have hle' : k ≤ m := by omega
        rw [ih hle']
        dsimp only [stepWtUpTo]
        split_ifs with hm
        · dsimp only
          simp [show s ≠ m by omega]
        · rfl
  exact (hle (max k₁ k₂) k₁ (le_max_left _ _) h₁).trans
    (hle (max k₁ k₂) k₂ (le_max_right _ _) h₂).symm

/-- Combinatorial weight of a `ModWitness`, independent of `δ`. -/
noncomputable def ModWitness.witnessWeight {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ :=
  let wt := stepWtUpTo w w.len
  max (Finset.univ.sup fun k : Fin x.length ↦ wdegPoly wt (w.solQ k))
    (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)

/-- Homogenized `B₀`-linear evaluation of degree `D` substituting `⟨s, j⟩ ↦ y s j / δ^{wt s}`. -/
noncomputable def homEval {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀)
    (D : ℕ) {k : ℕ} (hk : k ≤ len) :
    MvPolynomial (VarIdx idx k hk) B₀ →ₗ[B₀] B₀ :=
  (MvPolynomial.basisMonomials (VarIdx idx k hk) B₀).constr B₀ fun α ↦
    δ ^ (D - wdegMono wt α) * α.prod fun v e ↦ (y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2) ^ e

lemma homEval_monomial {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (α : VarIdx idx k hk →₀ ℕ) (c : B₀) :
    homEval wt δ y D hk (MvPolynomial.monomial α c) =
      c * (δ ^ (D - wdegMono wt α) *
        α.prod fun v e ↦ (y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2) ^ e) := by
  have hmon : MvPolynomial.monomial α c = c • MvPolynomial.basisMonomials (VarIdx idx k hk) B₀ α :=
    by rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, homEval, Module.Basis.constr_basis, smul_eq_mul]

lemma homEval_C {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (c : B₀) :
    homEval wt δ y D hk (MvPolynomial.C c) = δ ^ D * c := by
  rw [MvPolynomial.C_apply, homEval_monomial, wdegMono_zero, Nat.sub_zero, Finsupp.prod_zero_index,
    mul_one, mul_comm]

lemma homEval_X {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (v : VarIdx idx k hk) :
    homEval wt δ y D hk (MvPolynomial.X v) =
      δ ^ (D - wt v.1.val) * y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2 := by
  rw [MvPolynomial.X, homEval_monomial, one_mul, wdegMono_single, Finsupp.prod_single_index]
  · rw [pow_one]
  · simp

lemma homEval_mul {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D₁ D₂ : ℕ)
    {k : ℕ} (hk : k ≤ len) (P Q : MvPolynomial (VarIdx idx k hk) B₀)
    (hP : wdegPoly wt P ≤ D₁) (hQ : wdegPoly wt Q ≤ D₂) :
    homEval wt δ y (D₁ + D₂) hk (P * Q) = homEval wt δ y D₁ hk P * homEval wt δ y D₂ hk Q := by
  classical
  have hPeq : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) :=
    MvPolynomial.as_sum P
  have hQeq : Q = ∑ β ∈ Q.support, MvPolynomial.monomial β (Q.coeff β) :=
    MvPolynomial.as_sum Q
  conv_lhs => rw [hPeq, hQeq, Finset.sum_mul]
  conv_rhs => rw [hPeq, hQeq]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, homEval_monomial, homEval_monomial, homEval_monomial]
  have hwα : wdegMono wt α ≤ D₁ := le_trans (Finset.le_sup hα) hP
  have hwβ : wdegMono wt β ≤ D₂ := le_trans (Finset.le_sup hβ) hQ
  have hsub : D₁ + D₂ - wdegMono wt (α + β) = (D₁ - wdegMono wt α) + (D₂ - wdegMono wt β) := by
    rw [wdegMono_add]; omega
  rw [hsub, pow_add, Finsupp.prod_add_index']
  · ring
  · intro _; simp
  · intro _ _ _; rw [pow_add]

lemma homEval_rename_varLift {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len) (hst : s ≤ t)
    (P : MvPolynomial (VarIdx idx s hs) B₀) :
    homEval wt δ y D ht (MvPolynomial.rename (varLift idx (ht := ht) hst) P) =
      homEval wt δ y D hs P := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.rename_monomial, homEval_monomial, homEval_monomial,
    wdegMono_mapDomain_varLift, Finsupp.prod_mapDomain_index]
  · rfl
  · intro _; simp
  · intro _ _ _; rw [pow_add]

/-- **Uniform Almost-Regular Denominator Bound**: for any `ModWitness w` over `B₀` and any `δ`
such that `(B₀, δ)` is `x`-almost regular, `δ ^ w.witnessWeight ∈ Ideal.ofList x • ⊤`.
The exponent `w.witnessWeight` is completely independent of `δ`. -/
theorem ModWitness.pow_mem_of_almostRegular {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {δ : B₀} (hreg : AlmostRegular x B₀ δ) :
    δ ^ w.witnessWeight ∈ (Ideal.ofList x • (⊤ : Submodule R B₀)) := by
  let wt : ℕ → ℕ := stepWtUpTo w w.len
  have hwt_step : ∀ (t : Fin w.len),
      wt t.val =
        max (wdegPoly wt (w.stepA t))
          (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
    intro t
    have heq1 : wt t.val = stepWtUpTo w (t.val + 1) t.val :=
      stepWtUpTo_agree w t.isLt (Nat.lt_succ_self t.val)
    rw [heq1]
    dsimp only [stepWtUpTo]
    simp only [t.isLt, dite_true, ↓reduceIte]
    have hagree : ∀ s < t.val, stepWtUpTo w t.val s = wt s := fun s hs ↦
      stepWtUpTo_agree w hs (lt_trans hs t.isLt)
    congr 1
    refine congrArg₂ max (wdegPoly_rename_varLift_eq _ _ hagree _) (congrArg₂ max ?_ ?_)
    · refine Finset.sup_congr rfl fun j _ ↦ wdegPoly_rename_varLift_eq _ _ hagree _
    · refine Finset.sup_congr rfl fun s _ ↦ ?_
      rw [wdegPoly_rename_varLift_eq _ _ hagree _, hagree s.val s.isLt]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ y : ∀ s : Fin k, Fin (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val → B₀,
        ∀ s : Fin k,
          let yFull : ∀ u : Fin w.len, Fin (w.idx u).val → B₀ := fun u j ↦
            if hu : u.val < k then y ⟨u.val, hu⟩ (Fin.cast rfl j)
            else 0
          let t : Fin w.len := ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
          δ * homEval wt δ yFull (wt s.val - 1) (le_of_lt t.isLt) (w.stepA t) =
            ∑ j : Fin (w.idx t).val,
              algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * y s j := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hk
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin w.len := ⟨k, hk⟩
      let yFull₀ : ∀ u : Fin w.len, Fin (w.idx u).val → B₀ := fun u j ↦
        if hu : u.val < k then y₀ ⟨u.val, hu⟩ (Fin.cast rfl j)
        else 0
      let D : ℕ := wt k - 1
      have hwt_pos : 0 < wt k := by
        rw [hwt_step t]
        exact Nat.succ_pos _
      have hD_succ : D + 1 = wt k := Nat.sub_add_cancel hwt_pos
      have hdA : wdegPoly wt (w.stepA t) ≤ D := by
        have ht := hwt_step t
        dsimp only [D, t] at *
        omega
      have hdR : ∀ j : Fin (w.idx t).val, wdegPoly wt (w.stepR t j) ≤ D := by
        intro j
        have ht := hwt_step t
        have hj : wdegPoly wt (w.stepR t j) ≤
            Finset.univ.sup (fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j)) :=
          Finset.le_sup (f := fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.mem_univ j)
        dsimp only [D, t] at *
        omega
      have hdH : ∀ s : Fin k, wdegPoly wt (w.stepH t s) + wt s.val ≤ D := by
        intro s
        have ht := hwt_step t
        have hs : wdegPoly wt (w.stepH t s) + wt s.val ≤
            Finset.univ.sup (fun s : Fin k ↦ wdegPoly wt (w.stepH t s) + wt s.val) :=
          Finset.le_sup (f := fun s : Fin k ↦ wdegPoly wt (w.stepH t s) + wt s.val)
            (Finset.mem_univ s)
        dsimp only [D, t] at *
        omega
      let aVal : B₀ := homEval wt δ yFull₀ D (le_of_lt t.isLt) (w.stepA t)
      let rVal : Fin (w.idx t).val → B₀ :=
        fun j ↦ homEval wt δ yFull₀ D (le_of_lt t.isLt) (w.stepR t j)
      have hsyz : algebraMap R B₀ x[w.idx t] * aVal =
          ∑ j : Fin (w.idx t).val,
            algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * rVal j := by
        apply sub_eq_zero.mp
        have heq := congrArg (homEval wt δ yFull₀ D (le_of_lt t.isLt)) (w.stepEq t)
        rw [map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at heq
        have hsumR : homEval wt δ yFull₀ D (le_of_lt t.isLt)
            (∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                w.stepR t j) =
            ∑ j : Fin (w.idx t).val,
              algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * rVal j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
        rw [hsumR] at heq
        refine heq.trans ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        let s' : Fin w.len := ⟨s.val, lt_trans s.isLt hk⟩
        have hrel_deg : wdegPoly wt
            (MvPolynomial.rename (varLift w.idx (hs := le_of_lt s'.isLt)
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) ≤ wt s.val := by
          rw [sub_eq_add_neg]
          refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ?_)
          · have hs_le : wdegPoly wt (w.stepA s') ≤ wt s'.val := by
              have hs_eq := hwt_step s'
              omega
            exact le_trans
              (wdegPoly_rename_varLift wt (le_of_lt t.isLt) (le_of_lt s.isLt) (w.stepA s')) hs_le
          · have hneg_deg : ∀ P : MvPolynomial (VarIdx w.idx k (le_of_lt t.isLt)) B₀,
                wdegPoly wt (-P) = wdegPoly wt P := by
              intro P; simp [wdegPoly]
            rw [hneg_deg]
            induction (Finset.univ : Finset (Fin (w.idx s').val)) using Finset.induction with
            | empty => simp [wdegPoly]
            | insert j S hj ihS =>
              rw [Finset.sum_insert hj]
              refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ihS)
              refine le_trans (wdegPoly_mul _ _ _) ?_
              rw [wdegPoly_C, zero_add]
              exact wdegPoly_X _ _
        have hs_le : wt s.val ≤ D := le_trans (Nat.le_add_left _ _) (hdH s)
        have hsplit : D = (D - wt s.val) + wt s.val := (Nat.sub_add_cancel hs_le).symm
        have hH_le : wdegPoly wt (w.stepH t s) ≤ D - wt s.val := by
          have := hdH s; omega
        rw [hsplit, homEval_mul wt δ yFull₀ (D - wt s.val) (wt s.val) (le_of_lt t.isLt)
          _ _ hH_le hrel_deg]
        have hrel_zero : homEval wt δ yFull₀ (wt s.val) (le_of_lt t.isLt)
            (MvPolynomial.rename (varLift w.idx (hs := le_of_lt s'.isLt)
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) = 0 := by
          rw [map_sub, homEval_rename_varLift]
          have hwt_pos_s : 0 < wt s.val := by
            have hs_eq := hwt_step s'
            change 0 < wt s'.val
            omega
          have hs_succ : (wt s.val - 1) + 1 = wt s.val := Nat.sub_add_cancel hwt_pos_s
          have hA_deg : wdegPoly wt (w.stepA s') ≤ wt s.val - 1 := by
            have hs_eq := hwt_step s'
            change wdegPoly wt (w.stepA s') ≤ wt s'.val - 1
            omega
          have hren_eq : homEval wt δ yFull₀ (wt s.val) (le_of_lt s'.isLt) (w.stepA s') =
              δ * homEval wt δ yFull₀ (wt s.val - 1) (le_of_lt s'.isLt) (w.stepA s') := by
            have h1 : w.stepA s' = MvPolynomial.C (1 : B₀) * w.stepA s' := by rw [map_one, one_mul]
            conv_lhs => rw [h1, ← hs_succ, add_comm]
            rw [homEval_mul wt δ yFull₀ 1 (wt s.val - 1) (le_of_lt s'.isLt)
              _ _ (by rw [wdegPoly_C]; exact Nat.zero_le 1) hA_deg, homEval_C, pow_one, mul_one]
          rw [hren_eq, hy₀ ⟨s.val, s.isLt⟩, map_sum]
          refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, homEval_X, Nat.sub_self,
            pow_zero, one_mul]
          simp [yFull₀, show s.val < k from s.isLt]
        rw [hrel_zero, mul_zero]
      obtain ⟨yk, hyk⟩ := hreg (w.idx t) aVal rVal hsyz
      let y₁ : ∀ s : Fin (k + 1), Fin (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val → B₀ :=
        fun s j ↦
          if hs : s.val < k then y₀ ⟨s.val, hs⟩ (Fin.cast rfl j)
          else yk (Fin.cast (by
            have hs_lt := s.isLt
            have hsk : s.val = k := by omega
            congr 2; exact Fin.ext hsk) j)
      refine ⟨y₁, fun s ↦ ?_⟩
      by_cases hs : s.val < k
      · have hy0s := hy₀ ⟨s.val, hs⟩
        have heq_eval : homEval wt δ (fun u j ↦
              if hu : u.val < k + 1 then y₁ ⟨u.val, hu⟩ (Fin.cast rfl j)
              else 0) (wt s.val - 1) (le_of_lt (lt_trans hs hk)) (w.stepA ⟨s.val, lt_trans hs hk⟩) =
            homEval wt δ yFull₀ (wt s.val - 1) (le_of_lt (lt_trans hs hk))
              (w.stepA ⟨s.val, lt_trans hs hk⟩) := by
          classical
          let P := w.stepA ⟨s.val, lt_trans hs hk⟩
          change homEval wt δ _ _ _ P = homEval wt δ _ _ _ P
          conv_lhs => rw [MvPolynomial.as_sum P]
          conv_rhs => rw [MvPolynomial.as_sum P]
          simp_rw [map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [homEval_monomial, homEval_monomial]
          congr 2
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hvu : v.1.val < k := lt_trans v.1.isLt hs
          simp [yFull₀, y₁, Nat.lt_succ_of_lt hvu, hvu]
        dsimp only at hy0s ⊢
        rw [heq_eval, hy0s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, hs]
      · have hs_lt := s.isLt
        have hsk : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        subst hsk
        have heq_eval : homEval wt δ (fun u j ↦
              if hu : u.val < k + 1 then y₁ ⟨u.val, hu⟩ (Fin.cast rfl j)
              else 0) D (le_of_lt t.isLt) (w.stepA t) = aVal := by
          classical
          change homEval wt δ _ _ _ (w.stepA t) = homEval wt δ yFull₀ _ _ (w.stepA t)
          conv_lhs => rw [MvPolynomial.as_sum (w.stepA t)]
          conv_rhs => rw [MvPolynomial.as_sum (w.stepA t)]
          simp_rw [map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [homEval_monomial, homEval_monomial]
          congr 2
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hv : v.1.val < k := by dsimp only [t] at v; exact v.1.isLt
          simp [yFull₀, y₁, hv, Nat.lt_succ_of_lt hv]
        dsimp only at *
        change δ * homEval wt δ _ (wt k - 1) (le_of_lt t.isLt) (w.stepA t) = _
        rw [heq_eval, hyk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁]
  obtain ⟨y, hy⟩ := hbuild w.len (le_refl w.len)
  let N := w.witnessWeight
  have heq := congrArg (homEval wt δ y N (le_refl w.len)) w.solEq
  rw [map_sub, ← map_one MvPolynomial.C, homEval_C, mul_one] at heq
  have hQ_sum : homEval wt δ y N (le_refl w.len)
      (∑ k : Fin x.length, MvPolynomial.C (algebraMap R B₀ x[k]) * w.solQ k) =
      ∑ k : Fin x.length,
        algebraMap R B₀ x[k] * homEval wt δ y N (le_refl w.len) (w.solQ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hK_zero : homEval wt δ y N (le_refl w.len)
      (∑ t : Fin w.len,
        w.solK t *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (w.stepA t) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht_le : wt t.val ≤ N := by
      have h1 : wdegPoly wt (w.solK t) + wt t.val ≤
          Finset.univ.sup (fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) :=
        Finset.le_sup (f := fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)
          (Finset.mem_univ t)
      have h2 : (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) ≤ N :=
        le_max_right _ _
      omega
    have hK_le : wdegPoly wt (w.solK t) ≤ N - wt t.val := by
      have h1 : wdegPoly wt (w.solK t) + wt t.val ≤
          Finset.univ.sup (fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) :=
        Finset.le_sup (f := fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)
          (Finset.mem_univ t)
      have h2 : (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) ≤ N :=
        le_max_right _ _
      omega
    have hrel_deg : wdegPoly wt
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) ≤ wt t.val := by
      rw [sub_eq_add_neg]
      refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ?_)
      · refine le_trans (wdegPoly_rename_varLift _ _ _ _) ?_
        have := hwt_step t
        omega
      · have hneg_deg : ∀ P : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₀,
            wdegPoly wt (-P) = wdegPoly wt P := fun P ↦ by simp [wdegPoly]
        rw [hneg_deg]
        induction (Finset.univ : Finset (Fin (w.idx t).val)) using Finset.induction with
        | empty => simp [wdegPoly]
        | insert j S hj ihS =>
          rw [Finset.sum_insert hj]
          refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ihS)
          refine le_trans (wdegPoly_mul _ _ _) ?_
          rw [wdegPoly_C, zero_add]
          exact wdegPoly_X _ _
    have hsplit : N = (N - wt t.val) + wt t.val := (Nat.sub_add_cancel ht_le).symm
    conv_lhs => rw [hsplit]
    rw [homEval_mul wt δ y (N - wt t.val) (wt t.val) (le_refl w.len) _ _ hK_le hrel_deg]
    have hzero_t : homEval wt δ y (wt t.val) (le_refl w.len)
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) = 0 := by
      rw [map_sub, homEval_rename_varLift]
      have hwt_pos_t : 0 < wt t.val := by rw [hwt_step t]; exact Nat.succ_pos _
      have ht_succ : (wt t.val - 1) + 1 = wt t.val := Nat.sub_add_cancel hwt_pos_t
      have hA_deg : wdegPoly wt (w.stepA t) ≤ wt t.val - 1 := by
        have := hwt_step t; omega
      have hren_eq : homEval wt δ y (wt t.val) (le_of_lt t.isLt) (w.stepA t) =
          δ * homEval wt δ y (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) := by
        have h1 : w.stepA t = MvPolynomial.C (1 : B₀) * w.stepA t := by rw [map_one, one_mul]
        conv_lhs => rw [h1, ← ht_succ, add_comm]
        rw [homEval_mul wt δ y 1 (wt t.val - 1) (le_of_lt t.isLt)
          _ _ (by rw [wdegPoly_C]; exact Nat.zero_le 1) hA_deg, homEval_C, pow_one, mul_one]
      have hy_t := hy t
      have hfull_eq : homEval wt δ
          (fun u j ↦ if hu : u.val < w.len then y ⟨u.val, hu⟩ j else 0)
          (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) =
          homEval wt δ y (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) := by
        classical
        conv_lhs => rw [MvPolynomial.as_sum (w.stepA t)]
        conv_rhs => rw [MvPolynomial.as_sum (w.stepA t)]
        simp_rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [homEval_monomial, homEval_monomial]
        congr 2
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [lt_trans v.1.isLt t.isLt]
      erw [hren_eq, ← hfull_eq, hy_t, map_sum]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, homEval_X, Nat.sub_self, pow_zero,
        one_mul]
    rw [hzero_t, mul_zero]
  rw [hQ_sum, hK_zero] at heq
  exact (mem_ofList_smul_top_iff x (δ ^ N)).mpr
    ⟨fun k ↦ homEval wt δ y N (le_refl w.len) (w.solQ k), sub_eq_zero.mp heq⟩

end AlmostRegularBound

end AlgebraModification


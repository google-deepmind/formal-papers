module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Log
public import PaperLib.Computability.ParameterizedComplexity.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial Parameter Transformations and Compression Lower Bounds

Textbook theory of polynomial parameter transformations (PPTs) between parameterized decision
problems under standard Lean axioms, following Bodlaender, Thomassé, and Yeo (2011) and Fomin,
Lokshtanov, Saurabh, and Zehavi (2019, Chapter 15).

A polynomial parameter transformation from `(A, κA)` to `(B, κB)` is a polynomial-time many-one
reduction `f : α → β` whose output parameter is bounded by a polynomial function of the input
parameter (`κB (f a) ≤ g (κA a)` with `PolynomiallyBounded g`). Every polynomial parameter
transformation is an FPT reduction, composes with OR-cross-compositions, and pulls back polynomial
compressions from `(B, κB)` to `(A, κA)`; contrapositively, if `(A, κA)` admits no polynomial
compression (for instance unless `coNP ⊆ NP/poly`), then neither does `(B, κB)`.

## Main definitions

* `PaperLib.Computability.PolynomiallyBounded`: polynomial growth predicate on `ℕ → ℕ`.
* `PaperLib.Computability.IsPolyParamTransform`: a polynomial-time reduction `f` from `(A, κA)` to
  `(B, κB)` satisfying `κB (f a) ≤ g (κA a)`.
* `PaperLib.Computability.PolyParamTransformable`: existence of a polynomial parameter
  transformation with `PolynomiallyBounded g`.
* `PaperLib.Computability.ORCrossComposes`: OR-cross-composition into a parameterized problem.
* `PaperLib.Computability.HasPolyCompression`, `PaperLib.Computability.HasPolyKernel`:
  polynomial compression and polynomial kernelization of parameterized problems.

## Main results

* `PaperLib.Computability.PolyParamTransformable.refl`,
  `PaperLib.Computability.PolyParamTransformable.trans`: reflexivity and transitivity.
* `PaperLib.Computability.PolyParamTransformable.fptReducible`: every PPT is an FPT reduction.
* `PaperLib.Computability.PolyParamTransformable.hasPolyCompression`: pulling back a polynomial
  compression along a PPT.
* `PaperLib.Computability.PolyParamTransformable.not_hasPolyCompression`,
  `PaperLib.Computability.PolyParamTransformable.not_hasPolyKernel`: transferring compression and
  kernelization lower bounds along a PPT.
* `PaperLib.Computability.PolyParamTransformable.orCrossComposes`: composing an
  OR-cross-composition with a PPT.

## References

* H. L. Bodlaender, S. Thomassé, and A. Yeo, *Kernel bounds for disjoint cycles and disjoint
  paths*, Theoret. Comput. Sci. 412 (2011), no. 35, 4570–4578, doi:10.1016/j.tcs.2011.04.039.
* F. V. Fomin, D. Lokshtanov, S. Saurabh, and M. Zehavi, *Kernelization: Theory of Parameterized
  Preprocessing*, Cambridge University Press, 2019, Chapter 15, doi:10.1017/9781107415157.
-/

public section

namespace PaperLib.Computability

open _root_.Computability Turing

/-! ### Polynomial Growth and Encoding Helpers -/

/-- A function `g : ℕ → ℕ` is *polynomially bounded* if `g n ≤ p.eval n` for some polynomial
`p : Polynomial ℕ`. -/
@[expose] def PolynomiallyBounded (g : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, g n ≤ p.eval n

private lemma polynomiallyBounded_id : PolynomiallyBounded id :=
  ⟨Polynomial.X, fun n ↦ by simp⟩

private lemma polynomiallyBounded_const (c : ℕ) : PolynomiallyBounded (fun _ ↦ c) :=
  ⟨Polynomial.C c, fun _ ↦ by simp⟩

private lemma polynomiallyBounded_add {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n ↦ f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n ↦ by simpa [Polynomial.eval_add] using Nat.add_le_add (hp n) (hq n)⟩

private lemma polynomiallyBounded_mul {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n ↦ f n * g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n ↦ by simpa [Polynomial.eval_mul] using Nat.mul_le_mul (hp n) (hq n)⟩

private lemma polynomiallyBounded_pow {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (d : ℕ) :
    PolynomiallyBounded (fun n ↦ (f n) ^ d) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ d, fun n ↦ by simpa [Polynomial.eval_pow] using Nat.pow_le_pow_left (hp n) d⟩

private lemma polynomiallyBounded_comp_eval (p : Polynomial ℕ) {g : ℕ → ℕ}
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (fun n ↦ p.eval (g n)) := by
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.comp q, fun n ↦ Polynomial.eval_le_eval_comp_of_le p q hq n⟩

private lemma polynomiallyBounded_iff_le {g : ℕ → ℕ} :
    PolynomiallyBounded g ↔ ∃ c d : ℕ, ∀ n, g n ≤ c * (n + 1) ^ d := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.eval 1, p.natDegree, fun n ↦ (hp n).trans ?_⟩
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
  · rintro ⟨c, d, hc⟩
    exact ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n ↦ by simpa using hc n⟩

private lemma computable_poly_eval (p : Polynomial ℕ) :
    Computable (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    have h : (fun n : ℕ ↦ (r + s).eval n) = fun n ↦ r.eval n + s.eval n := by
      funext n; simp
    rw [h]
    exact Primrec.nat_add.to_comp.comp hr hs
  | monomial k c =>
    have hpow : Computable (fun n : ℕ ↦ n ^ k) := by
      induction k with
      | zero => simpa using Computable.const 1
      | succ k ih =>
        have h : (fun n : ℕ ↦ n ^ (k + 1)) = fun n ↦ n ^ k * n := by
          funext n; rw [pow_succ]
        rw [h]
        exact Primrec.nat_mul.to_comp.comp ih Computable.id
    have h : (fun n : ℕ ↦ (Polynomial.monomial k c).eval n) = fun n ↦ c * n ^ k := by
      funext n; simp
    rw [h]
    exact Primrec.nat_mul.to_comp.comp (Computable.const c) hpow

/-- Self-delimiting bit-string framing used for list encodings. -/
@[expose] def paramFrameBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: paramFrameBits bs

/-- Prefix-framed binary encoding of lists over an encoded element type `α`. -/
@[expose] def encodeFramedList {α : Type} (enc : α ↪ List Bool) (l : List α) : List Bool :=
  l.flatMap fun a ↦ paramFrameBits (enc a)

/-- Polynomial-time equivalence relation on encoded instances `α` (Bodlaender–Jansen–Kratsch):
an equivalence relation `r` decidable in polynomial time on pairs whose number of equivalence
classes on instances of length at most `n` is polynomially bounded. -/
structure IsPolyEquivRel {α : Type} (encA : α ↪ List Bool) (r : α → α → Prop) : Prop where
  /-- `r` is an equivalence relation on `α`. -/
  equiv : Equivalence r
  /-- Membership in `r` is decidable in polynomial time. -/
  decidable_polyTime :
    ∃ d : α × α → Bool,
      (∀ p, r p.1 p.2 ↔ d p = true) ∧
      ComputableInPolyTime (encodeProdList encA encA) encodeBool d
  /-- The number of equivalence classes among instances of length `≤ n` is polynomially bounded. -/
  poly_classes :
    ∃ p : Polynomial ℕ, ∀ n : ℕ, ∃ reps : Finset α,
      reps.card ≤ p.eval n ∧ ∀ a : α, (encA a).length ≤ n → ∃ b ∈ reps, r a b

/-- An **OR-cross-composition** from `A` into `(B, κB)` (Bodlaender–Jansen–Kratsch; Fomin et al.
2019, Definition 15.10). -/
structure IsORCrossComposition {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (κB : β → ℕ) (B : Set β) (r : α → α → Prop)
    (F : List α → β) (gF : ℕ → ℕ) : Prop where
  /-- `F` runs in polynomial time on framed input lists. -/
  polyTime : ComputableInPolyTime (encodeFramedList encA) encB F
  /-- On nonempty pairwise `r`-equivalent lists, `F l ∈ B` iff some element lies in `A`. -/
  mem_iff : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r a b) → (F l ∈ B ↔ ∃ a ∈ l, a ∈ A)
  /-- Parameter bound in terms of max input size and `log₂ |l|`. -/
  parameter_le : ∀ (n : ℕ) (l : List α), l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r a b) →
    (∀ a ∈ l, (encA a).length ≤ n) → κB (F l) ≤ gF (n + Nat.log 2 l.length)

/-- Existence of an OR-cross-composition from `A` into `(B, κB)`. -/
def ORCrossComposes {α β : Type} (encA : α ↪ List Bool) (A : Set α)
    (encB : β ↪ List Bool) (κB : β → ℕ) (B : Set β) : Prop :=
  ∃ (r : α → α → Prop) (F : List α → β) (gF : ℕ → ℕ),
    IsPolyEquivRel encA r ∧ PolynomiallyBounded gF ∧
      IsORCrossComposition encA encB A κB B r F gF

/-- A **polynomial compression** of `(A, κA)` into an unparameterized binary language `Z` with
size bound `h`. -/
structure IsPolyCompression {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α)
    (Z : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ) : Prop where
  /-- `K` runs in time polynomial in `|encA a| + κA a`. -/
  polyTime : ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
    Nonempty (TM2ComputableInParamTime encA (id : List Bool → List Bool)
      (fun a ↦ T ((encA a).length + κA a)) K)
  /-- `K` preserves and reflects membership. -/
  mem_iff : ∀ a, K a ∈ Z ↔ a ∈ A
  /-- Compressed output bit-length is bounded by `h (κA a)`. -/
  length_le : ∀ a, (K a).length ≤ h (κA a)

/-- `(A, κA)` admits a *polynomial compression*. -/
def HasPolyCompression {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) : Prop :=
  ∃ (Z : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ),
    PolynomiallyBounded h ∧ IsPolyCompression encA κA A Z K h

/-- `(A, κA)` admits a *polynomial kernel* (a polynomial compression into `(A, κA)` itself). -/
def HasPolyKernel {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) : Prop :=
  ∃ (K : α → α) (h : ℕ → ℕ), PolynomiallyBounded h ∧
    (∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      Nonempty (TM2ComputableInParamTime encA encA (fun a ↦ T ((encA a).length + κA a)) K)) ∧
    (∀ a, K a ∈ A ↔ a ∈ A) ∧
    (∀ a, (encA (K a)).length + κA (K a) ≤ h (κA a))

/-- Every polynomial kernel yields a polynomial compression. -/
theorem HasPolyKernel.hasPolyCompression {α : Type} {encA : α ↪ List Bool} {κA : α → ℕ}
    {A : Set α} (hK : HasPolyKernel encA κA A) : HasPolyCompression encA κA A := by
  obtain ⟨K, h, hh, ⟨T, hT, ⟨M⟩⟩, hmem, hlen⟩ := hK
  refine ⟨encA '' A, fun a ↦ encA (K a), h, hh, ⟨T, hT, ⟨?_⟩⟩, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact { toTM2ComputableAux := M.toTM2ComputableAux, outputsFun := M.outputsFun }
  · exact ⟨fun ⟨b, hb, hba⟩ ↦ (hmem a).mp (encA.injective hba ▸ hb),
      fun ha ↦ ⟨K a, (hmem a).mpr ha, rfl⟩⟩
  · exact (Nat.le_add_right _ _).trans (hlen a)

section Defs

variable {α β : Type}

/-- `f` is a *parameter transformation* from `(A, κA)` to `(B, κB)` with parameter bound `g`:
`f` is computable in polynomial time, preserves membership (`f a ∈ B ↔ a ∈ A`), and satisfies
`κB (f a) ≤ g (κA a)` for every instance `a`. -/
structure IsPolyParamTransform (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) (f : α → β) (g : ℕ → ℕ) : Prop where
  /-- The reduction runs in polynomial time in the input length. -/
  polyTime : ComputableInPolyTime encA encB f
  /-- The reduction preserves and reflects yes-instances. -/
  mem_iff : ∀ a, f a ∈ B ↔ a ∈ A
  /-- The output parameter is bounded by `g` of the input parameter. -/
  param_le : ∀ a, κB (f a) ≤ g (κA a)

/-- `(A, κA)` admits a *polynomial parameter transformation* (PPT) to `(B, κB)` if there exist `f`
and a polynomially bounded `g : ℕ → ℕ` forming an `IsPolyParamTransform`. -/
def PolyParamTransformable (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (f : α → β) (g : ℕ → ℕ), PolynomiallyBounded g ∧
    IsPolyParamTransform encA encB κA κB A B f g

/-- Logical characterization of `PolyParamTransformable`. -/
theorem polyParamTransformable_iff {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β} :
    PolyParamTransformable encA encB κA κB A B ↔
      ∃ (f : α → β) (g : ℕ → ℕ), PolynomiallyBounded g ∧
        IsPolyParamTransform encA encB κA κB A B f g :=
  Iff.rfl

end Defs

section Properties

variable {α β γ : Type}
  {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
  {A : Set α} {B : Set β} {C : Set γ}

/-- Every `IsPolyParamTransform` with polynomially bounded `g` witnesses
`PolyParamTransformable`. -/
theorem IsPolyParamTransform.polyParamTransformable {f : α → β} {g : ℕ → ℕ}
    (hf : IsPolyParamTransform encA encB κA κB A B f g) (hg : PolynomiallyBounded g) :
    PolyParamTransformable encA encB κA κB A B :=
  ⟨f, g, hg, hf⟩

/-- Every parameter transformation with a computable parameter bound is an FPT reduction. -/
theorem IsPolyParamTransform.fptReducible {f : α → β} {g : ℕ → ℕ}
    (hf : IsPolyParamTransform encA encB κA κB A B f g) (hg : Computable g) :
    FPTReducible encA encB κA κB A B :=
  FPTReducible.of_polyTime hf.polyTime hg hf.param_le fun a ↦ (hf.mem_iff a).symm

/-- Every polynomial parameter transformation is an FPT reduction. -/
theorem PolyParamTransformable.fptReducible
    (h : PolyParamTransformable encA encB κA κB A B) :
    FPTReducible encA encB κA κB A B := by
  obtain ⟨f, g, ⟨p, hp⟩, hf⟩ := h
  exact FPTReducible.of_polyTime hf.polyTime (computable_poly_eval p)
    (fun a ↦ (hf.param_le a).trans (hp (κA a))) (fun a ↦ (hf.mem_iff a).symm)

/-- Reflexivity of `PolyParamTransformable`. -/
theorem PolyParamTransformable.refl (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) :
    PolyParamTransformable encA encA κA κA A A :=
  ⟨id, id, polynomiallyBounded_id, computableInPolyTime_id encA, fun _ ↦ Iff.rfl, fun _ ↦ le_rfl⟩

/-- Changing to a polynomially dominated parameter on the same problem is a PPT. -/
theorem PolyParamTransformable.of_param_le {κ₁ κ₂ : α → ℕ} {g : ℕ → ℕ}
    (hg : PolynomiallyBounded g) (hle : ∀ a, κ₂ a ≤ g (κ₁ a)) :
    PolyParamTransformable encA encA κ₁ κ₂ A A :=
  ⟨id, g, hg, computableInPolyTime_id encA, fun _ ↦ Iff.rfl, hle⟩

/-- Transitivity of `PolyParamTransformable`. -/
theorem PolyParamTransformable.trans
    (hAB : PolyParamTransformable encA encB κA κB A B)
    (hBC : PolyParamTransformable encB encC κB κC B C) :
    PolyParamTransformable encA encC κA κC A C := by
  obtain ⟨f₁, g₁, hg₁, hf₁⟩ := hAB
  obtain ⟨f₂, g₂, hg₂, hf₂⟩ := hBC
  obtain ⟨c₂, d₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hg₂
  refine ⟨f₂ ∘ f₁, fun n ↦ c₂ * (g₁ n + 1) ^ d₂,
    polynomiallyBounded_mul (polynomiallyBounded_const c₂)
      (polynomiallyBounded_pow (polynomiallyBounded_add hg₁ (polynomiallyBounded_const 1)) d₂),
    hf₁.polyTime.comp hf₂.polyTime,
    fun a ↦ (hf₂.mem_iff (f₁ a)).trans (hf₁.mem_iff a),
    fun a ↦ (hf₂.param_le (f₁ a)).trans ((hc₂ _).trans ?_)⟩
  exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.succ_le_succ (hf₁.param_le a)) d₂)

/-- Composing an `ORCrossComposes` relation with a polynomial parameter transformation yields an
`ORCrossComposes` relation into the target problem. -/
theorem PolyParamTransformable.orCrossComposes
    (hcomp : ORCrossComposes encA A encB κB B)
    (hppt : PolyParamTransformable encB encC κB κC B C) :
    ORCrossComposes encA A encC κC C := by
  obtain ⟨r, F, gF, hr, hgF, hF⟩ := hcomp
  obtain ⟨f, gf, hgf, hf⟩ := hppt
  obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.mp hgf
  refine ⟨r, f ∘ F, fun n ↦ cf * (gF n + 1) ^ df, hr,
    polynomiallyBounded_mul (polynomiallyBounded_const cf)
      (polynomiallyBounded_pow (polynomiallyBounded_add hgF (polynomiallyBounded_const 1)) df),
    hF.polyTime.comp hf.polyTime,
    fun l hl hrel ↦ (hf.mem_iff (F l)).trans (hF.mem_iff l hl hrel),
    fun n l hl hrel hlen ↦ (hf.param_le (F l)).trans ((hcf _).trans ?_)⟩
  exact Nat.mul_le_mul_left cf
    (Nat.pow_le_pow_left (Nat.succ_le_succ (hF.parameter_le n l hl hrel hlen)) df)

/-- **Polynomial Parameter Transformation Theorem** (Bodlaender–Thomassé–Yeo 2011; Fomin et al.
2019, Theorem 15.15): if `(A, κA)` admits a polynomial parameter transformation to `(B, κB)` and
`(B, κB)` has a polynomial compression, then `(A, κA)` has a polynomial compression. -/
theorem PolyParamTransformable.hasPolyCompression
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hcomp : HasPolyCompression encB κB B) :
    HasPolyCompression encA κA A := by
  obtain ⟨f, g, hg, hf⟩ := hppt
  obtain ⟨Z, K, h, hh, hK⟩ := hcomp
  obtain ⟨T, hT, ⟨MK⟩⟩ := hK.polyTime
  obtain ⟨Mf⟩ := computableInPolyTime_iff.mp hf.polyTime
  obtain ⟨pT, hpT⟩ := hT
  obtain ⟨pg, hpg⟩ := hg
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.mp hh
  let B : Polynomial ℕ := Mf.outputBoundPoly
  let P : Polynomial ℕ := B + pg
  let Q : Polynomial ℕ := Mf.time + Polynomial.C 2 * B + Polynomial.C 2 + pT.comp P
  refine ⟨Z, K ∘ f, fun k ↦ ch * (g k + 1) ^ dh,
    polynomiallyBounded_mul (polynomiallyBounded_const ch)
      (polynomiallyBounded_pow
        (polynomiallyBounded_add ⟨pg, hpg⟩ (polynomiallyBounded_const 1)) dh),
    ⟨fun m ↦ Q.eval m, ⟨Q, fun _ ↦ le_rfl⟩,
      ⟨((TM2ComputableInParamTime.of_polyTime Mf).comp MK).mono fun a ↦ ?_⟩⟩,
    fun a ↦ (hK.mem_iff (f a)).trans (hf.mem_iff a),
    fun a ↦ (hK.length_le (f a)).trans ((hch _).trans
      (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (Nat.succ_le_succ (hf.param_le a)) dh)))⟩
  set N := (encA a).length + κA a
  have h1 : Mf.time.eval (encA a).length ≤ Mf.time.eval N :=
    Mf.time.monotone_eval_nat (Nat.le_add_right _ _)
  have hlen : (encB (f a)).length ≤ B.eval N :=
    (Mf.length_output_le a).trans (B.monotone_eval_nat (Nat.le_add_right _ _))
  have hpar : κB (f a) ≤ pg.eval N :=
    (hf.param_le a).trans ((hpg (κA a)).trans (pg.monotone_eval_nat (Nat.le_add_left _ _)))
  have hsum : (encB (f a)).length + κB (f a) ≤ P.eval N := by
    simp only [P, Polynomial.eval_add]
    exact Nat.add_le_add hlen hpar
  have hTK : T ((encB (f a)).length + κB (f a)) ≤ (pT.comp P).eval N := by
    rw [Polynomial.eval_comp]
    exact (hpT _).trans (pT.monotone_eval_nat hsum)
  have h2 : 2 * (encB (f a)).length ≤ (Polynomial.C 2 * B).eval N := by
    simpa [Polynomial.eval_mul, Polynomial.eval_C] using Nat.mul_le_mul_left 2 hlen
  simp only [Q, Polynomial.eval_add, Polynomial.eval_C]
  omega

/-- Contrapositive compression lower bound along a polynomial parameter transformation. -/
theorem PolyParamTransformable.not_hasPolyCompression
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hno : ¬ HasPolyCompression encA κA A) :
    ¬ HasPolyCompression encB κB B :=
  fun hB ↦ hno (hppt.hasPolyCompression hB)

/-- Contrapositive polynomial-kernel lower bound along a polynomial parameter transformation. -/
theorem PolyParamTransformable.not_hasPolyKernel
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hno : ¬ HasPolyCompression encA κA A) :
    ¬ HasPolyKernel encB κB B :=
  fun hB ↦ hno (hppt.hasPolyCompression hB.hasPolyCompression)

end Properties

end PaperLib.Computability

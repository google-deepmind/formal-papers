module

public import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List

/-!
# Computable and Acceptable Numberings, $S^m_n$, and Kleene–Smullyan Recursion Theorems

This module formalizes the classical recursion-theoretic theory of computable and acceptable
numberings of $n$-ary partial computable functions $\mathcal{P}^{(n)}$ on $\mathbb{N}$, following
Odifreddi (1989), Kleene (1938), and Smullyan (1993):

1. **Computable and acceptable numberings**: `PaperLib.Computability.IsComputableNumbering n φ`
   requires each $\varphi_e : (\mathrm{Fin}\,n \to \mathbb{N}) \rightharpoonup \mathbb{N}$ to be
   partial computable, $\varphi$ to surject onto all partial computable $n$-ary functions, and the
   $(n+1)$-ary universal evaluation $(e, \vec{x}) \mapsto \varphi_e(\vec{x})$ to be partial
   computable (`Partrec₂ φ`). `PaperLib.Computability.IsAcceptableNumbering n φ` additionally
   requires every computable numbering $\psi$ of $\mathcal{P}^{(n)}$ to factor through $\varphi$
   via a total computable many-one reduction $r : \mathbb{N} \to \mathbb{N}$ (`Computable r` with
   $\psi = \varphi \circ r$).
2. **Canonical standard numbering**: `PaperLib.Computability.stdNumbering n` induces an explicit
   numbering from Mathlib's Gödel numbering `Nat.Partrec.Code` and is proved acceptable for every
   $n \in \mathbb{N}$ (`PaperLib.Computability.isAcceptableNumbering_stdNumbering`).
3. **Uniform $S^m_n$ parameter theorem**: `PaperLib.Computability.IsAcceptableNumbering.exists_smn`
   constructs for any acceptable numberings $\varphi^{(n)}$ of $\mathcal{P}^{(n)}$ and
   $\varphi^{(n+m)}$ of $\mathcal{P}^{(n+m)}$ a total computable function $S^m_n : \mathbb{N}
   \times \mathbb{N}^m \to \mathbb{N}$ specializing the trailing $m$ arguments.
4. **Kleene's second recursion theorem and Smullyan's simultaneous recursion theorem**:
   `PaperLib.Computability.IsAcceptableNumbering.kleene_second_recursion` constructs an effective
   total computable index transformer $e : \mathbb{N} \to \mathbb{N}$ satisfying
   $\varphi^{(n)}_{e(i)} = \varphi^{(n+1)}_i(e(i), -)$, yielding both single-program fixed points
   (`PaperLib.Computability.IsAcceptableNumbering.exists_fixed_point`) and Smullyan's effective
   simultaneous fixed-point theorem
   (`PaperLib.Computability.IsAcceptableNumbering.smullyan_simultaneous_recursion` and
   `PaperLib.Computability.IsAcceptableNumbering.exists_simultaneous_fixed_point`).

## Main declarations

- `PaperLib.Computability.IsComputableNumbering`,
  `PaperLib.Computability.isComputableNumbering_def`,
  `PaperLib.Computability.isComputableNumbering_iff`
- `PaperLib.Computability.IsAcceptableNumbering`,
  `PaperLib.Computability.isAcceptableNumbering_def`,
  `PaperLib.Computability.isAcceptableNumbering_iff`
- `PaperLib.Computability.stdNumbering`, `PaperLib.Computability.stdNumbering_apply`,
  `PaperLib.Computability.isComputableNumbering_stdNumbering`,
  `PaperLib.Computability.isAcceptableNumbering_stdNumbering`
- `PaperLib.Computability.IsAcceptableNumbering.exists_smn`
- `PaperLib.Computability.IsAcceptableNumbering.kleene_second_recursion`,
  `PaperLib.Computability.IsAcceptableNumbering.kleene_second_recursion_cons`,
  `PaperLib.Computability.IsAcceptableNumbering.exists_fixed_point`
- `PaperLib.Computability.IsAcceptableNumbering.smullyan_simultaneous_recursion`,
  `PaperLib.Computability.IsAcceptableNumbering.exists_simultaneous_fixed_point`
- `PaperLib.Computability.exists_isAcceptableNumbering`,
  `PaperLib.Computability.not_isComputableNumbering_const_zero`

## References

* Takuma Imamura, *Bootstrapping Mutual Attestation with Kleene's Second Recursion Theorem*,
  arXiv:2608.20671 (2026) (source licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable Nat.Partrec

namespace PaperLib.Computability

/-! ### Computable and Acceptable Numberings of $n$-ary Partial Computable Functions -/

/-- A family `φ : ℕ → (Fin n → ℕ) →. ℕ` is a *computable numbering* of the class
$\mathcal{P}^{(n)}$ of $n$-ary partial computable functions if every $\varphi_e$ is partial
computable, $\varphi$ surjects onto $\mathcal{P}^{(n)}$, and the $(n+1)$-ary universal evaluator
$(e, \vec{x}) \mapsto \varphi_e(\vec{x})$ is partial computable. -/
def IsComputableNumbering (n : ℕ) (φ : ℕ → (Fin n → ℕ) →. ℕ) : Prop :=
  (∀ e : ℕ, Partrec (φ e)) ∧
    (∀ f : (Fin n → ℕ) →. ℕ, Partrec f → ∃ e : ℕ, φ e = f) ∧
    Partrec₂ φ

/-- Definitional unfolding of `PaperLib.Computability.IsComputableNumbering`. -/
lemma isComputableNumbering_def (n : ℕ) (φ : ℕ → (Fin n → ℕ) →. ℕ) :
    IsComputableNumbering n φ =
      ((∀ e : ℕ, Partrec (φ e)) ∧
        (∀ f : (Fin n → ℕ) →. ℕ, Partrec f → ∃ e : ℕ, φ e = f) ∧
        Partrec₂ φ) := by
  rfl

/-- Logical equivalence characterization of `PaperLib.Computability.IsComputableNumbering`. -/
@[grind =]
theorem isComputableNumbering_iff {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ} :
    IsComputableNumbering n φ ↔
      (∀ e : ℕ, Partrec (φ e)) ∧
        (∀ f : (Fin n → ℕ) →. ℕ, Partrec f → ∃ e : ℕ, φ e = f) ∧
        Partrec₂ φ := by
  rfl

/-- Every index `e` in a computable numbering yields a partial computable function `φ e`. -/
theorem IsComputableNumbering.partrec {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : IsComputableNumbering n φ) (e : ℕ) : Partrec (φ e) := by
  exact hφ.1 e

/-- Every partial computable function `f : (Fin n → ℕ) →. ℕ` possesses at least one index `e` in
any computable numbering `φ`. -/
theorem IsComputableNumbering.exists_index {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : IsComputableNumbering n φ) {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) :
    ∃ e : ℕ, φ e = f := by
  exact hφ.2.1 f hf

/-- Universal evaluation `(e, x) ↦ φ e x` is partial computable for any computable numbering `φ`. -/
theorem IsComputableNumbering.partrec₂ {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : IsComputableNumbering n φ) : Partrec₂ φ := by
  exact hφ.2.2

/-- A computable numbering `φ` of $\mathcal{P}^{(n)}$ is *acceptable* if every computable numbering
`ψ` of $\mathcal{P}^{(n)}$ admits a total computable many-one reduction `r : ℕ → ℕ` such that
`ψ = φ ∘ r`. -/
def IsAcceptableNumbering (n : ℕ) (φ : ℕ → (Fin n → ℕ) →. ℕ) : Prop :=
  IsComputableNumbering n φ ∧
    ∀ ψ : ℕ → (Fin n → ℕ) →. ℕ, IsComputableNumbering n ψ →
      ∃ r : ℕ → ℕ, Computable r ∧ ∀ e : ℕ, ψ e = φ (r e)

/-- Definitional unfolding of `PaperLib.Computability.IsAcceptableNumbering`. -/
lemma isAcceptableNumbering_def (n : ℕ) (φ : ℕ → (Fin n → ℕ) →. ℕ) :
    IsAcceptableNumbering n φ =
      (IsComputableNumbering n φ ∧
        ∀ ψ : ℕ → (Fin n → ℕ) →. ℕ, IsComputableNumbering n ψ →
          ∃ r : ℕ → ℕ, Computable r ∧ ∀ e : ℕ, ψ e = φ (r e)) := by
  rfl

/-- Logical equivalence characterization of `PaperLib.Computability.IsAcceptableNumbering`. -/
@[grind =]
theorem isAcceptableNumbering_iff {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ} :
    IsAcceptableNumbering n φ ↔
      IsComputableNumbering n φ ∧
        ∀ ψ : ℕ → (Fin n → ℕ) →. ℕ, IsComputableNumbering n ψ →
          ∃ r : ℕ → ℕ, Computable r ∧ ∀ e : ℕ, ψ e = φ (r e) := by
  rfl

/-- Every acceptable numbering is a computable numbering. -/
theorem IsAcceptableNumbering.isComputableNumbering {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : IsAcceptableNumbering n φ) : IsComputableNumbering n φ := by
  exact hφ.1

/-! ### Standard Gödel Numbering Induced by `Nat.Partrec.Code` -/

private def encodeFin (n : ℕ) (x : Fin n → ℕ) : ℕ :=
  @encode (Fin n → ℕ) Primcodable.finArrow.toEncodable x

private def decodeFin (n : ℕ) (k : ℕ) : Option (Fin n → ℕ) :=
  @decode (Fin n → ℕ) Primcodable.finArrow.toEncodable k

private lemma decodeFin_encodeFin (n : ℕ) (x : Fin n → ℕ) :
    decodeFin n (encodeFin n x) = some x :=
  @encodek (Fin n → ℕ) Primcodable.finArrow.toEncodable x

private lemma computable_encodeFin (n : ℕ) : Computable (encodeFin n) :=
  @Computable.encode (Fin n → ℕ) Primcodable.finArrow

private lemma computable_decodeFin (n : ℕ) : Computable (decodeFin n) :=
  @Computable.decode (Fin n → ℕ) Primcodable.finArrow

/-- The standard numbering of $n$-ary partial computable functions induced by `Nat.Partrec.Code`
via `Denumerable.ofNat Nat.Partrec.Code` and the canonical `Primcodable (Fin n → ℕ)` encoding. -/
def stdNumbering (n : ℕ) (e : ℕ) (x : Fin n → ℕ) : Part ℕ :=
  (ofNat Code e).eval (@encode (Fin n → ℕ) Primcodable.finArrow.toEncodable x)

/-- Evaluation formula for `PaperLib.Computability.stdNumbering`. -/
@[simp, grind =]
theorem stdNumbering_apply (n e : ℕ) (x : Fin n → ℕ) :
    stdNumbering n e x =
      (ofNat Code e).eval (@encode (Fin n → ℕ) Primcodable.finArrow.toEncodable x) := by
  rfl

/-- For every `n : ℕ`, `PaperLib.Computability.stdNumbering n` is a computable numbering of
$\mathcal{P}^{(n)}$. -/
theorem isComputableNumbering_stdNumbering (n : ℕ) : IsComputableNumbering n (stdNumbering n) := by
  refine ⟨fun e ↦ ?_, fun f hf ↦ ?_, ?_⟩
  · have heval : Partrec (ofNat Code e).eval :=
      Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨ofNat Code e, rfl⟩)
    exact heval.comp (computable_encodeFin n)
  · have hdec : Partrec fun k : ℕ ↦ (decodeFin n k : Part (Fin n → ℕ)) :=
      Computable.ofOption (computable_decodeFin n)
    have hf_nat : Nat.Partrec fun k : ℕ ↦
        (decodeFin n k : Part (Fin n → ℕ)).bind f :=
      Partrec.nat_iff.mp (hdec.bind (hf.comp Computable.snd).to₂)
    obtain ⟨c, hc⟩ := Code.exists_code.mp hf_nat
    refine ⟨encode c, funext fun x ↦ ?_⟩
    have hx := congrFun hc (encodeFin n x)
    rw [stdNumbering_apply, ofNat_encode]
    change c.eval (encodeFin n x) = f x
    rw [hx, decodeFin_encodeFin]
    exact (Part.bind_eq_bind (Part.some x) f).trans (pure_bind x f)
  · exact Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst)
      ((computable_encodeFin n).comp Computable.snd)

/-- For every `n : ℕ`, `PaperLib.Computability.stdNumbering n` is an acceptable numbering of
$\mathcal{P}^{(n)}$. -/
theorem isAcceptableNumbering_stdNumbering (n : ℕ) : IsAcceptableNumbering n (stdNumbering n) := by
  refine ⟨isComputableNumbering_stdNumbering n, fun ψ hψ ↦ ?_⟩
  let g : ℕ →. ℕ := fun k ↦
    (decodeFin n k.unpair.2 : Part (Fin n → ℕ)).bind fun x ↦ ψ k.unpair.1 x
  have hg : Nat.Partrec g := by
    have hdec : Partrec fun k : ℕ ↦ (decodeFin n k.unpair.2 : Part (Fin n → ℕ)) :=
      Computable.ofOption ((computable_decodeFin n).comp (Computable.snd.comp Computable.unpair))
    have heval : Partrec₂ fun (k : ℕ) (x : Fin n → ℕ) ↦ ψ k.unpair.1 x :=
      hψ.partrec₂.comp ((Computable.fst.comp Computable.unpair).comp Computable.fst)
        Computable.snd
    exact Partrec.nat_iff.mp (hdec.bind heval)
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp hg
  refine ⟨fun e ↦ encode (cg.curry e), ?_, fun e ↦ funext fun x ↦ ?_⟩
  · exact Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const cg) Computable.id)
  · have hx := congrFun hcg (Nat.pair e (encodeFin n x))
    rw [stdNumbering_apply, ofNat_encode]
    change ψ e x = (cg.curry e).eval (encodeFin n x)
    rw [Code.eval_curry, hx]
    ext y; simp [g, Nat.unpair_pair, decodeFin_encodeFin]

/-! ### Uniform $S^m_n$, Kleene's Second Recursion, and Smullyan's Simultaneous Recursion -/

private lemma primrec_pi_fin {α : Type*} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (hf : ∀ i : Fin n, Primrec fun a ↦ f a i) : Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁.mpr hf).comp Primrec.snd Primrec.fst)

private lemma computable_pi_fin {α : Type*} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (hf : ∀ i : Fin n, Primrec fun a ↦ f a i) : Computable f :=
  (primrec_pi_fin hf).to_comp

private lemma computable_vector_ofFn {α : Type*} [Primcodable α] :
    ∀ {n : ℕ} {f : Fin n → α → ℕ}, (∀ i, Computable (f i)) →
      Computable fun a ↦ List.Vector.ofFn fun i ↦ f i a
  | 0, _, _ => Computable.const List.Vector.nil
  | _ + 1, _, hf =>
    (Computable.vector_cons.comp (hf 0)
      (computable_vector_ofFn fun i ↦ hf i.succ)).of_eq fun _ ↦ rfl

private lemma computable_pi_fin' {α : Type*} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (hf : ∀ i : Fin n, Computable fun a ↦ f a i) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (computable_vector_ofFn hf)).of_eq fun a ↦ by
    ext i; simp

private def decodeFinTuple (m k : ℕ) : Fin m → ℕ :=
  (decodeFin m k).getD 0

private lemma computable_decodeFinTuple (m : ℕ) : Computable (decodeFinTuple m) := by
  have hp : Primrec fun k : ℕ ↦
      Option.casesOn (motive := fun _ ↦ Fin m → ℕ) (decodeFin m k) (0 : Fin m → ℕ) (fun x ↦ x) :=
    Primrec.option_casesOn (@Primrec.decode (Fin m → ℕ) Primcodable.finArrow)
      (Primrec.const (0 : Fin m → ℕ)) Primrec.snd.to₂
  exact hp.to_comp.of_eq fun k ↦ by cases h : decodeFin m k <;> simp [decodeFinTuple, h]

private lemma computable_fin_append {n m : ℕ} :
    Computable₂ fun (x : Fin n → ℕ) (y : Fin m → ℕ) ↦ Fin.append x y := by
  refine computable_pi_fin fun i ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · exact (Primrec.fin_app.comp Primrec.fst (Primrec.const i₁)).of_eq fun p ↦ by
      simp [Fin.append_left]
  · exact (Primrec.fin_app.comp Primrec.snd (Primrec.const i₂)).of_eq fun p ↦ by
      simp [Fin.append_right]

private lemma computable_singleton_tuple :
    Computable fun a : ℕ ↦ (fun _ : Fin 1 ↦ a) :=
  computable_pi_fin fun _ ↦ Primrec.id

private lemma computable_fin_cast {a b : ℕ} (h : a = b) :
    Computable fun z : Fin a → ℕ ↦ z ∘ Fin.cast h.symm :=
  computable_pi_fin fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.cast h.symm i))

/-- **Uniform $S^m_n$ Parameter Theorem**: for any acceptable numberings `φn` of $\mathcal{P}^{(n)}$
and `φnm` of $\mathcal{P}^{(n+m)}$, there exists a total computable function
$S^m_n : \mathbb{N} \times \mathbb{N}^m \to \mathbb{N}$ specializing the trailing $m$ arguments. -/
theorem IsAcceptableNumbering.exists_smn {n m : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {φnm : ℕ → (Fin (n + m) → ℕ) →. ℕ} (hφnm : IsAcceptableNumbering (n + m) φnm) :
    ∃ s : ℕ → (Fin m → ℕ) → ℕ, Computable₂ s ∧
      ∀ (e : ℕ) (y : Fin m → ℕ) (x : Fin n → ℕ),
        φn (s e y) x = φnm e (Fin.append x y) := by
  obtain ⟨rToStd, hrToStd, hrToStd_eq⟩ :=
    (isAcceptableNumbering_stdNumbering (n + m)).2 φnm hφnm.isComputableNumbering
  let ψ : ℕ → (Fin n → ℕ) →. ℕ := fun p x ↦
    stdNumbering (n + m) (rToStd p.unpair.1)
      (Fin.append x (decodeFinTuple m p.unpair.2))
  have hψ : IsComputableNumbering n ψ := by
    refine ⟨fun p ↦ ?_, fun f hf ↦ ?_, ?_⟩
    · have h1 : Partrec₂ (stdNumbering (n + m)) :=
        (isComputableNumbering_stdNumbering (n + m)).2.2
      have harg : Computable fun x : Fin n → ℕ ↦
          Fin.append x (decodeFinTuple m p.unpair.2) :=
        computable_fin_append.comp Computable.id
          (Computable.const (decodeFinTuple m p.unpair.2))
      exact h1.comp (Computable.const (rToStd p.unpair.1)) harg
    · let f' : (Fin (n + m) → ℕ) →. ℕ := fun z ↦ f fun i ↦ z (Fin.castAdd m i)
      have hproj : Computable fun z : Fin (n + m) → ℕ ↦ fun i : Fin n ↦ z (Fin.castAdd m i) :=
        computable_pi_fin fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd m i))
      obtain ⟨e', he'⟩ := hφnm.isComputableNumbering.exists_index (hf.comp hproj)
      refine ⟨Nat.pair e' (encodeFin m (0 : Fin m → ℕ)), funext fun x ↦ ?_⟩
      have h1 := congrFun (hrToStd_eq e')
        (Fin.append x (decodeFinTuple m (Nat.pair e' (encodeFin m (0 : Fin m → ℕ))).unpair.2))
      have h2 := congrFun he'
        (Fin.append x (decodeFinTuple m (Nat.pair e' (encodeFin m (0 : Fin m → ℕ))).unpair.2))
      simpa [ψ, f', Fin.append_left] using h1.symm.trans h2
    · have h1 : Partrec₂ (stdNumbering (n + m)) :=
        (isComputableNumbering_stdNumbering (n + m)).2.2
      have hc1 : Computable fun p : ℕ ↦ rToStd p.unpair.1 :=
        hrToStd.comp (Computable.fst.comp Computable.unpair)
      have hc2 : Computable fun q : ℕ × (Fin n → ℕ) ↦
          Fin.append q.2 (decodeFinTuple m q.1.unpair.2) :=
        computable_fin_append.comp Computable.snd
          ((computable_decodeFinTuple m).comp
            (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
      exact h1.comp (hc1.comp Computable.fst) hc2
  obtain ⟨rFromStd, hrFromStd, hrFromStd_eq⟩ := hφn.2 ψ hψ
  refine ⟨fun e y ↦ rFromStd (Nat.pair e (encodeFin m y)), ?_, fun e y x ↦ ?_⟩
  · exact hrFromStd.comp
      (Primrec₂.natPair.to_comp.comp Computable.fst ((computable_encodeFin m).comp Computable.snd))
  · have h1 := congrFun (hrFromStd_eq (Nat.pair e (encodeFin m y))) x
    have h2 := congrFun (hrToStd_eq e) (Fin.append x y)
    have hdec : decodeFinTuple m (encodeFin m y) = y := by
      simp [decodeFinTuple, decodeFin_encodeFin]
    have hψ_eq : ψ (Nat.pair e (encodeFin m y)) x =
        stdNumbering (n + m) (rToStd e) (Fin.append x y) := by
      simp only [ψ, Nat.unpair_pair, hdec]
    rw [← h1, hψ_eq, ← h2]

private lemma isAcceptableNumbering_reindex {a b : ℕ} (hab : a = b)
    {φb : ℕ → (Fin b → ℕ) →. ℕ} (hφb : IsAcceptableNumbering b φb) :
    IsAcceptableNumbering a fun idx z ↦ φb idx (z ∘ Fin.cast hab.symm) := by
  have h1 := computable_fin_cast hab
  have h2 := computable_fin_cast hab.symm
  refine ⟨⟨fun idx ↦ (hφb.isComputableNumbering.partrec idx).comp h1, ?_,
    hφb.isComputableNumbering.partrec₂.comp Computable.fst (h1.comp Computable.snd)⟩,
    fun ψ hψ ↦ ?_⟩
  · intro f hf
    obtain ⟨idx, hidx⟩ := hφb.isComputableNumbering.exists_index (hf.comp h2)
    refine ⟨idx, funext fun z ↦ ?_⟩
    have hz := congrFun hidx (z ∘ Fin.cast hab.symm)
    have hcomp : (z ∘ Fin.cast hab.symm) ∘ Fin.cast hab = z := by ext i; simp
    simpa [hcomp] using hz
  · let ψ' : ℕ → (Fin b → ℕ) →. ℕ := fun idx z ↦ ψ idx (z ∘ Fin.cast hab)
    have hψ' : IsComputableNumbering b ψ' := by
      refine ⟨fun idx ↦ (hψ.partrec idx).comp h2, fun f hf ↦ ?_,
        hψ.partrec₂.comp Computable.fst (h2.comp Computable.snd)⟩
      obtain ⟨idx, hidx⟩ := hψ.exists_index (hf.comp h1)
      refine ⟨idx, funext fun z ↦ ?_⟩
      have hz := congrFun hidx (z ∘ Fin.cast hab)
      have hcomp : (z ∘ Fin.cast hab) ∘ Fin.cast hab.symm = z := by ext i; simp
      simpa [ψ', hcomp] using hz
    obtain ⟨r, hr, hr_eq⟩ := hφb.2 ψ' hψ'
    refine ⟨r, hr, fun idx ↦ funext fun z ↦ ?_⟩
    have hz := congrFun (hr_eq idx) (z ∘ Fin.cast hab.symm)
    have hcomp : (z ∘ Fin.cast hab.symm) ∘ Fin.cast hab = z := by ext i; simp
    simpa [ψ', hcomp] using hz

/-- **Kleene's Second Recursion Theorem (Effective Form)**: for any acceptable numberings
`φn` of $\mathcal{P}^{(n)}$ and `φ1n` of $\mathcal{P}^{(1 + n)}$, there exists a total computable
index map `e : ℕ → ℕ` such that
$\varphi^{(n)}_{e(i)}(\vec{x}) = \varphi^{(1+n)}_i(\mathrm{append}(e(i), \vec{x}))$
for all $i \in \mathbb{N}$ and $\vec{x} \in \mathbb{N}^n$. -/
theorem IsAcceptableNumbering.kleene_second_recursion {n : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {φ1n : ℕ → (Fin (1 + n) → ℕ) →. ℕ} (hφ1n : IsAcceptableNumbering (1 + n) φ1n) :
    ∃ e : ℕ → ℕ, Computable e ∧
      ∀ (i : ℕ) (x : Fin n → ℕ),
        φn (e i) x = φ1n i (Fin.append (fun _ : Fin 1 ↦ e i) x) := by
  have h1n_eq : n + 1 = 1 + n := Nat.add_comm n 1
  let φn1 : ℕ → (Fin (n + 1) → ℕ) →. ℕ := fun idx z ↦ φ1n idx (z ∘ Fin.cast h1n_eq.symm)
  have hφn1 : IsAcceptableNumbering (n + 1) φn1 := isAcceptableNumbering_reindex h1n_eq hφ1n
  have hφn2 : IsAcceptableNumbering ((n + 1) + 1) (stdNumbering ((n + 1) + 1)) :=
    isAcceptableNumbering_stdNumbering ((n + 1) + 1)
  obtain ⟨s1n, hs1n_comp, hs1n_eq⟩ := hφn.exists_smn hφn1
  obtain ⟨s1n1, hs1n1_comp, hs1n1_eq⟩ := hφn1.exists_smn hφn2
  let s1 (y z : ℕ) : ℕ := s1n y fun _ ↦ z
  have hs1 : Computable₂ s1 :=
    hs1n_comp.comp Computable.fst (computable_singleton_tuple.comp Computable.snd)
  let s2 (y z : ℕ) : ℕ := s1n1 y fun _ ↦ z
  have hs2 : Computable₂ s2 :=
    hs1n1_comp.comp Computable.fst (computable_singleton_tuple.comp Computable.snd)
  let yFn (w : Fin ((n + 1) + 1) → ℕ) : ℕ := w (Fin.castAdd 1 (Fin.last n))
  let zFn (w : Fin ((n + 1) + 1) → ℕ) : ℕ := w (Fin.last (n + 1))
  let xFn (w : Fin ((n + 1) + 1) → ℕ) (k : Fin n) : ℕ :=
    w (Fin.castAdd 1 (Fin.castAdd 1 k))
  let g : (Fin ((n + 1) + 1) → ℕ) →. ℕ := fun w ↦
    φ1n (zFn w) (Fin.append (fun _ : Fin 1 ↦ s1 (yFn w) (yFn w)) (xFn w))
  have hg : Partrec g := by
    have hx : Computable xFn :=
      computable_pi_fin fun k ↦
        Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd 1 (Fin.castAdd 1 k)))
    have hy : Computable yFn :=
      (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd 1 (Fin.last n)))).to_comp
    have hz : Computable zFn :=
      (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.last (n + 1)))).to_comp
    have hdiag : Computable fun w : Fin ((n + 1) + 1) → ℕ ↦
        (fun _ : Fin 1 ↦ s1 (yFn w) (yFn w)) :=
      computable_singleton_tuple.comp (hs1.comp hy hy)
    exact hφ1n.isComputableNumbering.partrec₂.comp hz (computable_fin_append.comp hdiag hx)
  obtain ⟨j, hj⟩ := hφn2.isComputableNumbering.exists_index hg
  let e : ℕ → ℕ := fun i ↦ s1 (s2 j i) (s2 j i)
  refine ⟨e, hs1.comp (hs2.comp (Computable.const j) Computable.id)
      (hs2.comp (Computable.const j) Computable.id), fun i x ↦ ?_⟩
  have hstep1 : φn (e i) x = φn1 (s2 j i) (Fin.append x fun _ ↦ s2 j i) :=
    hs1n_eq (s2 j i) (fun _ ↦ s2 j i) x
  have hstep2 : φn1 (s2 j i) (Fin.append x fun _ ↦ s2 j i) =
      stdNumbering ((n + 1) + 1) j (Fin.append (Fin.append x fun _ ↦ s2 j i) fun _ ↦ i) :=
    hs1n1_eq j (fun _ ↦ i) (Fin.append x fun _ ↦ s2 j i)
  have hstep3 := congrFun hj (Fin.append (Fin.append x fun _ ↦ s2 j i) fun _ ↦ i)
  have hx_eq : xFn (Fin.append (Fin.append x fun _ : Fin 1 ↦ s2 j i) fun _ : Fin 1 ↦ i) = x := by
    ext k
    simp [xFn, Fin.append_left]
  have hy_eq : yFn (Fin.append (Fin.append x fun _ : Fin 1 ↦ s2 j i) fun _ : Fin 1 ↦ i) =
      s2 j i := by
    have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
    dsimp only [yFn]
    rw [Fin.append_left, hlast, Fin.append_right]
  have hz_eq : zFn (Fin.append (Fin.append x fun _ : Fin 1 ↦ s2 j i) fun _ : Fin 1 ↦ i) = i := by
    have hlast : Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) := by ext; simp
    dsimp only [zFn]
    rw [hlast, Fin.append_right]
  rw [hstep1, hstep2, hstep3]
  dsimp only [g]
  rw [hx_eq, hy_eq, hz_eq]

/-- **Kleene's Second Recursion Theorem (`Fin (n + 1)` `Fin.cons` Form)**: for any acceptable
numberings `φn` of $\mathcal{P}^{(n)}$ and `φn1` of $\mathcal{P}^{(n + 1)}$, there exists a total
computable index map `e : ℕ → ℕ` such that
$\varphi^{(n)}_{e(i)}(\vec{x}) = \varphi^{(n+1)}_i(\mathrm{cons}(e(i), \vec{x}))$ for all
$i \in \mathbb{N}$ and $\vec{x} \in \mathbb{N}^n$. -/
theorem IsAcceptableNumbering.kleene_second_recursion_cons {n : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {φn1 : ℕ → (Fin (n + 1) → ℕ) →. ℕ} (hφn1 : IsAcceptableNumbering (n + 1) φn1) :
    ∃ e : ℕ → ℕ, Computable e ∧
      ∀ (i : ℕ) (x : Fin n → ℕ), φn (e i) x = φn1 i (Fin.cons (e i) x) := by
  let τ : Fin (n + 1) → Fin (1 + n) := Fin.cases 0 (Fin.natAdd 1)
  let σ : Fin (1 + n) → Fin (n + 1) := Fin.addCases (fun _ ↦ 0) Fin.succ
  have hστ : ∀ k : Fin (n + 1), σ (τ k) = k := fun k ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have h0 : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := by ext; simp
      dsimp only [τ, σ]; rw [Fin.cases_zero, h0, Fin.addCases_left]
    · dsimp only [τ, σ]; rw [Fin.cases_succ, Fin.addCases_right]
  have hτσ : ∀ k : Fin (1 + n), τ (σ k) = k := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      dsimp only [σ, τ]; rw [Fin.addCases_left, Fin.cases_zero]; ext; simp
    · dsimp only [σ, τ]; rw [Fin.addCases_right, Fin.cases_succ]
  have hcτ : Computable fun z : Fin (1 + n) → ℕ ↦ z ∘ τ :=
    computable_pi_fin fun k ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (τ k))
  have hcσ : Computable fun z : Fin (n + 1) → ℕ ↦ z ∘ σ :=
    computable_pi_fin fun k ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (σ k))
  let φ1n : ℕ → (Fin (1 + n) → ℕ) →. ℕ := fun idx z ↦ φn1 idx (z ∘ τ)
  have hφ1n : IsAcceptableNumbering (1 + n) φ1n := by
    refine ⟨⟨fun idx ↦ (hφn1.isComputableNumbering.partrec idx).comp hcτ, fun f hf ↦ ?_,
      hφn1.isComputableNumbering.partrec₂.comp Computable.fst (hcτ.comp Computable.snd)⟩,
      fun ψ hψ ↦ ?_⟩
    · obtain ⟨idx, hidx⟩ := hφn1.isComputableNumbering.exists_index (hf.comp hcσ)
      refine ⟨idx, funext fun z ↦ ?_⟩
      have hz := congrFun hidx (z ∘ τ)
      have hcomp : (z ∘ τ) ∘ σ = z := by ext k; simp [hτσ k]
      simpa [φ1n, hcomp] using hz
    · let ψ' : ℕ → (Fin (n + 1) → ℕ) →. ℕ := fun idx w ↦ ψ idx (w ∘ σ)
      have hψ' : IsComputableNumbering (n + 1) ψ' := by
        refine ⟨fun idx ↦ (hψ.partrec idx).comp hcσ, fun f hf ↦ ?_,
          hψ.partrec₂.comp Computable.fst (hcσ.comp Computable.snd)⟩
        obtain ⟨idx, hidx⟩ := hψ.exists_index (hf.comp hcτ)
        refine ⟨idx, funext fun w ↦ ?_⟩
        have hw := congrFun hidx (w ∘ σ)
        have hcomp : (w ∘ σ) ∘ τ = w := by ext k; simp [hστ k]
        simpa [ψ', hcomp] using hw
      obtain ⟨r, hr, hr_eq⟩ := hφn1.2 ψ' hψ'
      refine ⟨r, hr, fun idx ↦ funext fun z ↦ ?_⟩
      have hz := congrFun (hr_eq idx) (z ∘ τ)
      have hcomp : (z ∘ τ) ∘ σ = z := by ext k; simp [hτσ k]
      simpa [ψ', φ1n, hcomp] using hz
  obtain ⟨e, he_comp, he_eq⟩ := hφn.kleene_second_recursion hφ1n
  refine ⟨e, he_comp, fun i x ↦ ?_⟩
  rw [he_eq i x]
  dsimp only [φ1n]
  congr 1
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h0 : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := by ext; simp
    simp [τ, h0, Fin.append_left]
  · simp [τ, Fin.append_right]

/-- **Kleene's Second Recursion Theorem (Existence Form)**: for any acceptable numbering `φn` of
$\mathcal{P}^{(n)}$ and any partial computable function `f : ℕ → (Fin n → ℕ) →. ℕ`, there exists an
index `e : ℕ` such that $\varphi^{(n)}_e(\vec{x}) = f(e, \vec{x})$. -/
theorem IsAcceptableNumbering.exists_fixed_point {n : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {f : ℕ → (Fin n → ℕ) →. ℕ} (hf : Partrec₂ f) :
    ∃ e : ℕ, φn e = f e := by
  have h1n_eq : 1 + n = n + 1 := Nat.add_comm 1 n
  let φ1n : ℕ → (Fin (1 + n) → ℕ) →. ℕ := fun idx z ↦
    stdNumbering (n + 1) idx (z ∘ Fin.cast h1n_eq.symm)
  have hφ1n : IsAcceptableNumbering (1 + n) φ1n :=
    isAcceptableNumbering_reindex h1n_eq (isAcceptableNumbering_stdNumbering (n + 1))
  obtain ⟨e, -, he⟩ := hφn.kleene_second_recursion hφ1n
  have hhead : Computable fun z : Fin (1 + n) → ℕ ↦ z 0 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp
  have htail : Computable fun z : Fin (1 + n) → ℕ ↦ fun j : Fin n ↦ z (Fin.natAdd 1 j) :=
    computable_pi_fin fun j ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.natAdd 1 j))
  obtain ⟨idx, hidx⟩ := hφ1n.isComputableNumbering.exists_index (hf.comp hhead htail)
  refine ⟨e idx, funext fun x ↦ ?_⟩
  have h1 := he idx x
  have h2 := congrFun hidx (Fin.append (fun _ : Fin 1 ↦ e idx) x)
  have hz0 : (Fin.append (fun _ : Fin 1 ↦ e idx) x) 0 = e idx := by
    have h0 : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := by ext; simp
    rw [h0, Fin.append_left]
  have hztail : (fun j : Fin n ↦ (Fin.append (fun _ : Fin 1 ↦ e idx) x) (Fin.natAdd 1 j)) = x := by
    ext j; simp [Fin.append_right]
  rw [h1, h2]
  change f ((Fin.append (fun _ : Fin 1 ↦ e idx) x) 0)
    (fun j : Fin n ↦ (Fin.append (fun _ : Fin 1 ↦ e idx) x) (Fin.natAdd 1 j)) = f (e idx) x
  rw [hz0, hztail]

/-- **Smullyan's Simultaneous Recursion Theorem (Effective Form)**: for any acceptable numberings
`φn` of $\mathcal{P}^{(n)}$ and `φkn` of $\mathcal{P}^{(k + n)}$, there exists a total computable
tuple transformer `E : (Fin k → ℕ) → (Fin k → ℕ)` such that for every $k$-tuple of indices
$\vec{c} = (c_0, \dots, c_{k-1})$, writing $\vec{e} = E(\vec{c})$, we have
$\varphi^{(n)}_{e_i}(\vec{x}) = \varphi^{(k+n)}_{c_i}(\vec{e} \mathbin{++} \vec{x})$ for all
$i < k$. -/
theorem IsAcceptableNumbering.smullyan_simultaneous_recursion {n k : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {φkn : ℕ → (Fin (k + n) → ℕ) →. ℕ} (hφkn : IsAcceptableNumbering (k + n) φkn) :
    ∃ E : (Fin k → ℕ) → (Fin k → ℕ), Computable E ∧
      ∀ (c : Fin k → ℕ) (i : Fin k) (x : Fin n → ℕ),
        φn (E c i) x = φkn (c i) (Fin.append (E c) x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ ↦ Fin.elim0, Computable.const Fin.elim0, fun _ i _ ↦ Fin.elim0 i⟩
  · have h1n_eq : 1 + (n + 1) = (n + 1) + 1 := Nat.add_comm 1 (n + 1)
    have hstd := isAcceptableNumbering_stdNumbering ((n + 1) + 1)
    have hstd_next := isAcceptableNumbering_stdNumbering ((1 + (n + 1)) + 1)
    let φ1n1 : ℕ → (Fin (1 + (n + 1)) → ℕ) →. ℕ := fun idx z ↦
      stdNumbering ((n + 1) + 1) idx (z ∘ Fin.cast h1n_eq.symm)
    have hφ1n1 : IsAcceptableNumbering (1 + (n + 1)) φ1n1 :=
      isAcceptableNumbering_reindex h1n_eq hstd
    let φn1 : ℕ → (Fin (n + 1) → ℕ) →. ℕ := stdNumbering (n + 1)
    have hφn1 : IsAcceptableNumbering (n + 1) φn1 := isAcceptableNumbering_stdNumbering (n + 1)
    obtain ⟨s1n, hs1n_comp, hs1n_eq⟩ := hφn.exists_smn hφn1
    obtain ⟨s1_2, hs1_2_comp, hs1_2_eq⟩ := hφ1n1.exists_smn hstd_next
    obtain ⟨eRec, heRec_comp, heRec_eq⟩ := hφn1.kleene_second_recursion hφ1n1
    let s (y i : ℕ) : ℕ := s1n y fun _ ↦ i
    have hs : Computable₂ s :=
      hs1n_comp.comp Computable.fst (computable_singleton_tuple.comp Computable.snd)
    let yFn (w : Fin ((1 + (n + 1)) + 1) → ℕ) : ℕ := w (Fin.castAdd 1 0)
    let xFn (w : Fin ((1 + (n + 1)) + 1) → ℕ) (j : Fin n) : ℕ :=
      w (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd 1 j)))
    let idxFn (w : Fin ((1 + (n + 1)) + 1) → ℕ) : ℕ :=
      w (Fin.castAdd 1 (Fin.natAdd 1 (Fin.last n)))
    let cFn (w : Fin ((1 + (n + 1)) + 1) → ℕ) : Fin k → ℕ :=
      decodeFinTuple k (w (Fin.last (1 + (n + 1))))
    let finIdxFn (w : Fin ((1 + (n + 1)) + 1) → ℕ) : Fin k :=
      ⟨min (idxFn w) (k - 1), by omega⟩
    let F : (Fin ((1 + (n + 1)) + 1) → ℕ) →. ℕ := fun w ↦
      if idxFn w < k then
        φkn (cFn w (finIdxFn w)) (Fin.append (fun r : Fin k ↦ s (yFn w) r.val) (xFn w))
      else
        Part.none
    have hF : Partrec F := by
      have hy : Computable yFn :=
        (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd 1 0))).to_comp
      have hx : Computable xFn :=
        computable_pi_fin fun j ↦
          Primrec.fin_app.comp Primrec.id
            (Primrec.const (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd 1 j))))
      have hc : Computable cFn :=
        (computable_decodeFinTuple k).comp
          (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.last (1 + (n + 1))))).to_comp
      have hguardOpt : Computable fun w : Fin ((1 + (n + 1)) + 1) → ℕ ↦
          if idxFn w < k then some () else none := by
        have hrel : PrimrecRel
            (fun (w : Fin ((1 + (n + 1)) + 1) → ℕ) (m : ℕ) ↦ idxFn w < m) :=
          Primrec.nat_lt.comp
            (Primrec.fin_app.comp Primrec.fst
              (Primrec.const (Fin.castAdd 1 (Fin.natAdd 1 (Fin.last n)))))
            Primrec.snd
        exact (Primrec.ite (hrel.comp Primrec.id (Primrec.const k))
          (Primrec.const (some ())) (Primrec.const none)).to_comp
      have hfinIdx : Computable finIdxFn := by
        have hminPrim : Primrec fun w : Fin ((1 + (n + 1)) + 1) → ℕ ↦ min (idxFn w) (k - 1) :=
          Primrec.nat_min.comp
            (Primrec.fin_app.comp Primrec.id
              (Primrec.const (Fin.castAdd 1 (Fin.natAdd 1 (Fin.last n)))))
            (Primrec.const (k - 1))
        exact (Primrec.encode_iff.mpr (hminPrim.of_eq fun _ ↦ rfl)).to_comp
      have hcode : Computable fun w : Fin ((1 + (n + 1)) + 1) → ℕ ↦ cFn w (finIdxFn w) :=
        Primrec.fin_app.to_comp.comp hc hfinIdx
      have htuple : Computable fun w : Fin ((1 + (n + 1)) + 1) → ℕ ↦
          fun r : Fin k ↦ s (yFn w) r.val :=
        computable_pi_fin' fun r ↦ hs.comp hy (Computable.const r.val)
      have hbranch : Partrec fun w : Fin ((1 + (n + 1)) + 1) → ℕ ↦
          φkn (cFn w (finIdxFn w)) (Fin.append (fun r : Fin k ↦ s (yFn w) r.val) (xFn w)) :=
        hφkn.isComputableNumbering.partrec₂.comp hcode (computable_fin_append.comp htuple hx)
      exact ((Computable.ofOption hguardOpt).bind (hbranch.comp Computable.fst).to₂).of_eq
        fun w ↦ by by_cases hlt : idxFn w < k <;> simp [F, hlt]
    obtain ⟨jF, hjF⟩ := hstd_next.isComputableNumbering.exists_index hF
    let idxC (c : Fin k → ℕ) : ℕ := s1_2 jF fun _ ↦ encodeFin k c
    have hidxC : Computable idxC :=
      hs1_2_comp.comp (Computable.const jF)
        (computable_singleton_tuple.comp (computable_encodeFin k))
    let E (c : Fin k → ℕ) (i : Fin k) : ℕ := s (eRec (idxC c)) i.val
    have hE : Computable E :=
      computable_pi_fin' fun i ↦ hs.comp (heRec_comp.comp hidxC) (Computable.const i.val)
    refine ⟨E, hE, fun c i x ↦ ?_⟩
    let tailArg : Fin (n + 1) → ℕ := Fin.append x fun _ : Fin 1 ↦ i.val
    let recArg : Fin (1 + (n + 1)) → ℕ := Fin.append (fun _ : Fin 1 ↦ eRec (idxC c)) tailArg
    have h1 : φn (E c i) x = φn1 (eRec (idxC c)) tailArg :=
      hs1n_eq (eRec (idxC c)) (fun _ ↦ i.val) x
    have h2 : φn1 (eRec (idxC c)) tailArg = φ1n1 (idxC c) recArg :=
      heRec_eq (idxC c) tailArg
    have h3 : φ1n1 (idxC c) recArg =
        stdNumbering ((1 + (n + 1)) + 1) jF
          (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c) :=
      hs1_2_eq jF (fun _ ↦ encodeFin k c) recArg
    have h4 := congrFun hjF (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c)
    rw [h1, h2, h3, h4]
    dsimp only [F]
    have hy_eq : yFn (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c) = eRec (idxC c) := by
      have h0 : (0 : Fin (1 + (n + 1))) = Fin.castAdd (n + 1) (0 : Fin 1) := by ext; simp
      dsimp only [yFn]
      rw [Fin.append_left, h0]
      exact Fin.append_left _ _ (0 : Fin 1)
    have hx_eq : xFn (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c) = x := by
      ext j
      dsimp only [xFn]
      rw [Fin.append_left]
      exact (Fin.append_right _ _ (Fin.castAdd 1 j)).trans (Fin.append_left _ _ j)
    have hidx_eq : idxFn (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c) = i.val := by
      have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
      dsimp only [idxFn]
      rw [Fin.append_left]
      exact (Fin.append_right _ _ (Fin.last n)).trans
        (by rw [hlast]; exact Fin.append_right _ _ (0 : Fin 1))
    have hc_eq : cFn (Fin.append recArg fun _ : Fin 1 ↦ encodeFin k c) = c := by
      have hlast : Fin.last (1 + (n + 1)) = Fin.natAdd (1 + (n + 1)) (0 : Fin 1) := by ext; simp
      dsimp only [cFn]
      rw [hlast, Fin.append_right]
      simp [decodeFinTuple, decodeFin_encodeFin]
    have hmin : (⟨min i.val (k - 1), by omega⟩ : Fin k) = i := by
      ext; exact Nat.min_eq_left (Nat.le_pred_of_lt i.isLt)
    simp only [hy_eq, hx_eq, hidx_eq, hc_eq, i.isLt, ↓reduceIte, finIdxFn, hmin]
    rfl

/-- **Smullyan's Simultaneous Recursion Theorem (Existence Form)**: for any acceptable numbering
`φn` of $\mathcal{P}^{(n)}$ and any $k$-tuple of partial computable functions
`f i : (Fin k → ℕ) → (Fin n → ℕ) →. ℕ`, there exists a $k$-tuple of indices `e : Fin k → ℕ`
such that $\varphi^{(n)}_{e_i}(\vec{x}) = f_i(\vec{e}, \vec{x})$ for all $i < k$. -/
theorem IsAcceptableNumbering.exists_simultaneous_fixed_point {n k : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {f : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ} (hf : ∀ i : Fin k, Partrec₂ (f i)) :
    ∃ e : Fin k → ℕ, ∀ i : Fin k, φn (e i) = f i e := by
  let φkn : ℕ → (Fin (k + n) → ℕ) →. ℕ := stdNumbering (k + n)
  have hφkn : IsAcceptableNumbering (k + n) φkn := isAcceptableNumbering_stdNumbering (k + n)
  obtain ⟨E, -, hE⟩ := hφn.smullyan_simultaneous_recursion hφkn
  have hidx : ∀ i : Fin k, ∃ ci : ℕ,
      φkn ci = fun z : Fin (k + n) → ℕ ↦
        f i (fun r : Fin k ↦ z (Fin.castAdd n r)) (fun j : Fin n ↦ z (Fin.natAdd k j)) := by
    intro i
    have hp1 : Computable fun z : Fin (k + n) → ℕ ↦ fun r : Fin k ↦ z (Fin.castAdd n r) :=
      computable_pi_fin fun r ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd n r))
    have hp2 : Computable fun z : Fin (k + n) → ℕ ↦ fun j : Fin n ↦ z (Fin.natAdd k j) :=
      computable_pi_fin fun j ↦ Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.natAdd k j))
    exact hφkn.isComputableNumbering.exists_index ((hf i).comp hp1 hp2)
  choose c hc using hidx
  refine ⟨E c, fun i ↦ funext fun x ↦ ?_⟩
  rw [hE c i x, hc i]
  have h1 : (fun r : Fin k ↦ (Fin.append (E c) x) (Fin.castAdd n r)) = E c := by
    ext r; simp [Fin.append_left]
  have h2 : (fun j : Fin n ↦ (Fin.append (E c) x) (Fin.natAdd k j)) = x := by
    ext j; simp [Fin.append_right]
  change f i (fun r : Fin k ↦ (Fin.append (E c) x) (Fin.castAdd n r))
    (fun j : Fin n ↦ (Fin.append (E c) x) (Fin.natAdd k j)) = f i (E c) x
  rw [h1, h2]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: for every `n : ℕ`, there exists an acceptable numbering of
$\mathcal{P}^{(n)}$. -/
theorem exists_isAcceptableNumbering (n : ℕ) :
    ∃ φ : ℕ → (Fin n → ℕ) →. ℕ, IsAcceptableNumbering n φ :=
  ⟨stdNumbering n, isAcceptableNumbering_stdNumbering n⟩

/-- Negative witness: the constant-zero numbering `fun _ _ ↦ Part.some 0` is not a computable
numbering of $\mathcal{P}^{(n)}$ because it fails to enumerate the constant-one function. -/
theorem not_isComputableNumbering_const_zero (n : ℕ) :
    ¬ IsComputableNumbering n (fun _ _ ↦ Part.some 0) := by
  intro h
  obtain ⟨_, he⟩ := h.exists_index (Computable.const (1 : ℕ)).partrec
  have h0 := congrFun he (fun _ ↦ 0)
  simp at h0

end PaperLib.Computability

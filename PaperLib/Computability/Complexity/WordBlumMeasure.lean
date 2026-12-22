module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RE
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Cofinite

import TauCeti.Computability.RE
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.Partrec.List

/-!
# Acceptable Word Numberings and Blum Complexity Measures

This module develops acceptable Gödel numberings of the partial computable word functions
`List α →. List α` over a `Primcodable` alphabet `α`, Blum complexity measures on such numberings,
and their associated cofinite function and language complexity classes, proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Computability.AcceptableNumbering`: Rogers-admissible Gödel numbering of
  `Partrec (List α →. List α)` equipped with universal partial recursiveness and computable index
  compilation from any uniformly partial recursive family.
- `PaperLib.Computability.stdWordNumbering`: canonical acceptable Gödel numbering of
  `List α →. List α` constructed from `Nat.Partrec.Code`.
- `PaperLib.Computability.WordBlumMeasure`: Blum complexity measure `Φ : ℕ → List α →. ℕ` over an
  acceptable word numbering `φ`, satisfying exact domain agreement with `φ` and total computability
  of the `{0, 1}`-valued graph indicator of `Φ(e, x) = m`.
- `PaperLib.Computability.stdWordFuelMeasure`: canonical Blum complexity measure on
  `stdWordNumbering α` given by the least `Nat.Partrec.Code.evaln` step budget producing a valid
  decoded word.
- `PaperLib.Computability.WordBlumMeasure.complexityClass`: Blum complexity class
  `C_Φ(t) = {φ_e ∣ Φ(e, x) ≤ t(|x|) for cofinite x}`.
- `PaperLib.Computability.wordCharFun`: two-symbol characteristic word map `χ_L : List α → List α`
  sending members of `L` to `[s₁]` and non-members to `[s₀]`.
- `PaperLib.Computability.WordBlumMeasure.langClass`: Blum language complexity class
  `L_Φ(t) = {L ⊆ List α ∣ χ_L ∈ C_Φ(t)}`.

## Main results

- `PaperLib.Computability.AcceptableNumbering.partrec_iff_exists_index`,
  `PaperLib.Computability.AcceptableNumbering.exists_smn`: enumeration completeness and parametric
  s-m-n compilation for acceptable word numberings.
- `PaperLib.Computability.WordBlumMeasure.computablePred_mem_cost`,
  `PaperLib.Computability.WordBlumMeasure.computablePred_cost_le`,
  `PaperLib.Computability.WordBlumMeasure.partrec_cost`: decidability of exact and bounded cost
  predicates and partial recursiveness of every Blum complexity measure.
- `PaperLib.Computability.WordBlumMeasure.complexityClass_mono`,
  `PaperLib.Computability.WordBlumMeasure.complexityClass_congr`,
  `PaperLib.Computability.WordBlumMeasure.langClass_mono`,
  `PaperLib.Computability.WordBlumMeasure.langClass_congr`: monotonicity and almost-everywhere
  invariance of Blum function and language complexity classes over finite alphabets.
- `PaperLib.Computability.WordBlumMeasure.computablePred_of_mem_langClass`,
  `PaperLib.Computability.WordBlumMeasure.exists_computable_mem_langClass`: languages in Blum
  classes are decidable, and every decidable language belongs to some computable-bound Blum class.

## References

- H. Rogers Jr., *Gödel numberings of partial recursive functions*, J. Symbolic Logic **23** (1958),
  no. 3, 331–341, `doi:10.2307/2964292`.
- M. Blum, *A machine-independent theory of the complexity of recursive functions*, J. ACM **14**
  (1967), no. 2, 322–336, `doi:10.1145/321386.321395`.
- A. Borodin, *Computational complexity and the existence of complexity gaps*, J. ACM **19** (1972),
  no. 1, 158–174, `doi:10.1145/321679.321691`.
- D. Kozen, *Theory of Computation*, Springer-Verlag, London, 2006, `ISBN 978-1-84628-297-3`.
-/

public section

namespace PaperLib.Computability

open Filter

/-! ### Finite-alphabet word-length cofinite principles -/

section FiniteAlphabet

variable {α : Type*}

/-- Over a finite alphabet `α`, the set of words of a fixed length `n` is finite. -/
theorem finite_setOf_length_eq [Finite α] (n : ℕ) : {x : List α | x.length = n}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset ?_
  intro x hx
  exact ⟨fun i ↦ x[i.val]'(hx ▸ i.isLt),
    List.ext_getElem ((List.length_ofFn).trans hx.symm) fun _ _ _ ↦ by simp⟩

/-- Over a finite alphabet `α`, the set of words of length strictly below `N` is finite. -/
theorem finite_setOf_length_lt [Finite α] (N : ℕ) : {x : List α | x.length < N}.Finite := by
  refine ((Finset.range N).finite_toSet.biUnion fun n _ ↦ finite_setOf_length_eq (α := α) n).subset
    ?_
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨x.length, Finset.mem_range.mpr hx, rfl⟩

/-- Over a finite alphabet `α`, any property holding eventually for `n : ℕ` holds for all but
finitely many words `x : List α` evaluated at `x.length`. -/
theorem eventually_cofinite_of_eventually_atTop_length [Finite α] {P : ℕ → Prop}
    (hP : ∀ᶠ n in atTop, P n) : ∀ᶠ x : List α in cofinite, P x.length := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  exact Filter.Eventually.mono (finite_setOf_length_lt (α := α) N).compl_mem_cofinite fun x hx ↦
    hN x.length (Nat.le_of_not_lt hx)

/-- Over a finite alphabet `α`, if `P x` fails on only finitely many words, then for all
sufficiently large lengths `n`, every word of length `n` satisfies `P`. -/
theorem eventually_atTop_forall_length_of_cofinite {P : List α → Prop}
    (hP : ∀ᶠ x : List α in cofinite, P x) :
    ∀ᶠ n in atTop, ∀ x : List α, x.length = n → P x := by
  classical
  have hfin : {x : List α | ¬ P x}.Finite := hP
  refine eventually_atTop.mpr ⟨hfin.toFinset.sup List.length + 1, fun n hn x hlen ↦ ?_⟩
  by_contra hnot
  have hle : x.length ≤ hfin.toFinset.sup List.length :=
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hnot)
  omega

/-- Over a finite alphabet `α`, a predicate `Q : ℕ → Prop` holds for infinitely many lengths
whenever `{x : List α | R x}` is infinite and `R x → Q x.length`. -/
theorem frequently_atTop_of_infinite_words [Finite α] {R : List α → Prop}
    (hinf : {x : List α | R x}.Infinite) :
    ∃ᶠ n in atTop, ∃ x : List α, x.length = n ∧ R x := by
  rw [frequently_atTop]
  intro N
  obtain ⟨x, hxR, hxlen⟩ := (hinf.sdiff (finite_setOf_length_lt (α := α) N)).nonempty
  exact ⟨x.length, Nat.le_of_not_lt hxlen, x, rfl, hxR⟩

end FiniteAlphabet

/-! ### Acceptable Gödel numberings of partial computable word functions -/

/-- An **acceptable Gödel numbering** of the partial computable functions `List α →. List α` over a
`Primcodable` alphabet `α`: a universally partial recursive enumeration `eval` into which every
uniformly partial recursive family compiles via a total computable index translation. -/
@[ext]
structure AcceptableNumbering (α : Type*) [Primcodable α] where
  /-- Universal indexed evaluation `φ_e(x)` of program `e : ℕ` on input word `x : List α`. -/
  eval : ℕ → List α →. List α
  /-- Universal partial recursiveness of `(e, x) ↦ eval e x`. -/
  partrec_eval : Partrec₂ eval
  /-- Rogers admissibility: every uniformly partial recursive family compiles into `eval` through a
  total computable index function. -/
  exists_comp_index ⦃ψ : ℕ → List α →. List α⦄ :
    Partrec₂ ψ → ∃ c : ℕ → ℕ, Computable c ∧ ∀ (i : ℕ) (x : List α), eval (c i) x = ψ i x

namespace AcceptableNumbering

variable {α : Type*} [Primcodable α] (φ : AcceptableNumbering α)

/-- Every indexed function `φ.eval e` of an acceptable numbering is partial recursive. -/
theorem partrec_apply (e : ℕ) : Partrec (φ.eval e) :=
  φ.partrec_eval.comp (Computable.const e) Computable.id

/-- Every partial recursive function `g : List α →. List α` receives at least one index in `φ`. -/
theorem exists_index {g : List α →. List α} (hg : Partrec g) : ∃ e : ℕ, φ.eval e = g := by
  obtain ⟨c, -, hc⟩ := φ.exists_comp_index (ψ := fun (_ : ℕ) x ↦ g x) (hg.comp Computable.snd)
  exact ⟨c 0, funext (hc 0)⟩

/-- A partial word function `g : List α →. List α` is partial recursive if and only if it appears
in the acceptable numbering `φ`. -/
theorem partrec_iff_exists_index {g : List α →. List α} :
    Partrec g ↔ ∃ e : ℕ, φ.eval e = g :=
  ⟨φ.exists_index, fun ⟨e, he⟩ ↦ he ▸ φ.partrec_apply e⟩

/-- Parametric s-m-n theorem for an acceptable word numbering `φ`: every uniformly partial
recursive family `ψ : β → List α →. List α` indexed by a `Primcodable` parameter type `β` is
realized by a total computable specialization map `s : β → ℕ`. -/
theorem exists_smn {β : Type*} [Primcodable β] {ψ : β → List α →. List α} (hψ : Partrec₂ ψ) :
    ∃ s : β → ℕ, Computable s ∧ ∀ (b : β) (x : List α), φ.eval (s b) x = ψ b x := by
  let ψ' : ℕ → List α →. List α := fun i x ↦
    (Part.ofOption (Encodable.decode (α := β) i)).bind fun b ↦ ψ b x
  have hdec : Partrec fun p : ℕ × List α ↦ Part.ofOption (Encodable.decode (α := β) p.1) :=
    Computable.ofOption (Primrec.decode.to_comp.comp Computable.fst)
  have hbody : Partrec₂ fun (p : ℕ × List α) (b : β) ↦ ψ b p.2 :=
    hψ.comp Computable.snd (Computable.snd.comp Computable.fst)
  obtain ⟨c, hc, hceval⟩ := φ.exists_comp_index (Partrec.bind hdec hbody).to₂
  refine ⟨fun b ↦ c (Encodable.encode b), hc.comp Primrec.encode.to_comp, fun b x ↦ ?_⟩
  rw [hceval]
  simp [Encodable.encodek]

end AcceptableNumbering

/-- Canonical acceptable Gödel numbering of `List α →. List α` derived from `Nat.Partrec.Code` via
the `Primcodable` encoding of `List α`. -/
def stdWordNumbering (α : Type*) [Primcodable α] : AcceptableNumbering α where
  eval e x :=
    ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode x)).bind fun y ↦
      Part.ofOption (Encodable.decode (α := List α) y)
  partrec_eval := by
    have hev : Partrec fun p : ℕ × List α ↦
        (Denumerable.ofNat Nat.Partrec.Code p.1).eval (Encodable.encode p.2) :=
      Nat.Partrec.Code.eval_part.comp
        ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.fst)
        (Primrec.encode.to_comp.comp Computable.snd)
    exact (Partrec.bind hev
      (Computable.ofOption (Primrec.decode.to_comp.comp Computable.snd)).to₂).to₂
  exists_comp_index := by
    intro ψ hψ
    let θ : ℕ →. ℕ := fun p ↦
      (Part.ofOption (Encodable.decode (α := List α) p.unpair.2)).bind fun x ↦
        (ψ p.unpair.1 x).map Encodable.encode
    have hdec : Partrec fun p : ℕ ↦ Part.ofOption (Encodable.decode (α := List α) p.unpair.2) :=
      Computable.ofOption (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)).to_comp
    have hbody : Partrec₂ fun (p : ℕ) (x : List α) ↦ (ψ p.unpair.1 x).map Encodable.encode :=
      Partrec.map
        (hψ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).to_comp Computable.snd)
        (Primrec.encode.comp Primrec.snd).to_comp.to₂
    obtain ⟨c₀, hc₀⟩ :=
      Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.bind hdec hbody))
    refine ⟨fun i ↦ Encodable.encode (c₀.curry i),
      (Primrec.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.id)).to_comp,
      fun i x ↦ ?_⟩
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hc₀]
    ext w
    simp [Nat.unpair_pair, Encodable.encodek]

instance instInhabitedAcceptableNumbering (α : Type*) [Primcodable α] :
    Inhabited (AcceptableNumbering α) :=
  ⟨stdWordNumbering α⟩

/-! ### Blum complexity measures on acceptable word numberings -/

/-- A **Blum complexity measure** over an acceptable word numbering `φ : AcceptableNumbering α`:
a partial cost map `cost : ℕ → List α →. ℕ` whose domain coincides pointwise with that of `φ.eval`
and whose graph indicator `(e, x, m) ↦ [m ∈ cost e x]` is total computable into `{0, 1}`. -/
@[ext]
structure WordBlumMeasure {α : Type*} [Primcodable α] (φ : AcceptableNumbering α) where
  /-- Partial cost `Φ(e, x)` of executing program `e` on input word `x : List α`. -/
  cost : ℕ → List α →. ℕ
  /-- Blum's first axiom: `Φ(e, x)` converges if and only if `φ_e(x)` converges. -/
  dom_cost_iff (e : ℕ) (x : List α) : (cost e x).Dom ↔ (φ.eval e x).Dom
  /-- Blum's second axiom: there exists a total computable `{0, 1}`-valued indicator function for
  the graph relation `m ∈ cost e x`. -/
  exists_computable_graph :
    ∃ f : ℕ → List α → ℕ → ℕ,
      Computable (fun p : ℕ × List α × ℕ ↦ f p.1 p.2.1 p.2.2) ∧
      ∀ (e : ℕ) (x : List α) (m : ℕ),
        (m ∈ cost e x → f e x m = 1) ∧ (m ∉ cost e x → f e x m = 0)

namespace WordBlumMeasure

variable {α : Type*} [Primcodable α] {φ : AcceptableNumbering α}

/-- Construct a `WordBlumMeasure` from domain agreement and a `ComputablePred` certificate for the
graph relation `m ∈ cost e x`. -/
def ofComputablePred (cost : ℕ → List α →. ℕ)
    (hdom : ∀ (e : ℕ) (x : List α), (cost e x).Dom ↔ (φ.eval e x).Dom)
    (hpred : ComputablePred fun p : ℕ × List α × ℕ ↦ p.2.2 ∈ cost p.1 p.2.1) :
    WordBlumMeasure φ where
  cost := cost
  dom_cost_iff := hdom
  exists_computable_graph := by
    obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hpred
    refine ⟨fun e x m ↦ cond (b (e, x, m)) 1 0,
      Computable.cond hb (Computable.const 1) (Computable.const 0), fun e x m ↦ ?_⟩
    have hm : (m ∈ cost e x) = (b (e, x, m) = true) := congrFun hbeq (e, x, m)
    constructor
    · intro h
      dsimp only
      rw [hm.mp h]
      rfl
    · intro h
      have hf : b (e, x, m) = false := Bool.eq_false_iff.mpr fun ht ↦ h (hm.mpr ht)
      dsimp only
      rw [hf]
      rfl

@[simp]
theorem cost_ofComputablePred (cost : ℕ → List α →. ℕ)
    (hdom : ∀ (e : ℕ) (x : List α), (cost e x).Dom ↔ (φ.eval e x).Dom)
    (hpred : ComputablePred fun p : ℕ × List α × ℕ ↦ p.2.2 ∈ cost p.1 p.2.1) :
    (ofComputablePred cost hdom hpred).cost = cost := by
  rfl

/-- The exact cost relation `m ∈ Φ.cost e x` is a computable predicate of `(e, x, m)`. -/
theorem computablePred_mem_cost (Φ : WordBlumMeasure φ) :
    ComputablePred fun p : ℕ × List α × ℕ ↦ p.2.2 ∈ Φ.cost p.1 p.2.1 := by
  obtain ⟨f, hf, hspec⟩ := Φ.exists_computable_graph
  refine ComputablePred.computable_iff.mpr
    ⟨fun p ↦ f p.1 p.2.1 p.2.2 == 1, Primrec.beq.to_comp.comp hf (Computable.const 1), ?_⟩
  funext ⟨e, x, m⟩
  refine propext ⟨fun hm ↦ by simp [(hspec e x m).1 hm], fun hb ↦ ?_⟩
  by_contra hnot
  have h0 := (hspec e x m).2 hnot
  simp [h0] at hb

private lemma computablePred_comp {β γ : Type*} [Primcodable β] [Primcodable γ]
    {p : γ → Prop} {f : β → γ} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun b ↦ p (f b) := by
  obtain ⟨d, hd⟩ := hp
  exact ⟨fun b ↦ d (f b), hd.comp hf⟩

/-- Composition form of Blum's second axiom for `WordBlumMeasure`. -/
theorem computablePred_mem_cost_comp (Φ : WordBlumMeasure φ) {β : Type*} [Primcodable β]
    {fe : β → ℕ} {fx : β → List α} {fm : β → ℕ}
    (hfe : Computable fe) (hfx : Computable fx) (hfm : Computable fm) :
    ComputablePred fun b ↦ fm b ∈ Φ.cost (fe b) (fx b) :=
  computablePred_comp Φ.computablePred_mem_cost
    (Computable.pair hfe (Computable.pair hfx hfm))

/-- The bounded cost predicate `∃ m ∈ Φ.cost e x, m ≤ B` is computable in `(e, x, B)`. -/
theorem computablePred_cost_le (Φ : WordBlumMeasure φ) :
    ComputablePred fun p : ℕ × List α × ℕ ↦ ∃ m ∈ Φ.cost p.1 p.2.1, m ≤ p.2.2 := by
  have hmem : ComputablePred fun q : (ℕ × List α × ℕ) × ℕ ↦
      q.2 ∈ Φ.cost q.1.1 q.1.2.1 :=
    Φ.computablePred_mem_cost_comp
      (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      Computable.snd
  refine (computablePred_comp (ComputablePred.exists_lt
    (p := fun (p : ℕ × List α × ℕ) (k : ℕ) ↦ k ∈ Φ.cost p.1 p.2.1) hmem)
    (Computable.pair Computable.id
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))).of_eq ?_
  intro ⟨e, x, B⟩
  simp only [Nat.lt_succ_iff, and_comm, id_eq]

variable (Φ : WordBlumMeasure φ)

/-- Every Blum complexity measure `Φ` is partial recursive (`Partrec₂ Φ.cost`). -/
theorem partrec_cost : Partrec₂ Φ.cost := by
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp Φ.computablePred_mem_cost
  have hp : Partrec₂ fun (p : ℕ × List α) (m : ℕ) ↦ Part.some (b (p.1, p.2, m)) :=
    Computable.partrec (hb.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))
  refine (Partrec.rfind hp).of_eq fun ⟨e, x⟩ ↦ Part.ext fun m ↦ Nat.mem_rfind.trans ?_
  have hbm (k : ℕ) : (b (e, x, k) = true) = (k ∈ Φ.cost e x) := (congrFun hbeq (e, x, k)).symm
  simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false), Bool.eq_false_iff,
    ne_eq, hbm]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hj hj' ↦ hj.ne (Part.mem_unique hj' h)⟩⟩

/-- If `φ.eval e` is total (`g x ∈ φ.eval e x` for all `x`), then `Φ.cost e x` converges on every
input word `x`. -/
theorem dom_cost_of_total {g : List α → List α} {e : ℕ}
    (he : ∀ x, g x ∈ φ.eval e x) (x : List α) : (Φ.cost e x).Dom :=
  (Φ.dom_cost_iff e x).mpr (Part.dom_iff_mem.mpr ⟨g x, he x⟩)

/-! ### Blum function and language complexity classes -/

/-- The **Blum complexity class** `C_Φ(t)` associated with `Φ` and bound `t : ℕ → ℕ`: the set of
partial computable word functions `φ_e` such that `Φ(e, x) ≤ t(|x|)` for all but finitely many
words `x : List α`. -/
def complexityClass (t : ℕ → ℕ) : Set (List α →. List α) :=
  {g | ∃ e : ℕ, φ.eval e = g ∧ ∀ᶠ x : List α in cofinite, ∃ m ∈ Φ.cost e x, m ≤ t x.length}

/-- Membership characterization for `WordBlumMeasure.complexityClass`. -/
theorem mem_complexityClass_iff {t : ℕ → ℕ} {g : List α →. List α} :
    g ∈ Φ.complexityClass t ↔
      ∃ e : ℕ, φ.eval e = g ∧ ∀ᶠ x : List α in cofinite, ∃ m ∈ Φ.cost e x, m ≤ t x.length :=
  Iff.rfl

/-- Pointwise monotonicity of `Φ.complexityClass` in the resource bound `t`. -/
theorem complexityClass_mono_of_le {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    Φ.complexityClass t₁ ⊆ Φ.complexityClass t₂ := by
  rintro g ⟨e, rfl, hev⟩
  exact ⟨e, rfl, hev.mono fun x ⟨m, hm, hle⟩ ↦ ⟨m, hm, hle.trans (h x.length)⟩⟩

/-- Almost-everywhere monotonicity of `Φ.complexityClass` over any finite alphabet `α`. -/
theorem complexityClass_mono [Finite α] {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    Φ.complexityClass t₁ ⊆ Φ.complexityClass t₂ := by
  rintro g ⟨e, rfl, hev⟩
  refine ⟨e, rfl, ?_⟩
  filter_upwards [hev, eventually_cofinite_of_eventually_atTop_length (α := α) h]
    with x ⟨m, hm, hle⟩ ht
  exact ⟨m, hm, hle.trans ht⟩

/-- Over a finite alphabet `α`, bounds agreeing almost everywhere define the exact same Blum
complexity class. -/
theorem complexityClass_congr [Finite α] {t₁ t₂ : ℕ → ℕ} (h : t₁ =ᶠ[atTop] t₂) :
    Φ.complexityClass t₁ = Φ.complexityClass t₂ :=
  Set.Subset.antisymm (Φ.complexityClass_mono h.le) (Φ.complexityClass_mono h.symm.le)

/-- Every function in `Φ.complexityClass t` is partial recursive. -/
theorem partrec_of_mem_complexityClass {t : ℕ → ℕ} {g : List α →. List α}
    (hg : g ∈ Φ.complexityClass t) : Partrec g := by
  obtain ⟨e, rfl, -⟩ := hg
  exact φ.partrec_apply e

/-- Over a finite alphabet `α`, every total computable function `g : List α → List α` lies in
`Φ.complexityClass t` for some total computable bound `t : ℕ → ℕ`. -/
theorem exists_computable_mem_complexityClass [Finite α] {g : List α → List α}
    (hg : Computable g) :
    ∃ t : ℕ → ℕ, Computable t ∧ (g : List α →. List α) ∈ Φ.complexityClass t := by
  cases nonempty_fintype α
  obtain ⟨e, he⟩ := φ.exists_index hg.partrec
  have hmem : ∀ x, g x ∈ φ.eval e x := fun x ↦ by rw [he]; exact Part.mem_some (g x)
  have hdom : ∀ x, (Φ.cost e x).Dom := Φ.dom_cost_of_total hmem
  let costAt : List α → ℕ := fun x ↦ (Φ.cost e x).get (hdom x)
  have hcost : Computable costAt :=
    (Φ.partrec_cost.comp (Computable.const e) Computable.id).of_eq_tot fun x ↦
      Part.get_mem (hdom x)
  let enumWords : ℕ → List (List α) :=
    Nat.rec [[]] fun _ ws ↦ (Finset.univ : Finset α).toList.flatMap fun a ↦ ws.map (a :: ·)
  have hmem_enum : ∀ (n : ℕ) (x : List α), x.length = n → x ∈ enumWords n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [List.length_eq_zero_iff.mp hx]
      exact List.mem_singleton_self []
    | succ n ih =>
      intro x hx
      rcases x with _ | ⟨a, xs⟩
      · cases hx
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
        exact List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a),
          List.mem_map.mpr ⟨xs, ih xs hx, rfl⟩⟩
  have henum_comp : Computable enumWords := by
    let step : List (List α) → List (List α) := fun ws ↦
      (Finset.univ : Finset α).toList.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) []
    have hmap : Primrec₂ fun (ws : List (List α)) (a : α) ↦ ws.map (a :: ·) :=
      Primrec.list_map Primrec.fst
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    have hstep : Primrec step :=
      Primrec.list_foldr (Primrec.const (Finset.univ : Finset α).toList) (Primrec.const [])
        (Primrec.list_append.comp
          (hmap.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
      (hstep.comp Primrec.snd).to₂).to_comp.of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [id_eq] at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      have hflat : ∀ (l : List α) (ws : List (List α)),
          l.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) [] = l.flatMap fun a ↦ ws.map (a :: ·) := by
        intro l ws
        induction l with
        | nil => rfl
        | cons a as iha => simp [List.flatMap_cons, iha]
      exact hflat (Finset.univ : Finset α).toList (enumWords n)
  let t : ℕ → ℕ := fun n ↦ ((enumWords n).map costAt).foldr max 0
  have hfold_prim : Primrec fun l : List ℕ ↦ l.foldr max 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have ht : Computable t :=
    hfold_prim.to_comp.comp (Computable.list_map henum_comp (hcost.comp Computable.snd).to₂)
  have hfold_le : ∀ {l : List ℕ} {k : ℕ}, k ∈ l → k ≤ l.foldr max 0 := by
    intro l k hk
    induction l with
    | nil => cases hk
    | cons a as ih =>
      rcases List.mem_cons.mp hk with rfl | hmem'
      · exact le_max_left k _
      · exact (ih hmem').trans (le_max_right a _)
  refine ⟨t, ht, e, he, Eventually.of_forall fun x ↦ ⟨costAt x, Part.get_mem (hdom x), ?_⟩⟩
  exact hfold_le (List.mem_map.mpr ⟨x, hmem_enum x.length x rfl, rfl⟩)

end WordBlumMeasure

/-- Two-symbol characteristic function `χ_L : List α → List α` of a language `L : Set (List α)`,
mapping words `x ∈ L` to `[s₁]` and words `x ∉ L` to `[s₀]`. -/
noncomputable def wordCharFun {α : Type*} (s₀ s₁ : α) (L : Set (List α)) (x : List α) : List α := by
  classical exact if x ∈ L then [s₁] else [s₀]

@[simp]
theorem wordCharFun_of_mem {α : Type*} (s₀ s₁ : α) {L : Set (List α)} {x : List α} (hx : x ∈ L) :
    wordCharFun s₀ s₁ L x = [s₁] := by
  simp [wordCharFun, hx]

@[simp]
theorem wordCharFun_of_notMem {α : Type*} (s₀ s₁ : α) {L : Set (List α)} {x : List α}
    (hx : x ∉ L) : wordCharFun s₀ s₁ L x = [s₀] := by
  simp [wordCharFun, hx]

/-- When `s₀ ≠ s₁`, `wordCharFun s₀ s₁ L x` equals `[s₁]` precisely when `x ∈ L`. -/
theorem wordCharFun_eq_true_iff {α : Type*} {s₀ s₁ : α} (hne : s₀ ≠ s₁)
    {L : Set (List α)} {x : List α} :
    wordCharFun s₀ s₁ L x = [s₁] ↔ x ∈ L := by
  by_cases hx : x ∈ L
  · simp [hx]
  · simp [hx, hne]

/-- When `s₀ ≠ s₁`, `wordCharFun s₀ s₁ L x` equals `[s₀]` precisely when `x ∉ L`. -/
theorem wordCharFun_eq_false_iff {α : Type*} {s₀ s₁ : α} (hne : s₀ ≠ s₁)
    {L : Set (List α)} {x : List α} :
    wordCharFun s₀ s₁ L x = [s₀] ↔ x ∉ L := by
  by_cases hx : x ∈ L
  · simp [hx, hne.symm]
  · simp [hx]

/-- Every output of `wordCharFun s₀ s₁ L` is either `[s₀]` or `[s₁]`. -/
theorem wordCharFun_eq_or {α : Type*} (s₀ s₁ : α) (L : Set (List α)) (x : List α) :
    wordCharFun s₀ s₁ L x = [s₀] ∨ wordCharFun s₀ s₁ L x = [s₁] := by
  by_cases hx : x ∈ L
  · exact Or.inr (wordCharFun_of_mem s₀ s₁ hx)
  · exact Or.inl (wordCharFun_of_notMem s₀ s₁ hx)

/-- Complementing a language swaps the roles of `s₀` and `s₁` in `wordCharFun`. -/
@[simp]
theorem wordCharFun_compl {α : Type*} (s₀ s₁ : α) (L : Set (List α)) (x : List α) :
    wordCharFun s₀ s₁ Lᶜ x = wordCharFun s₁ s₀ L x := by
  by_cases hx : x ∈ L <;> simp [hx]

/-- A language `L` has computable predicate membership if and only if its two-symbol characteristic
function `wordCharFun s₀ s₁ L` (for `s₀ ≠ s₁`) is total computable. -/
theorem computable_wordCharFun_iff {α : Type*} [Primcodable α] {s₀ s₁ : α} (hne : s₀ ≠ s₁)
    {L : Set (List α)} :
    Computable (wordCharFun s₀ s₁ L) ↔ ComputablePred (· ∈ L) := by
  constructor
  · intro hcomp
    refine ComputablePred.computable_iff.mpr
      ⟨fun x ↦ Encodable.encode (wordCharFun s₀ s₁ L x) == Encodable.encode [s₁],
        Primrec.beq.to_comp.comp (Primrec.encode.to_comp.comp hcomp)
          (Computable.const (Encodable.encode [s₁])), ?_⟩
    funext x
    exact propext ((wordCharFun_eq_true_iff hne).symm.trans
      (Encodable.encode_inj.symm.trans beq_iff_eq.symm))
  · intro hpred
    obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hpred
    refine (Computable.cond hb (Computable.const [s₁]) (Computable.const [s₀])).of_eq fun x ↦ ?_
    have hx : (x ∈ L) = (b x = true) := congrFun hbeq x
    by_cases hmem : x ∈ L
    · rw [hx.mp hmem, wordCharFun_of_mem s₀ s₁ hmem]
      rfl
    · have hf : b x = false := Bool.eq_false_iff.mpr fun ht ↦ hmem (hx.mpr ht)
      rw [hf, wordCharFun_of_notMem s₀ s₁ hmem]
      rfl

namespace WordBlumMeasure

variable {α : Type*} [Primcodable α] {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)

/-- The **Blum language complexity class** `L_Φ(t)` (with `0`-symbol `s₀` and `1`-symbol `s₁`): the
set of languages `L : Set (List α)` whose characteristic function `wordCharFun s₀ s₁ L` belongs to
`Φ.complexityClass t`. -/
def langClass (s₀ s₁ : α) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | (wordCharFun s₀ s₁ L : List α →. List α) ∈ Φ.complexityClass t}

/-- Membership characterization for `WordBlumMeasure.langClass`. -/
theorem mem_langClass_iff {s₀ s₁ : α} {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ Φ.langClass s₀ s₁ t ↔
      ∃ e : ℕ, (∀ x, wordCharFun s₀ s₁ L x ∈ φ.eval e x) ∧
        ∀ᶠ x : List α in cofinite, ∃ m ∈ Φ.cost e x, m ≤ t x.length := by
  refine ⟨fun ⟨e, he, hcost⟩ ↦ ⟨e, fun x ↦ by rw [he]; exact Part.mem_some _, hcost⟩,
    fun ⟨e, he, hcost⟩ ↦ ⟨e, funext fun x ↦ Part.eq_some_iff.mpr (he x), hcost⟩⟩

/-- Pointwise monotonicity of `Φ.langClass s₀ s₁` in the bound `t`. -/
theorem langClass_mono_of_le {s₀ s₁ : α} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    Φ.langClass s₀ s₁ t₁ ⊆ Φ.langClass s₀ s₁ t₂ :=
  fun _ hL ↦ Φ.complexityClass_mono_of_le h hL

/-- Almost-everywhere monotonicity of `Φ.langClass s₀ s₁` over any finite alphabet `α`. -/
theorem langClass_mono [Finite α] {s₀ s₁ : α} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    Φ.langClass s₀ s₁ t₁ ⊆ Φ.langClass s₀ s₁ t₂ :=
  fun _ hL ↦ Φ.complexityClass_mono h hL

/-- Over a finite alphabet `α`, bounds agreeing almost everywhere define the exact same Blum
language class. -/
theorem langClass_congr [Finite α] {s₀ s₁ : α} {t₁ t₂ : ℕ → ℕ} (h : t₁ =ᶠ[atTop] t₂) :
    Φ.langClass s₀ s₁ t₁ = Φ.langClass s₀ s₁ t₂ :=
  Set.ext fun L ↦ by simp only [langClass, Set.mem_ofPred_eq, Φ.complexityClass_congr h]

/-- Every language in `Φ.langClass s₀ s₁ t` (with `s₀ ≠ s₁`) is decidable (`ComputablePred`). -/
theorem computablePred_of_mem_langClass {s₀ s₁ : α} (hne : s₀ ≠ s₁) {t : ℕ → ℕ}
    {L : Set (List α)} (hL : L ∈ Φ.langClass s₀ s₁ t) : ComputablePred (· ∈ L) :=
  (computable_wordCharFun_iff hne).mp (Φ.partrec_of_mem_complexityClass hL)

/-- Over a finite alphabet `α`, every decidable language belongs to `Φ.langClass s₀ s₁ t` for some
total computable bound `t : ℕ → ℕ`. -/
theorem exists_computable_mem_langClass [Finite α] {s₀ s₁ : α} (hne : s₀ ≠ s₁)
    {L : Set (List α)} (hL : ComputablePred (· ∈ L)) :
    ∃ t : ℕ → ℕ, Computable t ∧ L ∈ Φ.langClass s₀ s₁ t :=
  Φ.exists_computable_mem_complexityClass ((computable_wordCharFun_iff hne).mpr hL)

/-- Union identity transferring `Φ.complexityClass t = ⋃ i, Φ.complexityClass (F i)` directly to
Blum language classes `Φ.langClass s₀ s₁`. -/
theorem langClass_eq_iUnion_of_complexityClass_eq {ι : Sort*} {s₀ s₁ : α} {t : ℕ → ℕ}
    {F : ι → ℕ → ℕ} (h : Φ.complexityClass t = ⋃ i, Φ.complexityClass (F i)) :
    Φ.langClass s₀ s₁ t = ⋃ i, Φ.langClass s₀ s₁ (F i) := by
  ext L
  change (wordCharFun s₀ s₁ L : List α →. List α) ∈ Φ.complexityClass t ↔ _
  rw [h, Set.mem_iUnion, Set.mem_iUnion]
  rfl

end WordBlumMeasure

/-! ### Canonical `evaln`-fuel Blum complexity measure on `stdWordNumbering` -/

section StdWordFuel

variable (α : Type*) [Primcodable α]

private def stdWordFuelCheck (k e : ℕ) (x : List α) : Bool :=
  ((Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code e) (Encodable.encode x)).bind
    (Encodable.decode (α := List α))).isSome

private lemma primrec_stdWordFuelCheck :
    Primrec fun p : ℕ × ℕ × List α ↦ stdWordFuelCheck α p.1 p.2.1 p.2.2 := by
  have hev : Primrec fun p : ℕ × ℕ × List α ↦
      Nat.Partrec.Code.evaln p.1
        (Denumerable.ofNat Nat.Partrec.Code p.2.1) (Encodable.encode p.2.2) :=
    Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
      (Primrec.pair Primrec.fst
        ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.option_isSome.comp (Primrec.option_bind hev (Primrec.decode.comp Primrec.snd).to₂)

/-- Canonical Blum complexity measure on `stdWordNumbering α`: `cost e x` is the least fuel budget
`k : ℕ` for which `Nat.Partrec.Code.evaln k` halts on `(ofNat Code e, encode x)` with a valid
`List α` code. -/
noncomputable def stdWordFuelMeasure : WordBlumMeasure (stdWordNumbering α) :=
  WordBlumMeasure.ofComputablePred
    (fun e x ↦ Nat.rfind fun k ↦ Part.some (stdWordFuelCheck α k e x))
    (fun e x ↦ by
      constructor
      · intro hdom
        obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
        have hok : stdWordFuelCheck α k e x = true := by
          simpa using (Nat.mem_rfind.mp hk).1
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hok
        obtain ⟨y, hy, hdec⟩ := Option.bind_eq_some_iff.mp hw
        exact Part.dom_iff_mem.mpr ⟨w, Part.mem_bind_iff.mpr
          ⟨y, Nat.Partrec.Code.evaln_sound hy, by simpa using hdec⟩⟩
      · intro hdom
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨y, hy, hdec⟩ := Part.mem_bind_iff.mp hw
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
        have hdec' : Encodable.decode (α := List α) y = some w := Part.mem_ofOption.mp hdec
        have hex : ∃ j : ℕ, stdWordFuelCheck α j e x = true :=
          ⟨k, by simp [stdWordFuelCheck, Option.mem_def.mp hk, hdec']⟩
        classical
        exact Part.dom_iff_mem.mpr ⟨Nat.find hex, Nat.mem_rfind.mpr
          ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
            fun {_} hj ↦ Part.mem_some_iff.mpr
              (Bool.eq_false_iff.mpr (Nat.find_min hex hj)).symm⟩⟩)
    (by
      have hcur : ComputablePred fun p : ℕ × List α × ℕ ↦
          stdWordFuelCheck α p.2.2 p.1 p.2.1 = true :=
        ((primrec_stdWordFuelCheck α).comp (Primrec.pair
          (Primrec.snd.comp Primrec.snd)
          (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))).to_comp.computablePred
      have hprev : ComputablePred fun p : ℕ × List α × ℕ ↦
          ∀ j < p.2.2, stdWordFuelCheck α j p.1 p.2.1 = false := by
        have hsub : ComputablePred fun q : (ℕ × List α × ℕ) × ℕ ↦
            stdWordFuelCheck α q.2 q.1.1 q.1.2.1 = true :=
          ((primrec_stdWordFuelCheck α).comp (Primrec.pair
            Primrec.snd
            (Primrec.pair (Primrec.fst.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))).to_comp.computablePred
        refine (WordBlumMeasure.computablePred_comp (ComputablePred.exists_lt
          (p := fun (p : ℕ × List α × ℕ) (j : ℕ) ↦
            stdWordFuelCheck α j p.1 p.2.1 = true) hsub)
          (Computable.pair Computable.id
            (Computable.snd.comp Computable.snd))).not.of_eq fun p ↦ ?_
        simp only [not_exists, not_and, Bool.not_eq_true, id_eq]
      refine (hcur.and hprev).of_eq fun ⟨e, x, m⟩ ↦ ?_
      refine Iff.symm (Nat.mem_rfind.trans ?_)
      simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false)])

noncomputable instance instInhabitedWordBlumMeasure :
    Inhabited (WordBlumMeasure (stdWordNumbering α)) :=
  ⟨stdWordFuelMeasure α⟩

end StdWordFuel

section StdWordFuelLemmas

variable {α : Type*} [Primcodable α]

/-- Every convergent evaluation of `stdWordFuelMeasure α` uses strictly positive fuel (and strictly
exceeds the `Encodable` index of the input word). -/
theorem encode_lt_of_mem_stdWordFuelMeasure {e m : ℕ} {x : List α}
    (hm : m ∈ (stdWordFuelMeasure α).cost e x) : Encodable.encode x < m := by
  have hok : stdWordFuelCheck α m e x = true := by
    simpa using (Nat.mem_rfind.mp hm).1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.mp hw
  exact Nat.Partrec.Code.evaln_bound hy

/-- If `stdWordFuelMeasure α` converges on `(e, x)` with cost at most `B`, then running
`Nat.Partrec.Code.evaln B` on `(ofNat Code e, encode x)` and decoding produces the unique value
`w ∈ (stdWordNumbering α).eval e x`. -/
theorem exists_evaln_bind_of_cost_le_stdWordFuelMeasure {e B : ℕ}
    {x : List α} (hcost : ∃ m ∈ (stdWordFuelMeasure α).cost e x, m ≤ B) :
    ∃ w : List α,
      (Nat.Partrec.Code.evaln B (Denumerable.ofNat Nat.Partrec.Code e)
        (Encodable.encode x)).bind (Encodable.decode (α := List α)) = some w ∧
      w ∈ (stdWordNumbering α).eval e x := by
  obtain ⟨m, hm, hmB⟩ := hcost
  have hok : stdWordFuelCheck α m e x = true := by
    simpa using (Nat.mem_rfind.mp hm).1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨y, hy, hdec⟩ := Option.bind_eq_some_iff.mp hw
  have hyB : Nat.Partrec.Code.evaln B (Denumerable.ofNat Nat.Partrec.Code e)
      (Encodable.encode x) = some y :=
    Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hmB (Option.mem_def.mpr hy))
  refine ⟨w, by simp [hyB, hdec],
    Part.mem_bind_iff.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy, Part.mem_ofOption.mpr hdec⟩⟩

end StdWordFuelLemmas

end PaperLib.Computability

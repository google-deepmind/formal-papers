module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.RE

import Mathlib.Computability.Halting
import TauCeti.Computability.Hierarchy.One
import TauCeti.Data.PFun.Basic

/-!
# Program Padding, Halting Sets, and Strong Completeness

This module develops program padding and syntactic parameterized self-reference on
`Nat.Partrec.Code`, coded c.e. domain sets `Code.domSet` over arbitrary primitive-codable
types, closure and complementation laws for strong (`≤₀` and `≤₁`) reducibilities and
computably enumerable predicates, and universe-polymorphic many-one and one-one completeness
(`REPred.IsManyOneComplete`, `REPred.IsOneOneComplete`) across the canonical halting sets
and the empty Turing jump `(∅ : Set ℕ).jump`.

## Main declarations

- `Nat.Partrec.Code.pad`, `Nat.Partrec.Code.primrec₂_pad`, `Nat.Partrec.Code.computable₂_pad`,
  `Nat.Partrec.Code.pad_inj`, `Nat.Partrec.Code.pad_injective`, `Nat.Partrec.Code.eval_pad`,
  `Nat.Partrec.Code.encode_lt_encode_pad`, `Nat.Partrec.Code.infinite_eval_eq`,
  `Nat.Partrec.infinite_code_eval_eq`, `Nat.Partrec.infinite_nat_eval_eq`,
  `Nat.Partrec.Code.exists_primrec_injective_eval_eq`,
  `Nat.Partrec.Code.exists_injective_eval_eq`: primitive recursive syntactic padding of codes
  preserving unbounded evaluation, infinitude of code and numerical index sets for every partial
  recursive function, and upgrading any primitive recursive or computable code family on a
  primitive-codable carrier to an injective family with identical semantics.
- `Nat.Partrec.Code.curry_injective`, `Nat.Partrec.Code.fixedPointCode`,
  `Nat.Partrec.Code.primrec_fixedPointCode`, `Nat.Partrec.Code.eval_fixedPointCode`,
  `Nat.Partrec.Code.fixedPointParam`, `Nat.Partrec.Code.primrec₂_fixedPointParam`,
  `Nat.Partrec.Code.computable₂_fixedPointParam`, `Nat.Partrec.Code.fixedPointParam_inj`,
  `Nat.Partrec.Code.uncurry_fixedPointParam_injective`,
  `Nat.Partrec.Code.fixedPointParam_injective`, `Nat.Partrec.Code.eval_fixedPointParam`:
  primitive recursive self-reference and jointly injective parameterized self-reference compilers
  on `Nat.Partrec.Code`.
- `Nat.Partrec.Code.domSet`, `Nat.Partrec.Code.rePred_mem_domSet`,
  `Nat.Partrec.Code.rePred_iff_exists_domSet`: coded c.e. domains on any `[Primcodable α]`
  and their exact equivalence with `REPred`.
- `Nat.Partrec.Code.haltingSet`, `Nat.Partrec.diagonalHaltingSet`,
  `Nat.Partrec.Code.pairedHaltingSet`, `Nat.Partrec.Code.nonemptyDomSet`: canonical halting
  and nonempty-domain c.e. sets.
- `REPred.of_manyOneReducible`, `REPred.of_oneOneReducible`,
  `ManyOneEquiv.rePred_iff`, `OneOneEquiv.rePred_iff`, `ManyOneEquiv.computablePred_iff`,
  `OneOneEquiv.computablePred_iff`, `ManyOneReducible.compl`, `manyOneReducible_compl_iff`,
  `OneOneReducible.compl`, `oneOneReducible_compl_iff`, `ManyOneEquiv.compl`,
  `manyOneEquiv_compl_iff`, `OneOneEquiv.compl`, `oneOneEquiv_compl_iff`: pullback and
  complementation properties of many-one and one-one reducibility and equivalence (with
  `REPred.and` and `REPred.or` re-exported from `TauCeti.Computability.RE`).
- `REPred.IsManyOneComplete`, `REPred.IsOneOneComplete`,
  `REPred.IsManyOneComplete.manyOneReducible`, `REPred.IsOneOneComplete.oneOneReducible`,
  `REPred.IsOneOneComplete.isManyOneComplete`, `REPred.IsManyOneComplete.not_computablePred`,
  `REPred.IsManyOneComplete.not_rePred_not`, `REPred.IsManyOneComplete.manyOneEquiv`,
  `REPred.IsOneOneComplete.oneOneEquiv`, `ManyOneEquiv.isManyOneComplete_iff`,
  `OneOneEquiv.isOneOneComplete_iff`: universe-polymorphic strong completeness and its
  undecidability and uniqueness up to equivalence.
- `Nat.Partrec.Code.isOneOneComplete_haltingSet`,
  `Nat.Partrec.isOneOneComplete_diagonalHaltingSet`,
  `Nat.Partrec.Code.isOneOneComplete_pairedHaltingSet`,
  `Nat.Partrec.Code.isOneOneComplete_nonemptyDomSet`,
  `Set.isOneOneComplete_jump_empty`: one-one completeness of all five canonical halting sets,
  together with pairwise `OneOneEquiv` equivalences and non-vacuity witnesses.

## References

* Arthur Azevedo de Amorim, Cheng Zhang, Marco Gaboardi, *Kleene algebra with commutativity
  conditions is undecidable*, arXiv:2411.15979 (2024) (source licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable

namespace Nat.Partrec.Code

private theorem pfun_bind_eq (p : Part ℕ) (f : ℕ →. ℕ) :
    p >>= f = p.bind fun y ↦ f y :=
  rfl

/-! ### Program padding -/

/-- Pad a partial recursive code `c` with a numerical tag `n` by pairing the output of `c`
with the constant `n` and projecting back to the first coordinate. -/
def pad (c : Code) (n : ℕ) : Code :=
  comp left (pair c (Code.const n))

/-- Definitional unfolding of `Nat.Partrec.Code.pad`. -/
theorem pad_def (c : Code) (n : ℕ) :
    pad c n = comp left (pair c (Code.const n)) :=
  (rfl)

/-- Program padding is primitive recursive in both the code and the numerical tag. -/
theorem primrec₂_pad : Primrec₂ pad :=
  primrec₂_comp.comp (_root_.Primrec.const left) <|
    primrec₂_pair.comp _root_.Primrec.fst (primrec_const.comp _root_.Primrec.snd)

/-- Program padding is computable in both the code and the numerical tag. -/
theorem computable₂_pad : Computable₂ pad :=
  primrec₂_pad.to_comp

/-- Program padding retains both the source code and the numerical tag in its syntax. -/
@[simp, grind =]
theorem pad_inj {c d : Code} {m n : ℕ} : pad c m = pad d n ↔ c = d ∧ m = n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [pad, Code.comp.injEq, Code.pair.injEq, true_and] at h
    exact ⟨h.1, const_inj h.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Uncurried program padding `Code × ℕ → Code` is injective. -/
theorem pad_injective : Function.Injective (Function.uncurry pad) := by
  rintro ⟨c, m⟩ ⟨d, n⟩ h
  exact Prod.ext (pad_inj.1 h).1 (pad_inj.1 h).2

/-- Padding a program with any tag leaves its evaluation at every input unchanged. -/
@[simp, grind =]
theorem eval_pad (c : Code) (n x : ℕ) : (pad c n).eval x = c.eval x := by
  refine Part.ext fun z ↦ ?_
  simp [pad, eval, Seq.seq, pfun_bind_eq]

/-- Padding a program with any tag preserves its evaluated partial function. -/
theorem eval_pad_eq (c : Code) (n : ℕ) : (pad c n).eval = c.eval :=
  funext (eval_pad c n)

/-- Every padded code has Gödel number strictly exceeding that of the unpadded code. -/
theorem encode_lt_encode_pad (c : Code) (n : ℕ) : encode c < encode (pad c n) :=
  (encode_lt_pair c _).1.trans (encode_lt_comp left _).2

/-- Every partial recursive code admits infinitely many syntactically distinct codes computing
the same partial function. -/
theorem infinite_eval_eq (c : Code) : {d : Code | d.eval = c.eval}.Infinite :=
  Set.infinite_of_injective_forall_mem (fun _ _ h ↦ (pad_inj.1 h).2) (eval_pad_eq c)

/-- Any primitive recursive family of codes indexed by a primitive-codable type can be upgraded
to an injective primitive recursive family with identical pointwise semantics by padding with
the index encoding. -/
theorem exists_primrec_injective_eval_eq {α : Type*} [Primcodable α] {f : α → Code}
    (hf : _root_.Primrec f) :
    ∃ g : α → Code,
      _root_.Primrec g ∧ Function.Injective g ∧ ∀ a, (g a).eval = (f a).eval :=
  ⟨fun a ↦ pad (f a) (encode a), primrec₂_pad.comp hf _root_.Primrec.encode,
    fun _ _ h ↦ encode_injective (pad_inj.1 h).2, fun a ↦ eval_pad_eq (f a) (encode a)⟩

/-- Any computable family of codes indexed by a primitive-codable type can be upgraded to an
injective computable family with identical pointwise semantics by padding with the index
encoding. -/
theorem exists_injective_eval_eq {α : Type*} [Primcodable α] {f : α → Code}
    (hf : Computable f) :
    ∃ g : α → Code, Computable g ∧ Function.Injective g ∧ ∀ a, (g a).eval = (f a).eval :=
  ⟨fun a ↦ pad (f a) (encode a), computable₂_pad.comp hf Computable.encode,
    fun _ _ h ↦ encode_injective (pad_inj.1 h).2, fun a ↦ eval_pad_eq (f a) (encode a)⟩

/-! ### Curry injectivity and parameterized self-reference compiler -/

/-- Two curried codes are equal if and only if both their base codes and curried arguments agree. -/
@[simp, grind =]
theorem curry_inj_iff {c d : Code} {a b : ℕ} : curry c a = curry d b ↔ c = d ∧ a = b :=
  ⟨curry_inj, fun ⟨hc, ha⟩ ↦ hc ▸ ha ▸ rfl⟩

/-- Specializing a fixed code `c` via `Nat.Partrec.Code.curry` is injective in the parameter. -/
theorem curry_injective (c : Code) : Function.Injective (curry c) :=
  fun _ _ h ↦ (curry_inj h).2

/-- Gödel number of the diagonal specialization of the `n`-th program to parameter `n`. -/
private def diagonal (n : ℕ) : ℕ :=
  encode (curry (ofNat Code n) n)

private theorem primrec_diagonal : _root_.Primrec diagonal :=
  _root_.Primrec.encode.comp (primrec₂_curry.comp (_root_.Primrec.ofNat Code) _root_.Primrec.id)

private noncomputable def diagonalCode : Code :=
  (exists_code.1 primrec_diagonal.to_comp.partrec).choose

private theorem eval_diagonalCode (n : ℕ) :
    diagonalCode.eval n = Part.some (diagonal n) := by
  have h := (exists_code.1 primrec_diagonal.to_comp.partrec).choose_spec
  simpa [diagonalCode] using congrFun h n

private noncomputable def recursionBody (c : Code) : Code :=
  comp c (pair (comp diagonalCode left) right)

private theorem primrec_recursionBody : _root_.Primrec recursionBody :=
  primrec₂_comp.comp _root_.Primrec.id (_root_.Primrec.const _)

private theorem eval_recursionBody (c : Code) (n x : ℕ) :
    (recursionBody c).eval (Nat.pair n x) = c.eval (Nat.pair (diagonal n) x) := by
  simp [recursionBody, eval, eval_diagonalCode, Seq.seq]

/-- Primitive recursive self-reference compiler on `Nat.Partrec.Code`: on input `x`, the compiled
code runs `c` on `Nat.pair (encode (fixedPointCode c)) x`. -/
noncomputable def fixedPointCode (c : Code) : Code :=
  curry (recursionBody c) (encode (recursionBody c))

/-- The self-reference compiler `fixedPointCode` is primitive recursive. -/
theorem primrec_fixedPointCode : _root_.Primrec fixedPointCode :=
  primrec₂_curry.comp primrec_recursionBody (_root_.Primrec.encode.comp primrec_recursionBody)

/-- Evaluating `fixedPointCode c` at `x` passes its own Gödel number paired with `x` to `c`. -/
@[simp, grind =]
theorem eval_fixedPointCode (c : Code) (x : ℕ) :
    (fixedPointCode c).eval x = c.eval (Nat.pair (encode (fixedPointCode c)) x) := by
  rw [fixedPointCode, eval_curry, eval_recursionBody]
  simp only [diagonal, ofNat_encode]

private def specialize (n : ℕ) : ℕ :=
  encode (curry (ofNat Code n.unpair.1) n.unpair.2)

private theorem primrec_specialize : _root_.Primrec specialize :=
  _root_.Primrec.encode.comp (primrec₂_curry.comp
    ((_root_.Primrec.ofNat Code).comp (_root_.Primrec.fst.comp _root_.Primrec.unpair))
    (_root_.Primrec.snd.comp _root_.Primrec.unpair))

private noncomputable def specializeCode : Code :=
  (exists_code.1 primrec_specialize.to_comp.partrec).choose

private theorem eval_specializeCode (n a : ℕ) :
    specializeCode.eval (Nat.pair n a) = Part.some (encode (curry (ofNat Code n) a)) := by
  have h := (exists_code.1 primrec_specialize.to_comp.partrec).choose_spec
  simpa [specializeCode, specialize] using congrFun h (Nat.pair n a)

private noncomputable def parameterBody (c : Code) : Code :=
  comp c (pair (comp left right)
    (pair (comp specializeCode (pair left (comp left right)))
      (comp right right)))

private theorem primrec_parameterBody : _root_.Primrec parameterBody :=
  primrec₂_comp.comp _root_.Primrec.id (_root_.Primrec.const _)

private theorem eval_parameterBody (c : Code) (n a x : ℕ) :
    (parameterBody c).eval (Nat.pair n (Nat.pair a x)) =
      c.eval (Nat.pair a (Nat.pair (encode (curry (ofNat Code n) a)) x)) := by
  simp [parameterBody, eval, eval_specializeCode, Seq.seq]

/-- Parameterized self-reference compiler on `Nat.Partrec.Code`: for each parameter `a`, the
compiled code is syntactically a `curry` specialization and evaluates `c` on
`Nat.pair a (Nat.pair (encode (fixedPointParam c a)) x)`. -/
noncomputable def fixedPointParam (c : Code) (a : ℕ) : Code :=
  curry (fixedPointCode (parameterBody c)) a

/-- The parameterized self-reference compiler `fixedPointParam` is primitive recursive in both
the template code `c` and the parameter `a`. -/
theorem primrec₂_fixedPointParam : Primrec₂ fixedPointParam :=
  primrec₂_curry.comp
    (primrec_fixedPointCode.comp (primrec_parameterBody.comp _root_.Primrec.fst))
    _root_.Primrec.snd

/-- The parameterized self-reference compiler `fixedPointParam` is computable in both the
template code `c` and the parameter `a`. -/
theorem computable₂_fixedPointParam : Computable₂ fixedPointParam :=
  primrec₂_fixedPointParam.to_comp

/-- Two parameterized self-referential codes agree if and only if both their template codes and
parameters agree. -/
@[simp, grind =]
theorem fixedPointParam_inj {c d : Code} {a b : ℕ} :
    fixedPointParam c a = fixedPointParam d b ↔ c = d ∧ a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hfp, rfl⟩ := curry_inj h
    obtain ⟨hrec, -⟩ := curry_inj hfp
    simp only [recursionBody, parameterBody, Code.comp.injEq, and_true] at hrec
    exact ⟨hrec, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Uncurried parameterized self-reference `Code × ℕ → Code` is jointly injective. -/
theorem uncurry_fixedPointParam_injective :
    Function.Injective (Function.uncurry fixedPointParam) := by
  rintro ⟨c, a⟩ ⟨d, b⟩ h
  exact Prod.ext (fixedPointParam_inj.1 h).1 (fixedPointParam_inj.1 h).2

/-- For any fixed template code `c`, `fixedPointParam c` is injective in the parameter `a`. -/
theorem fixedPointParam_injective (c : Code) : Function.Injective (fixedPointParam c) :=
  fun _ _ h ↦ (fixedPointParam_inj.1 h).2

/-- Evaluating `fixedPointParam c a` at `x` passes `a` together with its own parameter-specific
Gödel number and `x` to `c`. -/
@[simp, grind =]
theorem eval_fixedPointParam (c : Code) (a x : ℕ) :
    (fixedPointParam c a).eval x =
      c.eval (Nat.pair a (Nat.pair (encode (fixedPointParam c a)) x)) := by
  rw [fixedPointParam, eval_curry, eval_fixedPointCode, eval_parameterBody]
  simp only [ofNat_encode]

/-! ### Coded c.e. domains on arbitrary `Primcodable` types -/

/-- The c.e. domain `W_c` cut out on a primitive-codable type `α` by a code `c`: the set of
elements `a : α` whose encoding `encode a` belongs to the domain of `c.eval`. -/
def domSet {α : Type*} [Primcodable α] (c : Code) : Set α :=
  {a | (c.eval (encode a)).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.domSet`. -/
theorem domSet_def {α : Type*} [Primcodable α] (c : Code) :
    c.domSet (α := α) = {a | (c.eval (encode a)).Dom} :=
  (rfl)

/-- Membership in `c.domSet` holds if and only if `c` halts on `encode a`. -/
@[simp, grind =]
theorem mem_domSet {α : Type*} [Primcodable α] {c : Code} {a : α} :
    a ∈ c.domSet ↔ (c.eval (encode a)).Dom :=
  Iff.rfl

/-- On `ℕ`, `c.domSet` is directly `{x | (c.eval x).Dom}`. -/
@[simp]
theorem domSet_nat (c : Code) : c.domSet (α := ℕ) = {x | (c.eval x).Dom} :=
  (rfl)

/-- Program padding leaves `domSet` unchanged on every primitive-codable carrier. -/
@[simp]
theorem domSet_pad {α : Type*} [Primcodable α] (c : Code) (n : ℕ) :
    (pad c n).domSet (α := α) = c.domSet := by
  ext a
  simp

/-- For every code `c` and primitive-codable type `α`, membership in `c.domSet` is c.e. -/
theorem rePred_mem_domSet {α : Type*} [Primcodable α] (c : Code) :
    REPred (· ∈ c.domSet (α := α)) :=
  (eval_part.comp (Computable.const c) Computable.encode).dom_re

/-- A subset `W` of a primitive-codable type `α` has c.e. membership if and only if it is the
coded domain `c.domSet` of some code `c`. -/
theorem rePred_iff_exists_domSet {α : Type*} [Primcodable α] {W : Set α} :
    REPred (· ∈ W) ↔ ∃ c : Code, c.domSet = W := by
  refine ⟨fun hW ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ c.rePred_mem_domSet⟩
  obtain ⟨c, hc⟩ := exists_code.1 (hW.map (Computable.const (0 : ℕ)).to₂)
  refine ⟨c, Set.ext fun a ↦ ?_⟩
  have ha := congrArg Part.Dom (congrFun hc (encode a))
  simpa [mem_domSet, encodek, Part.assert] using ha

/-! ### Canonical halting sets on `Code` and `Code × ℕ` -/

/-- The self-halting set `{c : Code | (c.eval (encode c)).Dom}` of programs that halt when fed
their own Gödel number. -/
def haltingSet : Set Code :=
  {c | (c.eval (encode c)).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.haltingSet`. -/
theorem haltingSet_def : haltingSet = {c : Code | (c.eval (encode c)).Dom} :=
  (rfl)

/-- A code `c` belongs to `haltingSet` if and only if `c` halts on `encode c`. -/
@[simp, grind =]
theorem mem_haltingSet {c : Code} : c ∈ haltingSet ↔ (c.eval (encode c)).Dom :=
  Iff.rfl

/-- The paired halting set `{p : Code × ℕ | (p.1.eval p.2).Dom}` of code-input pairs on which
evaluation converges. -/
def pairedHaltingSet : Set (Code × ℕ) :=
  {p | (p.1.eval p.2).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.pairedHaltingSet`. -/
theorem pairedHaltingSet_def : pairedHaltingSet = {p : Code × ℕ | (p.1.eval p.2).Dom} :=
  (rfl)

/-- A pair `p` belongs to `pairedHaltingSet` if and only if `p.1` halts on `p.2`. -/
@[simp, grind =]
theorem mem_pairedHaltingSet {p : Code × ℕ} : p ∈ pairedHaltingSet ↔ (p.1.eval p.2).Dom :=
  Iff.rfl

/-- The nonempty-domain set `{c : Code | ∃ x, (c.eval x).Dom}` of codes that halt on at least
one natural-number input. -/
def nonemptyDomSet : Set Code :=
  {c | ∃ x, (c.eval x).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.nonemptyDomSet`. -/
theorem nonemptyDomSet_def : nonemptyDomSet = {c : Code | ∃ x, (c.eval x).Dom} :=
  (rfl)

/-- A code `c` belongs to `nonemptyDomSet` if and only if `c.eval x` halts for some `x : ℕ`. -/
@[simp, grind =]
theorem mem_nonemptyDomSet {c : Code} : c ∈ nonemptyDomSet ↔ ∃ x, (c.eval x).Dom :=
  Iff.rfl

end Nat.Partrec.Code

namespace Nat.Partrec

/-- Every partial recursive function `h : ℕ →. ℕ` admits infinitely many syntactically distinct
codes in `Nat.Partrec.Code` computing `h`. -/
theorem infinite_code_eval_eq {h : ℕ →. ℕ} (hh : Nat.Partrec h) :
    {c : Code | c.eval = h}.Infinite := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hh
  exact c.infinite_eval_eq

/-- Every partial recursive function `h : ℕ →. ℕ` admits infinitely many numerical Gödel indices
in `ℕ` computing `h`. -/
theorem infinite_nat_eval_eq {h : ℕ →. ℕ} (hh : Nat.Partrec h) :
    {e : ℕ | (ofNat Code e).eval = h}.Infinite := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hh
  exact Set.infinite_of_injective_forall_mem (f := fun n ↦ encode (c.pad n))
    (fun _ _ h ↦ (Code.pad_inj.1 (encode_injective h)).2)
    (fun n ↦ by rw [Set.mem_ofPred_eq, ofNat_encode, c.eval_pad_eq])

/-- The classical numerical diagonal halting set `K = {e : ℕ | ((ofNat Code e).eval e).Dom}`. -/
def diagonalHaltingSet : Set ℕ :=
  {e | ((ofNat Code e).eval e).Dom}

/-- Definitional unfolding of `Nat.Partrec.diagonalHaltingSet`. -/
theorem diagonalHaltingSet_def :
    diagonalHaltingSet = {e : ℕ | ((ofNat Code e).eval e).Dom} :=
  (rfl)

/-- An index `e` belongs to `diagonalHaltingSet` if and only if `ofNat Code e` halts on `e`. -/
@[simp, grind =]
theorem mem_diagonalHaltingSet {e : ℕ} :
    e ∈ diagonalHaltingSet ↔ ((ofNat Code e).eval e).Dom :=
  Iff.rfl

end Nat.Partrec

/-! ### Closure of `REPred` and strong-reduction / complementation APIs -/

namespace REPred

section Closure

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Many-one reducibility reflects computably enumerable predicates: if `p ≤₀ q` and `q` is c.e.,
then `p` is c.e. -/
theorem of_manyOneReducible {p : α → Prop} {q : β → Prop} (h₁ : p ≤₀ q) (h₂ : REPred q) :
    REPred p := by
  obtain ⟨f, hf, hiff⟩ := h₁
  exact REPred.of_eq (h₂.comp hf) fun a ↦ (hiff a).symm

/-- One-one reducibility reflects computably enumerable predicates: if `p ≤₁ q` and `q` is c.e.,
then `p` is c.e. -/
theorem of_oneOneReducible {p : α → Prop} {q : β → Prop} (h₁ : p ≤₁ q) (h₂ : REPred q) :
    REPred p :=
  of_manyOneReducible h₁.to_many_one h₂

end Closure

end REPred

section StrongReductionAPIs

variable {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}

/-- Many-one equivalent predicates are simultaneously c.e. or non-c.e. -/
theorem ManyOneEquiv.rePred_iff (h : ManyOneEquiv p q) : REPred p ↔ REPred q :=
  ⟨REPred.of_manyOneReducible h.2, REPred.of_manyOneReducible h.1⟩

/-- One-one equivalent predicates are simultaneously c.e. or non-c.e. -/
theorem OneOneEquiv.rePred_iff (h : OneOneEquiv p q) : REPred p ↔ REPred q :=
  OneOneEquiv.to_many_one h |>.rePred_iff

/-- Many-one equivalent predicates are simultaneously computable or non-computable. -/
theorem ManyOneEquiv.computablePred_iff (h : ManyOneEquiv p q) :
    ComputablePred p ↔ ComputablePred q :=
  ⟨ComputablePred.computable_of_manyOneReducible h.2,
    ComputablePred.computable_of_manyOneReducible h.1⟩

/-- One-one equivalent predicates are simultaneously computable or non-computable. -/
theorem OneOneEquiv.computablePred_iff (h : OneOneEquiv p q) :
    ComputablePred p ↔ ComputablePred q :=
  OneOneEquiv.to_many_one h |>.computablePred_iff

/-- A many-one reduction `p ≤₀ q` induces a many-one reduction between their complements
using the same computable map. -/
theorem ManyOneReducible.compl (h : p ≤₀ q) : (fun a ↦ ¬ p a) ≤₀ (fun b ↦ ¬ q b) := by
  obtain ⟨f, hf, hiff⟩ := h
  exact ⟨f, hf, fun a ↦ not_congr (hiff a)⟩

/-- Complementation preserves and reflects many-one reducibility. -/
@[simp]
theorem manyOneReducible_compl_iff :
    ((fun a ↦ ¬ p a) ≤₀ (fun b ↦ ¬ q b)) ↔ p ≤₀ q := by
  refine ⟨fun h ↦ ?_, ManyOneReducible.compl⟩
  obtain ⟨f, hf, hiff⟩ := h
  exact ⟨f, hf, fun a ↦ not_iff_not.1 (hiff a)⟩

/-- A one-one reduction `p ≤₁ q` induces a one-one reduction between their complements
using the same injective computable map. -/
theorem OneOneReducible.compl (h : p ≤₁ q) : (fun a ↦ ¬ p a) ≤₁ (fun b ↦ ¬ q b) := by
  obtain ⟨f, hf, hinj, hiff⟩ := h
  exact ⟨f, hf, hinj, fun a ↦ not_congr (hiff a)⟩

/-- Complementation preserves and reflects one-one reducibility. -/
@[simp]
theorem oneOneReducible_compl_iff :
    ((fun a ↦ ¬ p a) ≤₁ (fun b ↦ ¬ q b)) ↔ p ≤₁ q := by
  refine ⟨fun h ↦ ?_, OneOneReducible.compl⟩
  obtain ⟨f, hf, hinj, hiff⟩ := h
  exact ⟨f, hf, hinj, fun a ↦ not_iff_not.1 (hiff a)⟩

/-- Many-one equivalence is preserved under predicate complementation. -/
theorem ManyOneEquiv.compl (h : ManyOneEquiv p q) :
    ManyOneEquiv (fun a ↦ ¬ p a) (fun b ↦ ¬ q b) :=
  ⟨h.1.compl, h.2.compl⟩

/-- Complementation preserves and reflects many-one equivalence. -/
@[simp]
theorem manyOneEquiv_compl_iff :
    ManyOneEquiv (fun a ↦ ¬ p a) (fun b ↦ ¬ q b) ↔ ManyOneEquiv p q :=
  and_congr manyOneReducible_compl_iff manyOneReducible_compl_iff

/-- One-one equivalence is preserved under predicate complementation. -/
theorem OneOneEquiv.compl (h : OneOneEquiv p q) :
    OneOneEquiv (fun a ↦ ¬ p a) (fun b ↦ ¬ q b) :=
  ⟨h.1.compl, h.2.compl⟩

/-- Complementation preserves and reflects one-one equivalence. -/
@[simp]
theorem oneOneEquiv_compl_iff :
    OneOneEquiv (fun a ↦ ¬ p a) (fun b ↦ ¬ q b) ↔ OneOneEquiv p q :=
  and_congr oneOneReducible_compl_iff oneOneReducible_compl_iff

end StrongReductionAPIs

/-! ### Many-one and one-one completeness of c.e. predicates -/

namespace REPred

/-- A predicate `q` on a primitive-codable type `β` is **many-one complete** (or `m`-complete)
if `q` is c.e. and every c.e. predicate on `ℕ` is many-one reducible to `q`. -/
def IsManyOneComplete {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ q

/-- Definitional unfolding of `REPred.IsManyOneComplete`. -/
theorem isManyOneComplete_def {β : Type*} [Primcodable β] (q : β → Prop) :
    IsManyOneComplete q = (REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ q) :=
  (rfl)

/-- Characterization of `REPred.IsManyOneComplete`. -/
@[simp, grind =]
theorem isManyOneComplete_iff {β : Type*} [Primcodable β] {q : β → Prop} :
    IsManyOneComplete q ↔ REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ q :=
  Iff.rfl

/-- A predicate `q` on a primitive-codable type `β` is **one-one complete** (or `1`-complete)
if `q` is c.e. and every c.e. predicate on `ℕ` is one-one reducible to `q`. -/
def IsOneOneComplete {β : Type*} [Primcodable β] (q : β → Prop) : Prop :=
  REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₁ q

/-- Definitional unfolding of `REPred.IsOneOneComplete`. -/
theorem isOneOneComplete_def {β : Type*} [Primcodable β] (q : β → Prop) :
    IsOneOneComplete q = (REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₁ q) :=
  (rfl)

/-- Characterization of `REPred.IsOneOneComplete`. -/
@[simp, grind =]
theorem isOneOneComplete_iff {β : Type*} [Primcodable β] {q : β → Prop} :
    IsOneOneComplete q ↔ REPred q ∧ ∀ p : ℕ → Prop, REPred p → p ≤₁ q :=
  Iff.rfl

/-- Pushing a c.e. predicate `p : α → Prop` forward along `Encodable.decode` yields a c.e.
predicate on `ℕ` without requiring `α` to be inhabited. -/
private theorem rePred_decode_eq_some_and {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) :
    REPred fun n : ℕ ↦ ∃ a : α, decode (α := α) n = some a ∧ p a := by
  have hf : _root_.Partrec fun n : ℕ ↦
      (decode (α := α) n : Part α).bind fun a ↦ Part.assert (p a) fun _ ↦ Part.some () :=
    Computable.decode.ofOption.bind (hp.comp Computable.snd).to₂
  refine hf.dom_re.of_eq fun n ↦ ?_
  cases decode (α := α) n <;> simp [Part.assert]

section CompletenessProperties

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Every many-one complete predicate is c.e. -/
theorem IsManyOneComplete.rePred {q : β → Prop} (hq : IsManyOneComplete q) : REPred q :=
  hq.1

/-- Every one-one complete predicate is c.e. -/
theorem IsOneOneComplete.rePred {q : β → Prop} (hq : IsOneOneComplete q) : REPred q :=
  hq.1

/-- Every one-one complete predicate is many-one complete. -/
theorem IsOneOneComplete.isManyOneComplete {q : β → Prop} (hq : IsOneOneComplete q) :
    IsManyOneComplete q :=
  ⟨hq.1, fun p hp ↦ (hq.2 p hp).to_many_one⟩

/-- Universe-polymorphic lifting of many-one completeness: every c.e. predicate `p : α → Prop`
on any primitive-codable type `α` (possibly empty) reduces many-one to `q`. -/
theorem IsManyOneComplete.manyOneReducible {q : β → Prop} (hq : IsManyOneComplete q)
    {p : α → Prop} (hp : REPred p) : p ≤₀ q := by
  have hred : p ≤₁ fun n : ℕ ↦ ∃ a : α, decode (α := α) n = some a ∧ p a :=
    ⟨encode, Computable.encode, encode_injective, fun a ↦ by simp [encodek]⟩
  exact hred.to_many_one.trans (hq.2 _ (rePred_decode_eq_some_and hp))

/-- Universe-polymorphic lifting of one-one completeness: every c.e. predicate `p : α → Prop`
on any primitive-codable type `α` (possibly empty) reduces one-one to `q`. -/
theorem IsOneOneComplete.oneOneReducible {q : β → Prop} (hq : IsOneOneComplete q)
    {p : α → Prop} (hp : REPred p) : p ≤₁ q := by
  have hred : p ≤₁ fun n : ℕ ↦ ∃ a : α, decode (α := α) n = some a ∧ p a :=
    ⟨encode, Computable.encode, encode_injective, fun a ↦ by simp [encodek]⟩
  exact hred.trans (hq.2 _ (rePred_decode_eq_some_and hp))

/-- No many-one complete predicate is computable. -/
theorem IsManyOneComplete.not_computablePred {q : β → Prop} (hq : IsManyOneComplete q) :
    ¬ ComputablePred q := by
  intro hcomp
  exact ComputablePred.halting_problem 0 <|
    ComputablePred.computable_of_manyOneReducible
      (hq.manyOneReducible (ComputablePred.halting_problem_re 0)) hcomp

/-- The complement of a many-one complete predicate is not c.e. -/
theorem IsManyOneComplete.not_rePred_not {q : β → Prop} (hq : IsManyOneComplete q) :
    ¬ REPred fun b ↦ ¬ q b :=
  fun hnot ↦ hq.not_computablePred (ComputablePred.computable_iff_re_compl_re'.2 ⟨hq.1, hnot⟩)

/-- Every many-one complete predicate admits at least one positive instance. -/
theorem IsManyOneComplete.exists_pos {q : β → Prop} (hq : IsManyOneComplete q) :
    ∃ b, q b := by
  obtain ⟨f, -, hiff⟩ := hq.2 (fun _ : ℕ ↦ True)
    (ComputablePred.to_re ⟨inferInstance, Computable.const true⟩)
  exact ⟨f 0, (hiff 0).1 trivial⟩

/-- Every many-one complete predicate admits at least one negative instance. -/
theorem IsManyOneComplete.exists_neg {q : β → Prop} (hq : IsManyOneComplete q) :
    ∃ b, ¬ q b := by
  obtain ⟨f, -, hiff⟩ := hq.2 (fun _ : ℕ ↦ False)
    (ComputablePred.to_re ⟨inferInstance, Computable.const false⟩)
  exact ⟨f 0, mt (hiff 0).2 False.elim⟩

/-- Any two many-one complete predicates are many-one equivalent. -/
theorem IsManyOneComplete.manyOneEquiv {p : α → Prop} {q : β → Prop}
    (hp : IsManyOneComplete p) (hq : IsManyOneComplete q) : ManyOneEquiv p q :=
  ⟨hq.manyOneReducible hp.1, hp.manyOneReducible hq.1⟩

/-- Any two one-one complete predicates are one-one equivalent. -/
theorem IsOneOneComplete.oneOneEquiv {p : α → Prop} {q : β → Prop}
    (hp : IsOneOneComplete p) (hq : IsOneOneComplete q) : OneOneEquiv p q :=
  ⟨hq.oneOneReducible hp.1, hp.oneOneReducible hq.1⟩

end CompletenessProperties

end REPred

section CompletenessEquivTransfer

variable {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}

/-- Many-one equivalence preserves and reflects many-one completeness. -/
theorem ManyOneEquiv.isManyOneComplete_iff (h : ManyOneEquiv p q) :
    REPred.IsManyOneComplete p ↔ REPred.IsManyOneComplete q :=
  ⟨fun hp ↦ ⟨h.rePred_iff.1 hp.1, fun r hr ↦ (hp.2 r hr).trans h.1⟩,
    fun hq ↦ ⟨h.rePred_iff.2 hq.1, fun r hr ↦ (hq.2 r hr).trans h.2⟩⟩

/-- One-one equivalence preserves and reflects one-one completeness. -/
theorem OneOneEquiv.isOneOneComplete_iff (h : OneOneEquiv p q) :
    REPred.IsOneOneComplete p ↔ REPred.IsOneOneComplete q :=
  ⟨fun hp ↦ ⟨OneOneEquiv.rePred_iff h |>.1 hp.1, fun r hr ↦ (hp.2 r hr).trans h.1⟩,
    fun hq ↦ ⟨OneOneEquiv.rePred_iff h |>.2 hq.1, fun r hr ↦ (hq.2 r hr).trans h.2⟩⟩

end CompletenessEquivTransfer

/-! ### Strong one-one completeness of the five canonical halting sets -/

namespace Nat.Partrec.Code

/-- The self-halting set `Code.haltingSet` is one-one complete. -/
theorem isOneOneComplete_haltingSet : REPred.IsOneOneComplete (· ∈ haltingSet) := by
  refine ⟨(eval_part.comp Computable.id Computable.encode).dom_re, fun p hp ↦ ?_⟩
  have hS : REPred (· ∈ {x : ℕ | p x}) := hp
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hS
  let f : ℕ → Code := fun x ↦ comp c (Code.const x)
  have hf : Computable f :=
    (primrec₂_comp.comp (_root_.Primrec.const c) primrec_const).to_comp
  refine ⟨f, hf, fun x y h ↦ ?_, fun x ↦ ?_⟩
  · simp only [f, Code.comp.injEq, true_and] at h
    exact const_inj h
  · have hdom : (c.eval x).Dom ↔ p x := by
      simpa [domSet] using Set.ext_iff.1 hc x
    have heval : ((f x).eval (encode (f x))).Dom ↔ (c.eval x).Dom := by
      simp [f, eval]
    exact (heval.trans hdom).symm

/-- The paired halting set `Code.pairedHaltingSet` is one-one complete. -/
theorem isOneOneComplete_pairedHaltingSet :
    REPred.IsOneOneComplete (· ∈ pairedHaltingSet) := by
  refine ⟨(eval_part.comp Computable.fst Computable.snd).dom_re, fun p hp ↦ ?_⟩
  exact (isOneOneComplete_haltingSet.2 p hp).trans
    ⟨fun c ↦ (c, encode c), Computable.id.pair Computable.encode,
      fun _ _ h ↦ (Prod.ext_iff.1 h).1, fun _ ↦ Iff.rfl⟩

/-- The nonempty-domain set `Code.nonemptyDomSet` is one-one complete. -/
theorem isOneOneComplete_nonemptyDomSet :
    REPred.IsOneOneComplete (· ∈ nonemptyDomSet) := by
  have hprim : _root_.Primrec fun q : Code × ℕ ↦
      (evaln q.2.unpair.1 q.1 q.2.unpair.2).isSome :=
    _root_.Primrec.option_isSome.comp <|
      primrec_evaln.comp <|
        ((_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)).pair
          _root_.Primrec.fst).pair
          (_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd))
  have hdec : ComputablePred fun q : Code × ℕ ↦
      (evaln q.2.unpair.1 q.1 q.2.unpair.2).isSome = true :=
    Computable.computablePred (by simpa using hprim.to_comp)
  have hre : REPred (· ∈ nonemptyDomSet) := by
    refine (ComputablePred.rePred_exists
      (p := fun (c : Code) (m : ℕ) ↦ (evaln m.unpair.1 c m.unpair.2).isSome = true) hdec).of_eq
      fun c ↦ ?_
    simp only [Option.isSome_iff_exists, mem_nonemptyDomSet, Part.dom_iff_mem, evaln_complete,
      Option.mem_def]
    exact ⟨fun ⟨m, y, hm⟩ ↦ ⟨m.unpair.2, y, m.unpair.1, hm⟩,
      fun ⟨x, y, k, hk⟩ ↦ ⟨Nat.pair k x, y, by simpa using hk⟩⟩
  refine ⟨hre, fun p hp ↦ (isOneOneComplete_pairedHaltingSet.2 p hp).trans ?_⟩
  let r : Code × ℕ → Code := fun q ↦ comp q.1 (Code.const q.2)
  have hr : Computable r :=
    (primrec₂_comp.comp _root_.Primrec.fst (primrec_const.comp _root_.Primrec.snd)).to_comp
  refine ⟨r, hr, ?_, fun q ↦ ?_⟩
  · rintro ⟨c, x⟩ ⟨d, y⟩ h
    simp only [r, Code.comp.injEq] at h
    exact Prod.ext h.1 (const_inj h.2)
  · simp [r, mem_pairedHaltingSet, mem_nonemptyDomSet, eval]

/-- `Code.haltingSet` and `Code.pairedHaltingSet` are one-one equivalent. -/
theorem oneOneEquiv_haltingSet_pairedHaltingSet :
    OneOneEquiv (· ∈ haltingSet) (· ∈ pairedHaltingSet) :=
  isOneOneComplete_haltingSet.oneOneEquiv isOneOneComplete_pairedHaltingSet

/-- `Code.haltingSet` and `Code.nonemptyDomSet` are one-one equivalent. -/
theorem oneOneEquiv_haltingSet_nonemptyDomSet :
    OneOneEquiv (· ∈ haltingSet) (· ∈ nonemptyDomSet) :=
  isOneOneComplete_haltingSet.oneOneEquiv isOneOneComplete_nonemptyDomSet

/-- `Code.pairedHaltingSet` and `Code.nonemptyDomSet` are one-one equivalent. -/
theorem oneOneEquiv_pairedHaltingSet_nonemptyDomSet :
    OneOneEquiv (· ∈ pairedHaltingSet) (· ∈ nonemptyDomSet) :=
  isOneOneComplete_pairedHaltingSet.oneOneEquiv isOneOneComplete_nonemptyDomSet

end Nat.Partrec.Code

namespace Nat.Partrec

/-- `Code.haltingSet` and `Nat.Partrec.diagonalHaltingSet` are one-one equivalent via Gödel
encoding and decoding. -/
theorem oneOneEquiv_haltingSet_diagonalHaltingSet :
    OneOneEquiv (· ∈ Code.haltingSet) (· ∈ diagonalHaltingSet) :=
  ⟨⟨encode, Computable.encode, encode_injective, fun c ↦ by simp⟩,
    ⟨ofNat Code, Computable.ofNat Code, (Denumerable.eqv Code).symm.injective, fun e ↦ by simp⟩⟩

/-- The numerical diagonal halting set `Nat.Partrec.diagonalHaltingSet` is one-one complete. -/
theorem isOneOneComplete_diagonalHaltingSet :
    REPred.IsOneOneComplete (· ∈ diagonalHaltingSet) :=
  (OneOneEquiv.isOneOneComplete_iff oneOneEquiv_haltingSet_diagonalHaltingSet).1
    Code.isOneOneComplete_haltingSet

/-- `Nat.Partrec.diagonalHaltingSet` and `Code.pairedHaltingSet` are one-one equivalent. -/
theorem oneOneEquiv_diagonalHaltingSet_pairedHaltingSet :
    OneOneEquiv (· ∈ diagonalHaltingSet) (· ∈ Code.pairedHaltingSet) :=
  isOneOneComplete_diagonalHaltingSet.oneOneEquiv Code.isOneOneComplete_pairedHaltingSet

/-- `Nat.Partrec.diagonalHaltingSet` and `Code.nonemptyDomSet` are one-one equivalent. -/
theorem oneOneEquiv_diagonalHaltingSet_nonemptyDomSet :
    OneOneEquiv (· ∈ diagonalHaltingSet) (· ∈ Code.nonemptyDomSet) :=
  isOneOneComplete_diagonalHaltingSet.oneOneEquiv Code.isOneOneComplete_nonemptyDomSet

end Nat.Partrec

namespace Set

/-- The Turing jump `(∅ : Set ℕ).jump` of the empty set is one-one complete. -/
theorem isOneOneComplete_jump_empty :
    REPred.IsOneOneComplete (· ∈ (∅ : Set ℕ).jump) :=
  ⟨TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.1
      TauCeti.ArithmeticalHierarchy.isSigma_one_jump,
    fun _ hp ↦ Set.oneOneReducible_jump_of_rePred ∅ hp⟩

/-- `Nat.Partrec.diagonalHaltingSet` and `(∅ : Set ℕ).jump` are one-one equivalent. -/
theorem oneOneEquiv_diagonalHaltingSet_jump_empty :
    OneOneEquiv (· ∈ Nat.Partrec.diagonalHaltingSet) (· ∈ (∅ : Set ℕ).jump) :=
  Nat.Partrec.isOneOneComplete_diagonalHaltingSet.oneOneEquiv isOneOneComplete_jump_empty

/-- `Nat.Partrec.Code.haltingSet` and `(∅ : Set ℕ).jump` are one-one equivalent. -/
theorem oneOneEquiv_haltingSet_jump_empty :
    OneOneEquiv (· ∈ Nat.Partrec.Code.haltingSet) (· ∈ (∅ : Set ℕ).jump) :=
  Nat.Partrec.Code.isOneOneComplete_haltingSet.oneOneEquiv isOneOneComplete_jump_empty

/-- `Nat.Partrec.Code.pairedHaltingSet` and `(∅ : Set ℕ).jump` are one-one equivalent. -/
theorem oneOneEquiv_pairedHaltingSet_jump_empty :
    OneOneEquiv (· ∈ Nat.Partrec.Code.pairedHaltingSet) (· ∈ (∅ : Set ℕ).jump) :=
  Nat.Partrec.Code.isOneOneComplete_pairedHaltingSet.oneOneEquiv isOneOneComplete_jump_empty

/-- `Nat.Partrec.Code.nonemptyDomSet` and `(∅ : Set ℕ).jump` are one-one equivalent. -/
theorem oneOneEquiv_nonemptyDomSet_jump_empty :
    OneOneEquiv (· ∈ Nat.Partrec.Code.nonemptyDomSet) (· ∈ (∅ : Set ℕ).jump) :=
  Nat.Partrec.Code.isOneOneComplete_nonemptyDomSet.oneOneEquiv isOneOneComplete_jump_empty

end Set

/-! ### Non-vacuity and non-tautology witnesses -/

namespace REPred

/-- Positive non-vacuity witness on the nontrivial carrier `ℕ`: there exists a subset of `ℕ`
whose membership predicate is one-one complete. -/
theorem exists_set_nat_isOneOneComplete :
    ∃ S : Set ℕ, IsOneOneComplete (· ∈ S) :=
  ⟨Nat.Partrec.diagonalHaltingSet, Nat.Partrec.isOneOneComplete_diagonalHaltingSet⟩

/-- Positive non-vacuity witness on any denumerable (hence `[Nontrivial]`) carrier `α`:
there exists a subset of `α` whose membership predicate is one-one complete. -/
theorem exists_set_isOneOneComplete (α : Type*) [Denumerable α] :
    ∃ S : Set α, IsOneOneComplete (· ∈ S) := by
  let S : Set α := {a | encode a ∈ Nat.Partrec.diagonalHaltingSet}
  have heqv : OneOneEquiv (· ∈ S) (· ∈ Nat.Partrec.diagonalHaltingSet) :=
    ⟨⟨encode, Computable.encode, encode_injective, fun _ ↦ Iff.rfl⟩,
      ⟨ofNat α, Computable.ofNat α, (Denumerable.eqv α).symm.injective, fun n ↦ by simp [S]⟩⟩
  exact ⟨S, (OneOneEquiv.isOneOneComplete_iff heqv).2
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet⟩

/-- Negative non-tautology witness on the nontrivial carrier `ℕ`: there exists a c.e. subset
of `ℕ` that is not many-one complete (and hence not one-one complete). -/
theorem exists_set_nat_rePred_and_not_isManyOneComplete :
    ∃ S : Set ℕ, REPred (· ∈ S) ∧ ¬ IsManyOneComplete (· ∈ S) := by
  have hempty : ComputablePred (· ∈ (∅ : Set ℕ)) :=
    Computable.computablePred (by simpa using Computable.const false)
  exact ⟨∅, hempty.to_re, fun h ↦ h.not_computablePred hempty⟩

/-- Negative non-tautology witness on any primitive-codable `[Nontrivial]` carrier `α`:
there exists a nonempty, proper c.e. subset of `α` that is not many-one complete. -/
theorem exists_set_rePred_and_not_isManyOneComplete (α : Type*) [Primcodable α] [Nontrivial α] :
    ∃ S : Set α, S.Nonempty ∧ Sᶜ.Nonempty ∧ REPred (· ∈ S) ∧ ¬ IsManyOneComplete (· ∈ S) := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne α
  let S : Set α := {a | encode a = encode a₀}
  have hprim : Primrec fun a : α ↦ decide (encode a = encode a₀) :=
    Primrec.eq.decide.comp Primrec.encode (Primrec.const (encode a₀))
  have hcomp : ComputablePred (· ∈ S) :=
    Computable.computablePred hprim.to_comp
  exact ⟨S, ⟨a₀, rfl⟩, ⟨a₁, fun heq ↦ hne (encode_injective heq).symm⟩,
    hcomp.to_re, fun h ↦ h.not_computablePred hcomp⟩

end REPred

end

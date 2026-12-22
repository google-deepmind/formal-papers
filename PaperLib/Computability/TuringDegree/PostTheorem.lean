module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
import Mathlib.Data.Finset.Max
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Iterate
import TauCeti.Computability.SingleOracle.Relative

/-!
# Post's theorem for the relativized arithmetical hierarchy

This file proves Post's theorem connecting the quantifier-defined arithmetical pointclasses
`IsSigma`, `IsPi`, and `IsDelta` from `TauCeti.Computability.Hierarchy` to finite iterates of the
Turing jump `Set.jump^[n] Z` under standard Lean axioms.

## Main results

* `PaperLib.Computability.isDelta_one_iff_isSigma_zero`: `Δ⁰₁(Z)` coincides with `Σ⁰₀(Z)` (sets
  computable relative to `Z`).
* `PaperLib.Computability.isSigma_zero_empty_iff_computablePred` and
  `PaperLib.Computability.isDelta_one_empty_iff_computablePred`: at the empty oracle, `Σ⁰₀` and
  `Δ⁰₁` coincide with `ComputablePred`.
* `PaperLib.Computability.isSigma_mono_oracle`, `PaperLib.Computability.isPi_mono_oracle`,
  `PaperLib.Computability.isDelta_mono_oracle`: monotonicity of arithmetical pointclasses along
  Turing reductions of oracles.
* `PaperLib.Computability.isSigma_two_iff_isSigma_one_jump`: `Σ⁰₂(Z)` coincides with `Σ⁰₁(Z')`.
* `PaperLib.Computability.isSigma_add_one_iff_isSigma_one_iterate_jump` and
  `PaperLib.Computability.isPi_add_one_iff_isPi_one_iterate_jump`: Post's theorem characterizing
  `Σ⁰_{n+1}(Z)` and `Π⁰_{n+1}(Z)` via the `n`-th Turing jump `Z⁽ⁿ⁾`.
* `PaperLib.Computability.isDelta_add_one_iff_isSigma_zero_iterate_jump`: Post's theorem
  characterizing `Δ⁰_{n+1}(Z)` as the predicates computable relative to `Z⁽ⁿ⁾`.
* `PaperLib.Computability.isSigma_add_one_iterate_jump`,
  `PaperLib.Computability.isSigma_add_one_iff_oneOneReducible_iterate_jump`,
  `PaperLib.Computability.isSigma_add_one_iff_manyOneReducible_iterate_jump`,
  `PaperLib.Computability.not_isPi_add_one_iterate_jump`: completeness and strictness of the
  iterated jump `Z⁽ⁿ⁺¹⁾` at level `Σ⁰_{n+1}(Z)`.

## References

* E. L. Post, *Degrees of recursive unsolvability*, Bull. Amer. Math. Soc. **54** (1948),
  641–642.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.2
  (Theorem IV.2.2).
* Jinwoo Kim, *Program Synthesis is $\Sigma_3^0$-Complete*, arXiv:2405.16997 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace PaperLib.Computability

variable {Z W : Set ℕ} {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop}

/-! ### Oracle monotonicity and empty-oracle characterizations -/

/-- A function computable relative to `∅.oracle` is ordinary `Computable`. -/
theorem computableIn_empty_iff {f : α → β} :
    ComputableIn {(∅ : Set ℕ).oracle} f ↔ Computable f := by
  constructor
  · intro hf
    exact hf.partrec_of_oracle fun g hg ↦ by
      rw [Set.mem_singleton_iff.1 hg, Set.oracle_empty]
      exact Partrec.const' _
  · exact Computable.computableIn

/-- At the empty oracle, `Σ⁰₀` coincides with `ComputablePred`. -/
theorem isSigma_zero_empty_iff_computablePred :
    IsSigma ∅ 0 p ↔ ComputablePred p := by
  rw [isSigma_zero_iff, ComputablePred.computable_iff]
  constructor
  · rintro ⟨b, hb, hbp⟩
    exact ⟨b, computableIn_empty_iff.1 hb, funext fun x ↦ propext (hbp x).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb.computableIn, fun _ ↦ Iff.rfl⟩

/-- At the empty oracle, `Π⁰₁` coincides with co-c.e. predicates. -/
theorem isPi_one_empty_iff_coREPred :
    IsPi ∅ 1 p ↔ REPred (fun x ↦ ¬p x) :=
  (isSigma_not_iff (Z := ∅) (n := 1) (p := p)).symm.trans isSigma_one_empty_iff_rePred

/-- Oracle computability is monotone under Turing reducibility. -/
theorem computableIn_of_turingReducible {f : α → β} (hZW : TuringReducible Z.oracle W.oracle)
    (hf : ComputableIn {Z.oracle} f) : ComputableIn {W.oracle} f := by
  have hind : ComputableIn {W.oracle} (Z.indicator 1 : ℕ → ℕ) :=
    (Set.turingReducible_iff_computableIn_indicator Z W.oracle).1 hZW
  exact hf.subst fun g hg ↦ by
    rw [Set.mem_singleton_iff.1 hg, Z.oracle_eq_indicator]
    exact hind.recursiveIn

/-- `Σ⁰ₙ` is monotone in the oracle under Turing reducibility. -/
theorem isSigma_mono_oracle (hZW : TuringReducible Z.oracle W.oracle)
    (hp : IsSigma Z n p) : IsSigma W n p := by
  induction n generalizing α with
  | zero =>
    obtain ⟨b, hb, hbp⟩ := isSigma_zero_iff.1 hp
    exact isSigma_zero_iff.2 ⟨b, computableIn_of_turingReducible hZW hb, hbp⟩
  | succ n ih =>
    obtain ⟨q, hq, hpq⟩ := isSigma_succ_iff.1 hp
    exact isSigma_succ_iff.2 ⟨q, isSigma_not_iff.1 (ih (isSigma_not_iff.2 hq)), hpq⟩

/-- `Π⁰ₙ` is monotone in the oracle under Turing reducibility. -/
theorem isPi_mono_oracle (hZW : TuringReducible Z.oracle W.oracle)
    (hp : IsPi Z n p) : IsPi W n p :=
  isSigma_not_iff.1 (isSigma_mono_oracle hZW (isSigma_not_iff.2 hp))

/-- `Δ⁰ₙ` is monotone in the oracle under Turing reducibility. -/
theorem isDelta_mono_oracle (hZW : TuringReducible Z.oracle W.oracle)
    (hp : IsDelta Z n p) : IsDelta W n p := by
  obtain ⟨hS, hP⟩ := isDelta_iff.1 hp
  exact isDelta_iff.2 ⟨isSigma_mono_oracle hZW hS, isPi_mono_oracle hZW hP⟩

/-! ### Level-one Δ⁰₁ characterization -/

/-- A predicate is both `Σ⁰₁(Z)` and `Π⁰₁(Z)` if and only if it is computable relative to `Z`. -/
theorem isDelta_one_iff_isSigma_zero : IsDelta Z 1 p ↔ IsSigma Z 0 p := by
  constructor
  · intro h
    obtain ⟨hS, hP⟩ := isDelta_iff.1 h
    obtain ⟨b₁, hb₁, h₁⟩ := isSigma_one_iff.1 hS
    obtain ⟨b₂, hb₂, h₂⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hP)
    have hboth : ComputableIn {Z.oracle} (fun a : α × ℕ ↦ b₁ a || b₂ a) :=
      Primrec.or.computableIn.comp (hb₁.pair hb₂)
    have hneg : ComputableIn {Z.oracle} (fun a : α × ℕ ↦ !(b₁ a || b₂ a)) :=
      Primrec.not.computableIn.comp hboth
    have hdom : ∀ x : α, ∃ y, (b₁ (x, y) || b₂ (x, y)) = true := by
      intro x
      by_cases hx : p x
      · obtain ⟨y, hy⟩ := (h₁ x).1 hx
        exact ⟨y, by simp [hy]⟩
      · obtain ⟨y, hy⟩ := (h₂ x).1 hx
        exact ⟨y, by simp [hy]⟩
    let witness : α → ℕ := fun x ↦ Nat.find (hdom x)
    have hw_rec : RecursiveIn {Z.oracle} (fun x : α ↦ Part.some (witness x)) := by
      have hr : RecursiveIn {Z.oracle}
          (fun x : α ↦ Nat.rfind fun y ↦ Part.some (b₁ (x, y) || b₂ (x, y))) := by
        unfold ComputableIn RecursiveIn at hneg
        unfold RecursiveIn
        exact hneg.rfind.of_eq fun n ↦ by
          cases e : decode (α := α) n with
          | none =>
            simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
          | some x =>
            simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
              Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
            congr 1
            funext y
            cases b₁ (x, y) || b₂ (x, y) <;> rfl
      refine hr.of_eq fun x ↦ Part.ext' ?_ ?_
      · simp only [Part.some_dom, iff_true]
        obtain ⟨y, hy⟩ := hdom x
        exact Nat.rfind_dom.2 ⟨y, by simp [hy], fun _ ↦ trivial⟩
      · intro h₁d _
        simp only [Part.get_some]
        refine Eq.symm ((Nat.find_eq_iff (hdom x)).2 ⟨?_, fun m hm ↦ ?_⟩)
        · exact (Part.mem_some_iff.1 (Nat.rfind_spec (Part.get_mem h₁d))).symm
        · have hmin := Part.mem_some_iff.1 (Nat.rfind_min (Part.get_mem h₁d) hm)
          intro htrue
          rw [htrue] at hmin
          exact Bool.noConfusion hmin
    have hw_comp : ComputableIn {Z.oracle} witness := hw_rec
    refine isSigma_zero_iff.2 ⟨fun x ↦ b₁ (x, witness x),
      hb₁.comp (ComputableIn.id.pair hw_comp), fun x ↦ ?_⟩
    constructor
    · intro htrue
      exact (h₁ x).2 ⟨witness x, htrue⟩
    · intro hx
      have hspec : (b₁ (x, witness x) || b₂ (x, witness x)) = true := Nat.find_spec (hdom x)
      cases hb1 : b₁ (x, witness x)
      · rw [hb1, Bool.false_or] at hspec
        exact absurd hx ((h₂ x).2 ⟨witness x, hspec⟩)
      · exact hb1
  · intro h
    exact isDelta_iff.2 ⟨h.one_of_zero, (isPi_zero_iff.2 h).succ⟩

/-- At the empty oracle, `Δ⁰₁` coincides with `ComputablePred`. -/
theorem isDelta_one_empty_iff_computablePred :
    IsDelta ∅ 1 p ↔ ComputablePred p :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_empty_iff_computablePred

/-! ### Single-jump reduction for Σ⁰₂(Z) -/

/-- A bounded oracle run against `Z.jump` reduces to a `Σ⁰₂(Z)` statement: guess the fuel `k`,
the finite set `m` of positive jump answers below `k`, and a uniform halting bound `W` certifying
all positive answers, then universally verify that no negative answer below `k` halts at any
stage `t`. -/
private theorem dom_eval_jump_iff (Z : Set ℕ) (c : Code) (n : ℕ) :
    (Code.eval Z.jump.oracle c n).Dom ↔
      ∃ y : ℕ, ∀ t : ℕ,
        let k := y.unpair.1
        let m := y.unpair.2.unpair.1
        let W := y.unpair.2.unpair.2
        (Code.evaln (fun z ↦ some (bif m.testBit z then 1 else 0)) k c n).isSome = true ∧
          (∀ i < k, m.testBit i = true →
            (Code.evaln (fun u ↦ some (Z.indicator 1 u)) W (ofNat Code i) i).isSome = true) ∧
          (∀ i < k, m.testBit i = false →
            (Code.evaln (fun u ↦ some (Z.indicator 1 u)) t (ofNat Code i) i).isSome = false) := by
  classical
  have hZans : ∀ z y, some (Z.indicator 1 z) = some y ↔ y ∈ Z.oracle z := by
    simp [eq_comm]
  constructor
  · intro hdom
    obtain ⟨out, hout⟩ := Part.dom_iff_mem.1 hdom
    rw [Z.jump.oracle_eq_indicator, Code.mem_eval_iff_exists_evaln_range_map] at hout
    obtain ⟨k, d, hd, -⟩ := hout
    let posSet : Finset ℕ := (Finset.range k).filter (· ∈ Z.jump)
    let m : ℕ := Finset.equivBitIndices.symm posSet
    have hm_iff : ∀ i, i ∈ Finset.equivBitIndices m ↔ i < k ∧ i ∈ Z.jump := by
      intro i
      simp [m, posSet]
    have hfuel : ∀ i ∈ posSet, ∃ t : ℕ,
        (Code.evaln (fun u ↦ some (Z.indicator 1 u)) t (ofNat Code i) i).isSome = true := by
      intro i hi
      have hmem : i ∈ Z.jump := (Finset.mem_filter.1 hi).2
      rw [Set.mem_jump, Part.dom_iff_mem] at hmem
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨t, dt, hdt, -⟩ := (Code.mem_eval_iff_exists_evaln hZans).1 hv
      exact ⟨t, by simp [hdt]⟩
    choose fW hfW using hfuel
    let W : ℕ := posSet.attach.sup (fun i ↦ fW i.val i.property)
    refine ⟨Nat.pair k (Nat.pair m W), fun t ↦ ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨?_, ?_, ?_⟩
    · have heq : Code.evaln (fun z ↦ some (bif m.testBit z then 1 else 0)) k c n = some d := by
        refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
        have hzk : z < k := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
        have hlen : z < ((List.range k).map (Z.jump.indicator (1 : ℕ → ℕ))).length := by
          simpa using hzk
        rw [List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_range]
        congr 1
        rw [Set.indicator_apply, Pi.one_apply]
        by_cases hzj : z ∈ Z.jump
        · have hzm : z ∈ Finset.equivBitIndices m := (hm_iff z).2 ⟨hzk, hzj⟩
          have hbit : m.testBit z = true := by simpa using hzm
          rw [ite_eq_left hzj, hbit]
          rfl
        · have hzm : z ∉ Finset.equivBitIndices m := fun h ↦ hzj ((hm_iff z).1 h).2
          have hbit : m.testBit z = false := by
            have : m.testBit z ≠ true := by simpa using hzm
            cases hb : m.testBit z
            · rfl
            · exact absurd hb this
          rw [ite_eq_right hzj, hbit]
          rfl
      rw [heq]
      rfl
    · intro i hik him
      have him' : i ∈ Finset.equivBitIndices m := by simpa using him
      have hi_pos : i ∈ posSet :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, ((hm_iff i).1 him').2⟩
      have hle : fW i hi_pos ≤ W :=
        Finset.le_sup (f := fun j : {x // x ∈ posSet} ↦ fW j.val j.property)
          (Finset.mem_attach posSet ⟨i, hi_pos⟩)
      obtain ⟨di, hdi⟩ := Option.isSome_iff_exists.1 (hfW i hi_pos)
      rw [Code.evaln_mono hle hdi]
      rfl
    · intro i hik him
      have him' : i ∉ Finset.equivBitIndices m := by simpa using him
      have hnot : i ∉ Z.jump := fun hi ↦ him' ((hm_iff i).2 ⟨hik, hi⟩)
      cases hrun : Code.evaln (fun u ↦ some (Z.indicator 1 u)) t (ofNat Code i) i with
      | none => rfl
      | some di =>
        exfalso
        apply hnot
        rw [Set.mem_jump, Part.dom_iff_mem]
        exact ⟨di.output, (Code.mem_eval_iff_exists_evaln hZans).2 ⟨t, di, hrun, rfl⟩⟩
  · rintro ⟨y, hy⟩
    let k := y.unpair.1
    let m := y.unpair.2.unpair.1
    let W := y.unpair.2.unpair.2
    obtain ⟨hrun, hpos, _⟩ := hy 0
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hrun
    have hagree : ∀ z < d.use, ∀ v,
        some (bif m.testBit z then 1 else 0) = some v → v ∈ Z.jump.oracle z := by
      intro z hz v hv
      have hzk : z < k := hz.trans_le (Code.evaln_use_le hd)
      have hv' : v = bif m.testBit z then 1 else 0 := (Option.some.inj hv).symm
      rw [hv', Set.oracle_apply, Part.mem_some_iff, Set.indicator_apply, Pi.one_apply]
      cases hbit : m.testBit z
      · have hnot : z ∉ Z.jump := by
          intro hmem
          rw [Set.mem_jump, Part.dom_iff_mem] at hmem
          obtain ⟨v', hv'⟩ := hmem
          obtain ⟨t, dt, hdt, -⟩ := (Code.mem_eval_iff_exists_evaln hZans).1 hv'
          have hfalse := (hy t).2.2 z hzk hbit
          simp [hdt] at hfalse
        rw [ite_eq_right hnot]
        rfl
      · have hmem : z ∈ Z.jump := by
          obtain ⟨dz, hdz⟩ := Option.isSome_iff_exists.1 (hpos z hzk hbit)
          rw [Set.mem_jump, Part.dom_iff_mem]
          exact ⟨dz.output, (Code.mem_eval_iff_exists_evaln hZans).2 ⟨W, dz, hdz, rfl⟩⟩
        rw [ite_eq_left hmem]
        rfl
    exact Part.dom_iff_mem.2 ⟨d.output, Code.evaln_sound hd hagree⟩

private theorem primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  have : (fun l : List Bool ↦ l.all id) = fun l ↦
      l.foldl (fun acc b ↦ acc && b) true := by
    funext l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.all_cons, id_eq, List.foldl_cons, Bool.true_and]
      cases b
      · simp only [Bool.false_and]
        clear ih
        induction bs with
        | nil => rfl
        | cons c cs ihc => simpa using ihc
      · simpa using ih
  rw [this]
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × Bool) ↦ p.1 && p.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.id (Primrec.const true) hstep

private theorem computableIn_evaln_diag (Z : Set ℕ) :
    ComputableIn {Z.oracle} (fun n : ℕ ↦
      (Code.evaln (fun u ↦ some (Z.indicator 1 u)) n.unpair.1
        (ofNat Code n.unpair.2) n.unpair.2).isSome) := by
  have hσ : ComputableIn₂ {Z.oracle} (fun (_ : ℕ) z ↦ Z.indicator 1 z) :=
    Z.computableIn_indicator.comp ComputableIn.snd
  have hargs : ComputableIn {Z.oracle} (fun n : ℕ ↦
      (0, n.unpair.1, ofNat Code n.unpair.2, n.unpair.2)) :=
    (Primrec.const 0 |>.pair <|
      (Primrec.fst.comp Primrec.unpair).pair <|
      ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.unpair)).pair
        (Primrec.snd.comp Primrec.unpair)).computableIn
  exact Primrec.option_isSome.computableIn.comp ((Code.computableIn_evaln hσ).comp hargs)

private theorem computableIn_and {γ : Type*} [Primcodable γ] {O : Set (ℕ →. ℕ)}
    {f g : γ → Bool} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a ↦ f a && g a) :=
  Primrec.and.computableIn.comp (hf.pair hg)

private theorem computableIn_cond_bool {γ : Type*} [Primcodable γ] {O : Set (ℕ →. ℕ)}
    {c f g : γ → Bool} (hc : ComputableIn O c) (hf : ComputableIn O f)
    (hg : ComputableIn O g) : ComputableIn O (fun a ↦ bif c a then f a else g a) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

private theorem computableIn_jumpBitCheck (Z : Set ℕ) :
    ComputableIn₂ {Z.oracle} (fun (p : ℕ) (i : ℕ) ↦
      bif p.unpair.1.testBit i then
        (Code.evaln (fun u ↦ some (Z.indicator 1 u)) p.unpair.2.unpair.1
          (ofNat Code i) i).isSome
      else
        !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) p.unpair.2.unpair.2
          (ofNat Code i) i).isSome) := by
  have hmem : ComputableIn {Z.oracle} (fun q : ℕ × ℕ ↦ q.1.unpair.1.testBit q.2) :=
    (Primrec.nat_testBit.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).computableIn
  have hpos0 : ComputableIn {Z.oracle} (fun q : ℕ × ℕ ↦
      (Code.evaln (fun u ↦ some (Z.indicator 1 u))
        (Nat.pair q.1.unpair.2.unpair.1 q.2).unpair.1
        (ofNat Code (Nat.pair q.1.unpair.2.unpair.1 q.2).unpair.2)
        (Nat.pair q.1.unpair.2.unpair.1 q.2).unpair.2).isSome) :=
    (computableIn_evaln_diag Z).comp
      (Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
          Primrec.fst))))
        Primrec.snd).computableIn
  have hpos : ComputableIn {Z.oracle} (fun q : ℕ × ℕ ↦
      (Code.evaln (fun u ↦ some (Z.indicator 1 u)) q.1.unpair.2.unpair.1
        (ofNat Code q.2) q.2).isSome) :=
    hpos0.of_eq fun q ↦ by simp only [Nat.unpair_pair]
  have hneg0 : ComputableIn {Z.oracle} (fun q : ℕ × ℕ ↦
      (Code.evaln (fun u ↦ some (Z.indicator 1 u))
        (Nat.pair q.1.unpair.2.unpair.2 q.2).unpair.1
        (ofNat Code (Nat.pair q.1.unpair.2.unpair.2 q.2).unpair.2)
        (Nat.pair q.1.unpair.2.unpair.2 q.2).unpair.2).isSome) :=
    (computableIn_evaln_diag Z).comp
      (Primrec₂.natPair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
          Primrec.fst))))
        Primrec.snd).computableIn
  have hneg : ComputableIn {Z.oracle} (fun q : ℕ × ℕ ↦
      !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) q.1.unpair.2.unpair.2
        (ofNat Code q.2) q.2).isSome) :=
    Primrec.not.computableIn.comp (hneg0.of_eq fun q ↦ by simp only [Nat.unpair_pair])
  exact computableIn_cond_bool hmem hpos hneg

/-- Bounded verification for `dom_eval_jump_iff` is computable relative to `Z`. -/
private theorem computableIn_jumpMatrix (Z : Set ℕ) (c : Code) :
    ComputableIn {Z.oracle} (fun a : (ℕ × ℕ) × ℕ ↦
      (Code.evaln (fun z ↦ some (bif a.1.2.unpair.2.unpair.1.testBit z then 1 else 0))
        a.1.2.unpair.1 c a.1.1).isSome &&
        ((List.range a.1.2.unpair.1).map (fun i ↦
          bif a.1.2.unpair.2.unpair.1.testBit i then
            (Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.1.2.unpair.2.unpair.2
              (ofNat Code i) i).isSome
          else
            !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.2
              (ofNat Code i) i).isSome)).all id) := by
  have hmain : ComputableIn {Z.oracle} (fun a : (ℕ × ℕ) × ℕ ↦
      (Code.evaln (fun z ↦ some (bif a.1.2.unpair.2.unpair.1.testBit z then 1 else 0))
        a.1.2.unpair.1 c a.1.1).isSome) := by
    have hbitAns : Primrec₂ (fun m z : ℕ ↦ some (bif m.testBit z then (1 : ℕ) else 0)) :=
      Primrec.option_some.comp
        (Primrec.cond Primrec.nat_testBit (Primrec.const 1) (Primrec.const 0))
    have hprim : Primrec (fun a : (ℕ × ℕ) × ℕ ↦
        (Code.evaln (fun z ↦ some (bif a.1.2.unpair.2.unpair.1.testBit z then 1 else 0))
          a.1.2.unpair.1 c a.1.1).isSome) :=
      Primrec.option_isSome.comp <|
        (Code.primrec_evaln hbitAns).comp <|
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.snd.comp Primrec.fst))))).pair <|
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))).pair <|
          (Primrec.const c).pair (Primrec.fst.comp Primrec.fst)
    exact hprim.computableIn
  have hlist_nat : ComputableIn {Z.oracle} (fun m : ℕ ↦
      (List.range m.unpair.2).map (fun i ↦
        bif m.unpair.1.unpair.1.testBit i then
          (Code.evaln (fun u ↦ some (Z.indicator 1 u)) m.unpair.1.unpair.2.unpair.1
            (ofNat Code i) i).isSome
        else
          !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) m.unpair.1.unpair.2.unpair.2
            (ofNat Code i) i).isSome)) :=
    (computableIn_jumpBitCheck Z).list_range_map.comp Primrec.unpair.computableIn
  have hpack : Primrec (fun a : (ℕ × ℕ) × ℕ ↦
      Nat.pair
        (Nat.pair a.1.2.unpair.2.unpair.1 (Nat.pair a.1.2.unpair.2.unpair.2 a.2))
        a.1.2.unpair.1) :=
    Primrec₂.natPair.comp
      (Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
          (Primrec.snd.comp Primrec.fst)))))
        (Primrec₂.natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.snd.comp Primrec.fst)))))
          Primrec.snd))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
  have hlist : ComputableIn {Z.oracle} (fun a : (ℕ × ℕ) × ℕ ↦
      (List.range a.1.2.unpair.1).map (fun i ↦
        bif a.1.2.unpair.2.unpair.1.testBit i then
          (Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.1.2.unpair.2.unpair.2
            (ofNat Code i) i).isSome
        else
          !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.2
            (ofNat Code i) i).isSome)) :=
    (hlist_nat.comp hpack.computableIn).of_eq fun a ↦ by simp only [Nat.unpair_pair]
  exact computableIn_and hmain (primrec_list_all_id.computableIn.comp hlist)

/-- **Single-step Post equivalence:** `Σ⁰₂(Z)` coincides with `Σ⁰₁(Z')`. -/
theorem isSigma_two_iff_isSigma_one_jump :
    IsSigma Z 2 p ↔ IsSigma Z.jump 1 p := by
  constructor
  · intro hp
    obtain ⟨q, hq, hpq⟩ := isSigma_succ_iff.1 hp
    obtain ⟨f, hf, -, hfq⟩ := (isSigma_not_iff.2 hq).oneOneReducible_jump
    have hb : ComputableIn {Z.jump.oracle} (fun a : α × ℕ ↦
        decide (Z.jump.indicator 1 (f a) = 0)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.computableIn.comp
        (Z.jump.computableIn_indicator.comp hf.computableIn)
    refine isSigma_one_iff.2 ⟨_, hb, fun x ↦ (hpq x).trans (exists_congr fun y ↦ ?_)⟩
    have hnot : ¬q (x, y) ↔ f (x, y) ∈ Z.jump := hfq (x, y)
    by_cases hmem : f (x, y) ∈ Z.jump
    · have hqfalse : ¬q (x, y) := hnot.2 hmem
      simp [Set.indicator_of_mem hmem, hqfalse]
    · have hqtrue : q (x, y) := by
        by_contra hnq
        exact hmem (hnot.1 hnq)
      simp [Set.indicator_of_notMem hmem, hqtrue]
  · intro hp
    obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hp
    have hdom : IsSigma Z 2 (fun n : ℕ ↦ (Code.eval Z.jump.oracle c n).Dom) := by
      let B : (ℕ × ℕ) × ℕ → Bool := fun a ↦
        (Code.evaln (fun z ↦ some (bif a.1.2.unpair.2.unpair.1.testBit z then 1 else 0))
          a.1.2.unpair.1 c a.1.1).isSome &&
          ((List.range a.1.2.unpair.1).map (fun i ↦
            bif a.1.2.unpair.2.unpair.1.testBit i then
              (Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.1.2.unpair.2.unpair.2
                (ofNat Code i) i).isSome
            else
              !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) a.2
                (ofNat Code i) i).isSome)).all id
      have hB : ComputableIn {Z.oracle} B := computableIn_jumpMatrix Z c
      have hpi : IsPi Z 1 (fun q : ℕ × ℕ ↦ ∀ t : ℕ, B (q, t) = true) :=
        isPi_succ_iff.2 ⟨fun a ↦ B a = true,
          isSigma_zero_iff.2 ⟨B, hB, fun _ ↦ Iff.rfl⟩, fun _ ↦ Iff.rfl⟩
      refine isSigma_succ_iff.2 ⟨_, hpi, fun n ↦ (dom_eval_jump_iff Z c n).trans ?_⟩
      refine exists_congr fun y ↦ forall_congr' fun t ↦ ?_
      simp only [B, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun i hik ↦ ?_⟩
        cases hbit : y.unpair.2.unpair.1.testBit i
        · simpa using h3 i hik hbit
        · simpa using h2 i hik hbit
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i hik hbit ↦ ?_, fun i hik hbit ↦ ?_⟩
        · have hi := h2 i hik
          rw [hbit] at hi
          simpa using hi
        · have hi := h2 i hik
          rw [hbit] at hi
          simpa using hi
    exact (hdom.preimage Primrec.encode.computableIn).of_eq fun x ↦ (hc x).symm

/-! ### Post's theorem at all finite levels -/

/-- Shifting up one arithmetical level corresponds to one Turing jump of the oracle for every
positive level `k + 1`. -/
theorem isSigma_add_two_iff_isSigma_add_one_jump :
    IsSigma Z (n + 2) p ↔ IsSigma Z.jump (n + 1) p := by
  induction n generalizing α with
  | zero => exact isSigma_two_iff_isSigma_one_jump
  | succ n ih =>
    rw [isSigma_succ_iff, isSigma_succ_iff]
    refine exists_congr fun q ↦ and_congr_left fun _ ↦ ?_
    rw [← isSigma_not_iff, ← isSigma_not_iff]
    exact ih

/-- **Post's theorem (Σ form):** `Σ⁰_{n+1}(Z)` coincides with `Σ⁰₁(Z⁽ⁿ⁾)`. -/
theorem isSigma_add_one_iff_isSigma_one_iterate_jump :
    IsSigma Z (n + 1) p ↔ IsSigma (Set.jump^[n] Z) 1 p := by
  induction n generalizing Z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact isSigma_add_two_iff_isSigma_add_one_jump.trans (ih (Z := Z.jump))

/-- **Post's theorem (Π form):** `Π⁰_{n+1}(Z)` coincides with `Π⁰₁(Z⁽ⁿ⁾)`. -/
theorem isPi_add_one_iff_isPi_one_iterate_jump :
    IsPi Z (n + 1) p ↔ IsPi (Set.jump^[n] Z) 1 p := by
  rw [← isSigma_not_iff, ← isSigma_not_iff]
  exact isSigma_add_one_iff_isSigma_one_iterate_jump

/-- **Post's theorem (Δ form):** `Δ⁰_{n+1}(Z)` coincides with predicates computable relative to
`Z⁽ⁿ⁾`. -/
theorem isDelta_add_one_iff_isSigma_zero_iterate_jump :
    IsDelta Z (n + 1) p ↔ IsSigma (Set.jump^[n] Z) 0 p := by
  rw [isDelta_iff, isSigma_add_one_iff_isSigma_one_iterate_jump,
    isPi_add_one_iff_isPi_one_iterate_jump, ← isDelta_iff, isDelta_one_iff_isSigma_zero]

/-! ### Completeness and strictness of iterated jumps -/

/-- The `(n + 1)`-th Turing jump `Z⁽ⁿ⁺¹⁾` belongs to `Σ⁰_{n+1}(Z)`. -/
theorem isSigma_add_one_iterate_jump :
    IsSigma Z (n + 1) (· ∈ Set.jump^[n + 1] Z) := by
  rw [isSigma_add_one_iff_isSigma_one_iterate_jump, Function.iterate_succ_apply']
  exact isSigma_one_jump

/-- Every `Σ⁰_{n+1}(Z)` predicate reduces one-one to `Z⁽ⁿ⁺¹⁾`. -/
theorem oneOneReducible_iterate_jump_of_isSigma (hp : IsSigma Z (n + 1) p) :
    OneOneReducible p (· ∈ Set.jump^[n + 1] Z) := by
  rw [Function.iterate_succ_apply']
  exact (isSigma_add_one_iff_isSigma_one_iterate_jump.1 hp).oneOneReducible_jump

/-- `Σ⁰_{n+1}(Z)` is characterized by one-one reducibility to `Z⁽ⁿ⁺¹⁾`. -/
theorem isSigma_add_one_iff_oneOneReducible_iterate_jump :
    IsSigma Z (n + 1) p ↔ OneOneReducible p (· ∈ Set.jump^[n + 1] Z) := by
  constructor
  · exact oneOneReducible_iterate_jump_of_isSigma
  · rintro ⟨f, hf, -, hpf⟩
    exact (isSigma_add_one_iterate_jump.preimage hf.computableIn).of_eq fun x ↦ (hpf x).symm

/-- `Σ⁰_{n+1}(Z)` is characterized by many-one reducibility to `Z⁽ⁿ⁺¹⁾`. -/
theorem isSigma_add_one_iff_manyOneReducible_iterate_jump :
    IsSigma Z (n + 1) p ↔ ManyOneReducible p (· ∈ Set.jump^[n + 1] Z) := by
  constructor
  · exact fun hp ↦ (oneOneReducible_iterate_jump_of_isSigma hp).to_many_one
  · rintro ⟨f, hf, hpf⟩
    exact (isSigma_add_one_iterate_jump.preimage hf.computableIn).of_eq fun x ↦ (hpf x).symm

/-- The `(n + 1)`-th jump `Z⁽ⁿ⁺¹⁾` does not belong to `Π⁰_{n+1}(Z)`. -/
theorem not_isPi_add_one_iterate_jump :
    ¬IsPi Z (n + 1) (· ∈ Set.jump^[n + 1] Z) := by
  intro hpi
  have hdelta : IsDelta Z (n + 1) (· ∈ Set.jump^[n + 1] Z) :=
    isDelta_iff.2 ⟨isSigma_add_one_iterate_jump, hpi⟩
  have hzero : IsSigma (Set.jump^[n] Z) 0 (· ∈ Set.jump^[n + 1] Z) :=
    isDelta_add_one_iff_isSigma_zero_iterate_jump.1 hdelta
  obtain ⟨b, hb, hbp⟩ := isSigma_zero_iff.1 hzero
  have hind : ComputableIn {(Set.jump^[n] Z).oracle}
      ((Set.jump^[n + 1] Z).indicator 1 : ℕ → ℕ) := by
    have hcond : Primrec (fun c : Bool ↦ bif c then (1 : ℕ) else 0) :=
      Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
    refine (hcond.computableIn.comp hb).of_eq fun x ↦ ?_
    dsimp only
    by_cases hx : x ∈ Set.jump^[n + 1] Z
    · rw [Set.indicator_of_mem hx, Pi.one_apply, (hbp x).2 hx]
      rfl
    · have hbf : b x = false := by
        cases hbx : b x
        · rfl
        · exact absurd ((hbp x).1 hbx) hx
      rw [Set.indicator_of_notMem hx, hbf]
      rfl
  have ht : TuringReducible (Set.jump^[n + 1] Z).oracle (Set.jump^[n] Z).oracle :=
    (Set.turingReducible_iff_computableIn_indicator _ _).2 hind
  rw [Function.iterate_succ_apply'] at ht
  exact Set.not_jump_turingReducible (Set.jump^[n] Z) ht

/-- The `(n + 1)`-th jump `Z⁽ⁿ⁺¹⁾` does not belong to `Δ⁰_{n+1}(Z)`. -/
theorem not_isDelta_add_one_iterate_jump :
    ¬IsDelta Z (n + 1) (· ∈ Set.jump^[n + 1] Z) :=
  fun h ↦ not_isPi_add_one_iterate_jump (isDelta_iff.1 h).2

/-- A `Σ⁰_{n+1}(Z)`-hard predicate cannot belong to `Π⁰_{n+1}(Z)`. -/
theorem not_isPi_of_manyOneHard_sigma (hhard : ∀ q : ℕ → Prop, IsSigma Z (n + 1) q →
    ManyOneReducible q p) : ¬IsPi Z (n + 1) p := by
  intro hpi
  obtain ⟨f, hf, hiff⟩ := hhard (· ∈ Set.jump^[n + 1] Z) isSigma_add_one_iterate_jump
  exact not_isPi_add_one_iterate_jump ((hpi.preimage hf.computableIn).of_eq fun x ↦ (hiff x).symm)

/-- Any `Σ⁰_{n+1}(Z)` predicate is `Σ⁰₁` relative to any `Π⁰ₙ(Z)`-hard oracle `O` (for `n ≥ 1`,
and for `n = 0` relative to any oracle `O` computing `Z`). -/
theorem isSigma_one_of_manyOneHard_pi {O : Set ℕ} (hp : IsSigma Z (n + 1) p)
    (hZO : TuringReducible Z.oracle O.oracle)
    (hO : ∀ q : ℕ → Prop, IsPi Z n q → ManyOneReducible q (· ∈ O)) :
    IsSigma O 1 p := by
  cases n with
  | zero =>
    exact isSigma_mono_oracle hZO hp
  | succ m =>
    have hcomp : IsPi Z (m + 1) (fun x ↦ x ∉ Set.jump^[m + 1] Z) :=
      isPi_not_iff.2 isSigma_add_one_iterate_jump
    obtain ⟨f, hf, hiff⟩ := hO _ hcomp
    have hjump_le : TuringReducible (Set.jump^[m + 1] Z).oracle O.oracle := by
      have hind : ComputableIn {O.oracle} ((Set.jump^[m + 1] Z).indicator 1 : ℕ → ℕ) := by
        have hcond : Primrec (fun v : ℕ ↦ if v = 0 then (1 : ℕ) else 0) :=
          Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
            (Primrec.const 1) (Primrec.const 0)
        refine (hcond.computableIn.comp (O.computableIn_indicator.comp hf.computableIn)).of_eq
          fun x ↦ ?_
        dsimp only
        by_cases hx : x ∈ Set.jump^[m + 1] Z
        · have hnot : f x ∉ O := fun hmem ↦ ((hiff x).2 hmem) hx
          rw [Set.indicator_of_mem hx, Pi.one_apply, Set.indicator_of_notMem hnot]
          rfl
        · have hmem : f x ∈ O := (hiff x).1 hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hmem, Pi.one_apply]
          rfl
      exact (Set.turingReducible_iff_computableIn_indicator _ _).2 hind
    exact isSigma_mono_oracle hjump_le (isSigma_add_one_iff_isSigma_one_iterate_jump.1 hp)

/-- Any `Π⁰_{n+1}(Z)` predicate is `Π⁰₁` relative to any `Σ⁰ₙ(Z)`-hard oracle `O` (for `n ≥ 1`,
and for `n = 0` relative to any oracle `O` computing `Z`). -/
theorem isPi_one_of_manyOneHard_sigma {O : Set ℕ} (hp : IsPi Z (n + 1) p)
    (hZO : TuringReducible Z.oracle O.oracle)
    (hO : ∀ q : ℕ → Prop, IsSigma Z n q → ManyOneReducible q (· ∈ O)) :
    IsPi O 1 p := by
  cases n with
  | zero =>
    exact isPi_mono_oracle hZO hp
  | succ m =>
    have hred : ManyOneReducible (· ∈ Set.jump^[m + 1] Z) (· ∈ O) :=
      hO _ isSigma_add_one_iterate_jump
    exact isPi_mono_oracle hred.turingReducible_oracle
      (isPi_add_one_iff_isPi_one_iterate_jump.1 hp)

end PaperLib.Computability

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.CodedPrefixSequences
public import PaperLib.Logic.ReverseMathematics.SimpleTypeModel

import Mathlib.Tactic.FinCases

/-!
# Kohlenbach's Continuous Associate Model $\mathsf{ECF}(\mathcal{S})$ over $\mathsf{RCA}_0$

This module constructs Kohlenbach's model $\mathsf{ECF}(\mathcal{S})$ of extensional continuous
functionals (represented by coded Kleene–Kreisel associates) over any `ExpArith` model
$(M_0, \mathcal{S})$ of $\mathsf{RCA}_0$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TypeStructure.ObjRep`, `PaperLib.TypeStructure.streamRep`: raw associate carrier
  representation and uniform stream view across simple finite types.
- `PaperLib.TypeStructure.HasUniqueAssocVal`, `PaperLib.TypeStructure.evalAssocBase`,
  `PaperLib.TypeStructure.appRep`: unique positive prefix-query evaluation and partial associate
  application.
- `PaperLib.TypeStructure.isConstPrefCodeFormula`, `PaperLib.TypeStructure.mUnpair1EqFormula`,
  `PaperLib.TypeStructure.mUnpair2EqFormula`, `PaperLib.TypeStructure.prefAtEqFormula`:
  $\Sigma^0_0$ formulas for constant prefix codes, unpairing, and prefix-entry extraction.
- `PaperLib.TypeStructure.AssocRel`, `PaperLib.TypeStructure.ecfSetoid`,
  `PaperLib.TypeStructure.ecf`: extensional associate partial equivalence relation and quotient
  `TypeStructure` $\mathsf{ECF}(\mathcal{S})$.
- `PaperLib.TypeStructure.arity`, `PaperLib.TypeStructure.ArgTuple`,
  `PaperLib.TypeStructure.appArgs`, `PaperLib.TypeStructure.ArgRel`,
  `PaperLib.TypeStructure.prefCodeTuple`, `PaperLib.TypeStructure.penultApp`,
  `PaperLib.TypeStructure.ecfAppArgs`: iterated application on argument tuples.
- `PaperLib.TypeStructure.canonAssoc`: canonical type-$1$ associate for coded functions
  $M_0 \to M_0$.

## Main results

- `PaperLib.TypeStructure.appRep_arrow_apply`, `PaperLib.TypeStructure.isCodedFun_const`,
  `PaperLib.TypeStructure.isCodedFun_appRep`: codedness preservation for constant streams and
  partial arrow application.
- `PaperLib.TypeStructure.AssocRel.symm`, `PaperLib.TypeStructure.AssocRel.trans`,
  `PaperLib.TypeStructure.AssocRel.appRep`: PER laws and application congruence for `AssocRel`.
- `PaperLib.TypeStructure.ecf_natCarrier`, `PaperLib.TypeStructure.ecf_ofNat`,
  `PaperLib.TypeStructure.ecf_toNat_mk`, `PaperLib.TypeStructure.ecf_app_mk`,
  `PaperLib.TypeStructure.ecf_evalNat1_mk`: evaluation API for `ecf`.
- `PaperLib.TypeStructure.appArgs_eq_evalAssocBase`, `PaperLib.TypeStructure.penultApp_packCall`,
  `PaperLib.TypeStructure.assocRel_of_penultApp`, `PaperLib.TypeStructure.ecfAppArgs_mk`,
  `PaperLib.TypeStructure.ecf_ext_appArgs`: penultimate evaluation and multi-argument
  extensionality.
- `PaperLib.TypeStructure.isCodedFun_canonAssoc`, `PaperLib.TypeStructure.assocRel_canonAssoc`,
  `PaperLib.TypeStructure.ecf_evalNat1_canonAssoc`,
  `PaperLib.TypeStructure.isCodedFun_evalAssocBase_const`, `PaperLib.TypeStructure.ecf_omegaModel`,
  `PaperLib.TypeStructure.ecf_modelsQFIA`: canonical type-$1$ embedding, exact $\omega$-model
  projection $\mathcal{S}$, and quantifier-free induction $\mathsf{QF\text{-}IA}$.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, Ch. 3 & Ch. 10,
  doi:10.1007/978-3-540-77533-1, ISBN 978-3-540-77532-4.
* U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*,
  Lecture Notes in Logic 21, Assoc. Symbol. Logic, 2005, pp. 281–295.
* D. Normann, *Recursion on the Countable Functionals*, Lecture Notes in Mathematics 811,
  Springer-Verlag, 1980, doi:10.1007/bfb0098600.

## Tags

reverse mathematics, continuous associates, finite type structure, higher-order arithmetic
-/

public section

open TypeStructure
open ExpArith

namespace PaperLib.TypeStructure

open scoped SimpleType
open PaperLib.ExpArith hiding mem_funGraph_mPair_iff

section AssociateRepresentation

variable {M₀ : Type}

/-- Raw associate representation of objects of simple type $\sigma$ over $M_0$: ground elements
at `base`, and raw functions `M₀ → M₀` at arrow types. -/
@[expose] def ObjRep (M₀ : Type) : SimpleType → Type
  | .base => M₀
  | _ ⇒ _ => M₀ → M₀

@[simp, grind =] theorem objRep_base : ObjRep M₀ .base = M₀ := rfl

@[simp, grind =] theorem objRep_arrow (σ τ : SimpleType) :
    ObjRep M₀ (σ ⇒ τ) = (M₀ → M₀) := rfl

/-- Uniform function-stream view of an `ObjRep` object: constant stream at `base`, identity at
arrow types. -/
@[expose] def streamRep : {σ : SimpleType} → ObjRep M₀ σ → (M₀ → M₀)
  | .base, x => fun _ ↦ x
  | _ ⇒ _, α => α

@[simp, grind =] theorem streamRep_base (x : M₀) : streamRep (σ := .base) x = fun _ ↦ x := rfl

@[simp, grind =] theorem streamRep_arrow {σ τ : SimpleType} (α : ObjRep M₀ (σ ⇒ τ)) :
    streamRep (σ := σ ⇒ τ) α = α := rfl

variable [ExpArith M₀]

private theorem lt_one_iff_eq_zero {x : M₀} : x < 1 ↔ x = 0 :=
  ⟨fun hx ↦ le_antisymm (lt_add_one_iff.mp (by rwa [zero_add])) zero_le, fun h ↦ h ▸ zero_lt_one⟩

private theorem add_one_le_one_eq {x : M₀} (hx : 0 < x) : subM x 1 + 1 = x :=
  subM_add_cancel (by simpa using add_one_le_iff.mpr hx)

/-- An associate $\alpha$ attains a unique positive shifted value on prefixes of $x$. -/
@[expose] def HasUniqueAssocVal (α x : M₀ → M₀) : Prop :=
  (∃ L : M₀, 0 < α (packCall L ![prefCode x L])) ∧
    ∀ L₁ L₂ : M₀, 0 < α (packCall L₁ ![prefCode x L₁]) →
      0 < α (packCall L₂ ![prefCode x L₂]) →
      α (packCall L₁ ![prefCode x L₁]) = α (packCall L₂ ![prefCode x L₂])

theorem hasUniqueAssocVal_def (α x : M₀ → M₀) : HasUniqueAssocVal α x =
    ((∃ L : M₀, 0 < α (packCall L ![prefCode x L])) ∧
      ∀ L₁ L₂ : M₀, 0 < α (packCall L₁ ![prefCode x L₁]) →
        0 < α (packCall L₂ ![prefCode x L₂]) →
        α (packCall L₁ ![prefCode x L₁]) = α (packCall L₂ ![prefCode x L₂])) := rfl

theorem hasUniqueAssocVal_iff {α x : M₀ → M₀} : HasUniqueAssocVal α x ↔
    (∃ L : M₀, 0 < α (packCall L ![prefCode x L])) ∧
      ∀ L₁ L₂ : M₀, 0 < α (packCall L₁ ![prefCode x L₁]) →
        0 < α (packCall L₂ ![prefCode x L₂]) →
        α (packCall L₁ ![prefCode x L₁]) = α (packCall L₂ ![prefCode x L₂]) := Iff.rfl

/-- Base-type evaluation of an associate $\alpha$ on a stream $x$, returning $v - 1$ at any
query yielding a positive value $v > 0$, or $0$ otherwise. -/
@[expose] noncomputable def evalAssocBase (α x : M₀ → M₀) : M₀ := by
  classical
  exact (if h : ∃ L : M₀, 0 < α (packCall L ![prefCode x L]) then
    subM (α (packCall (Classical.choose h) ![prefCode x (Classical.choose h)])) 1 else 0)

theorem evalAssocBase_def (α x : M₀ → M₀) : evalAssocBase α x = (by
    classical
    exact (if h : ∃ L : M₀, 0 < α (packCall L ![prefCode x L]) then
      subM (α (packCall (Classical.choose h) ![prefCode x (Classical.choose h)])) 1 else 0)) := rfl

/-- When `HasUniqueAssocVal α x` holds, every positive query recovers `evalAssocBase α x + 1`. -/
theorem evalAssocBase_eq_of_pos {α x : M₀ → M₀} (hu : HasUniqueAssocVal α x) {L : M₀}
    (hL : 0 < α (packCall L ![prefCode x L])) :
    evalAssocBase α x + 1 = α (packCall L ![prefCode x L]) := by
  classical
  have hex : ∃ L' : M₀, 0 < α (packCall L' ![prefCode x L']) := ⟨L, hL⟩
  rw [evalAssocBase_def, dite_eq_left hex]
  have hL0 := Classical.choose_spec hex
  have heq := hu.2 (Classical.choose hex) L hL0 hL
  rw [heq]; exact add_one_le_one_eq hL

/-- Equivalent `subM` form of `evalAssocBase_eq_of_pos`. -/
theorem evalAssocBase_eq_subM {α x : M₀ → M₀} (hu : HasUniqueAssocVal α x) {L : M₀}
    (hL : 0 < α (packCall L ![prefCode x L])) :
    evalAssocBase α x = subM (α (packCall L ![prefCode x L])) 1 := by
  have h := evalAssocBase_eq_of_pos hu hL
  exact ((subM_eq_iff (by simpa using add_one_le_iff.mpr hL)).mpr (by rw [add_comm, h])).symm

/-- Raw associate application `appRep α x` at type $\tau$. -/
@[expose] noncomputable def appRep :
    {σ τ : SimpleType} → (M₀ → M₀) → ObjRep M₀ σ → ObjRep M₀ τ
  | _, .base, α, x => evalAssocBase (M₀ := M₀) α (streamRep x)
  | _, _ ⇒ _, α, x =>
      fun p ↦ α (mPair (mUnpair1 p) (mPair (prefCode (streamRep x) (mUnpair1 p)) (mUnpair2 p)))

theorem appRep_base {σ : SimpleType} (α : M₀ → M₀) (x : ObjRep M₀ σ) :
    appRep (τ := .base) α x = evalAssocBase α (streamRep x) := rfl

theorem appRep_arrow {σ τ₁ τ₂ : SimpleType} (α : M₀ → M₀) (x : ObjRep M₀ σ) (p : M₀) :
    appRep (τ := τ₁ ⇒ τ₂) α x p =
      α (mPair (mUnpair1 p) (mPair (prefCode (streamRep x) (mUnpair1 p)) (mUnpair2 p))) := rfl

/-- Application of `appRep` at an arrow codomain prepends the prefix code of `streamRep x`. -/
theorem appRep_arrow_apply {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {σ τ₁ τ₂ : SimpleType} (α : M₀ → M₀) (x : ObjRep M₀ σ) {r : ℕ} (L : M₀)
    (us : Fin r → M₀) :
    appRep (τ := τ₁ ⇒ τ₂) α x (packCall L us) =
      α (packCall L (Fin.cons (prefCode (streamRep x) L) us)) := by
  rw [appRep_arrow, packCall_def, mUnpair1_mPair hI0, mUnpair2_mPair hI0, ← tupleCode_cons,
    ← packCall_def]

/-- Every constant function `fun _ : M₀ ↦ c` is coded in `𝒮` under $\mathsf{RCA}_0^*$. -/
theorem isCodedFun_const {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0Star M₀ 𝒮) (c : M₀) :
    IsCodedFun M₀ 𝒮 (fun _ : M₀ ↦ c) := by
  let φ : L2Formula 3 0 := .eq (.var 0) (.var 2)
  refine hRCA.isCodedFun_of_isSigma0 φ (.eq _ _) ![c] Fin.elim0 (fun j ↦ Fin.elim0 j)
    (fun _ ↦ c) fun x y ↦ ?_
  have hv : Fin.snoc (Fin.snoc ![c] x) y = ![c, x, y] := by ext i; fin_cases i <;> rfl
  simp only [φ, hv, L2Formula.holds_eq, L2Term.eval_var, Matrix.cons_val_zero]
  rfl

/-- A Cantor pair `mPair x y` belongs to `funGraph f` if and only if `f x = y`. -/
theorem mem_funGraph_mPair_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (f : M₀ → M₀) (x y : M₀) : mPair x y ∈ funGraph f ↔ f x = y :=
  ⟨fun ⟨_, hx'⟩ ↦ let ⟨hx, hy⟩ := mPair_injective hI0 hx'; hx ▸ hy.symm, fun h ↦ ⟨x, by rw [h]⟩⟩

/-- $\Sigma^0_0$ formula expressing `IsPrefCode (fun _ ↦ ta.eval v) (tL.eval v) (tu.eval v)`. -/
@[expose] def isConstPrefCodeFormula {m k : ℕ} (ta tL tu : L2Term m) : L2Formula m k :=
  let tK : L2Term (m + 2) := .var (Fin.last m).castSucc
  let tc : L2Term (m + 2) := .var (Fin.last (m + 1))
  let hSeq := L2Formula.bdAllLt tL.lift.lift
    (seqAtEqFormula tK.lift tc.lift (.var (Fin.last (m + 2))) ta.lift.lift.lift)
  let hMin := L2Formula.bdAllLt tK (.not (L2Formula.bdAllLt tL.lift.lift.lift
    (.lt ta.lift.lift.lift.lift (.exp2 (.var (Fin.last (m + 2)).castSucc)))))
  L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (.and (mPairEqFormula tK tc tu.lift.lift)
    (.and (.lt tc (.exp2 (.mul tK tL.lift.lift))) (.and hSeq hMin))))

theorem isConstPrefCodeFormula_def {m k : ℕ} (ta tL tu : L2Term m) :
    isConstPrefCodeFormula (k := k) ta tL tu =
      let tK : L2Term (m + 2) := .var (Fin.last m).castSucc
      let tc : L2Term (m + 2) := .var (Fin.last (m + 1))
      let hSeq := L2Formula.bdAllLt tL.lift.lift
        (seqAtEqFormula tK.lift tc.lift (.var (Fin.last (m + 2))) ta.lift.lift.lift)
      let hMin := L2Formula.bdAllLt tK (.not (L2Formula.bdAllLt tL.lift.lift.lift
        (.lt ta.lift.lift.lift.lift (.exp2 (.var (Fin.last (m + 2)).castSucc)))))
      L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (.and (mPairEqFormula tK tc tu.lift.lift)
        (.and (.lt tc (.exp2 (.mul tK tL.lift.lift))) (.and hSeq hMin)))) := rfl

/-- `isConstPrefCodeFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_isConstPrefCodeFormula {m k : ℕ} (ta tL tu : L2Term m) :
    (isConstPrefCodeFormula (k := k) ta tL tu).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (.and (.lt _ _)
    (.and (.bdAllLt _ (isSigma0_seqAtEqFormula _ _ _ _))
      (.bdAllLt _ (.not (.bdAllLt _ (.lt _ _))))))))

/-- Semantic characterization of `isConstPrefCodeFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_isConstPrefCodeFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (ta tL tu : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (isConstPrefCodeFormula ta tL tu).Holds v S ↔
      IsPrefCode (fun _ ↦ ta.eval v) (tL.eval v) (tu.eval v) := by
  simp only [isConstPrefCodeFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    holds_seqAtEqFormula_iff hI0, L2Formula.holds_not, L2Term.eval_var, L2Term.eval_exp2,
    L2Term.eval_mul, L2Term.eval_lift, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, _, c, _, hmp, hc, hseq, hmin⟩
    have hK : mUnpair1 (tu.eval v) = K := by rw [← hmp, mUnpair1_mPair hI0]
    have hC : mUnpair2 (tu.eval v) = c := by rw [← hmp, mUnpair2_mPair hI0]
    refine ⟨hC ▸ hK ▸ hc, fun i hi ↦ by rw [hK, hC]; exact hseq i hi,
      fun K' hK' hall ↦ hmin K' (hK ▸ hK') hall⟩
  · intro h
    refine ⟨mUnpair1 _, (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 _),
      mUnpair2 _, (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _),
      mPair_mUnpair hI0 _, h.1, fun i hi ↦ h.2.1 i hi, fun K' hK' hall ↦ h.2.2 K' hK' hall⟩

/-- $\Sigma^0_0$ formula expressing `mUnpair1 (tp.eval v) = tx.eval v`. -/
@[expose] def mUnpair1EqFormula {m k : ℕ} (tp tx : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tp (mPairEqFormula tx.lift (.var (Fin.last m)) tp.lift)

theorem mUnpair1EqFormula_def {m k : ℕ} (tp tx : L2Term m) :
    mUnpair1EqFormula (k := k) tp tx =
      L2Formula.bdExLe tp (mPairEqFormula tx.lift (.var (Fin.last m)) tp.lift) := rfl

/-- `mUnpair1EqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_mUnpair1EqFormula {m k : ℕ} (tp tx : L2Term m) :
    (mUnpair1EqFormula (k := k) tp tx).IsSigma0 :=
  .bdExLe _ (isSigma0_mPairEqFormula _ _ _)

/-- Semantic characterization of `mUnpair1EqFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_mUnpair1EqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tp tx : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (mUnpair1EqFormula tp tx).Holds v S ↔ mUnpair1 (tp.eval v) = tx.eval v := by
  simp only [mUnpair1EqFormula, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  refine ⟨fun ⟨_, _, hmp⟩ ↦ by rw [← hmp, mUnpair1_mPair hI0], fun h ↦
    ⟨mUnpair2 (tp.eval v), le_mPair_right hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _), ?_⟩⟩
  rw [← h, mPair_mUnpair hI0]

/-- $\Sigma^0_0$ formula expressing `mUnpair2 (tp.eval v) = ty.eval v`. -/
@[expose] def mUnpair2EqFormula {m k : ℕ} (tp ty : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tp (mPairEqFormula (.var (Fin.last m)) ty.lift tp.lift)

theorem mUnpair2EqFormula_def {m k : ℕ} (tp ty : L2Term m) :
    mUnpair2EqFormula (k := k) tp ty =
      L2Formula.bdExLe tp (mPairEqFormula (.var (Fin.last m)) ty.lift tp.lift) := rfl

/-- `mUnpair2EqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_mUnpair2EqFormula {m k : ℕ} (tp ty : L2Term m) :
    (mUnpair2EqFormula (k := k) tp ty).IsSigma0 :=
  .bdExLe _ (isSigma0_mPairEqFormula _ _ _)

/-- Semantic characterization of `mUnpair2EqFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_mUnpair2EqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tp ty : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (mUnpair2EqFormula tp ty).Holds v S ↔ mUnpair2 (tp.eval v) = ty.eval v := by
  simp only [mUnpair2EqFormula, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  refine ⟨fun ⟨_, _, hmp⟩ ↦ by rw [← hmp, mUnpair2_mPair hI0], fun h ↦
    ⟨mUnpair1 (tp.eval v), le_mPair_left hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _), ?_⟩⟩
  rw [← h, mPair_mUnpair hI0]

/-- $\Sigma^0_0$ formula expressing `prefAt (tu.eval v) (ti.eval v) = tval.eval v`. -/
@[expose] def prefAtEqFormula {m k : ℕ} (tu ti tval : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (.and
    (mPairEqFormula (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))) tu.lift.lift)
    (seqAtEqFormula (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))
      ti.lift.lift tval.lift.lift)))

theorem prefAtEqFormula_def {m k : ℕ} (tu ti tval : L2Term m) :
    prefAtEqFormula (k := k) tu ti tval =
      L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (.and
        (mPairEqFormula (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))) tu.lift.lift)
        (seqAtEqFormula (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))
          ti.lift.lift tval.lift.lift))) := rfl

/-- `prefAtEqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_prefAtEqFormula {m k : ℕ} (tu ti tval : L2Term m) :
    (prefAtEqFormula (k := k) tu ti tval).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _)))

/-- Semantic characterization of `prefAtEqFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_prefAtEqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tu ti tval : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (prefAtEqFormula tu ti tval).Holds v S ↔ prefAt (tu.eval v) (ti.eval v) = tval.eval v := by
  simp only [prefAtEqFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_seqAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, _, c, _, hmp, hseq⟩
    rw [prefAt_def, show mUnpair1 (tu.eval v) = K by rw [← hmp, mUnpair1_mPair hI0],
      show mUnpair2 (tu.eval v) = c by rw [← hmp, mUnpair2_mPair hI0], hseq]
  · intro h
    exact ⟨mUnpair1 _, le_mPair_left hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _),
      mUnpair2 _, le_mPair_right hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _),
      mPair_mUnpair hI0 _, h⟩

/-- Partial application `appRep α x` at an arrow codomain preserves `IsCodedFun`. -/
theorem isCodedFun_appRep {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {σ τ₁ τ₂ : SimpleType} {α : M₀ → M₀} {x : ObjRep M₀ σ}
    (hα : IsCodedFun M₀ 𝒮 α) (hx : IsCodedFun M₀ 𝒮 (streamRep x)) :
    IsCodedFun M₀ 𝒮 (appRep (τ := τ₁ ⇒ τ₂) α x) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hpx := isCodedFun_prefCode hRCA hx
  let tp : L2Term 2 := .var 0
  let tw : L2Term 2 := .var 1
  let tL : L2Term 6 := .var (Fin.last 2).castSucc.castSucc.castSucc
  let tts : L2Term 6 := .var (Fin.last 3).castSucc.castSucc
  let tu : L2Term 6 := .var (Fin.last 4).castSucc
  let tr : L2Term 6 := .var (Fin.last 5)
  let ψ₁ : L2Formula 2 2 :=
    L2Formula.bdExLe tp (L2Formula.bdExLe tp.lift
      (L2Formula.bdExLe tw.lift.lift (L2Formula.bdExLe tw.lift.lift.lift
        (.and (mPairEqFormula tL tts tp.lift.lift.lift.lift)
          (.and (mPairMemFormula 1 tL tu)
            (.and (mPairEqFormula tu tts tr)
              (mPairEqFormula tL tr tw.lift.lift.lift.lift)))))))
  let ψ₂ : L2Formula 3 2 := mPairMemFormula 0 (.var (Fin.last 1).castSucc) (.var (Fin.last 2))
  have hψ₁ : ψ₁.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
      (.and (isSigma0_mPairMemFormula _ _ _) (.and (isSigma0_mPairEqFormula _ _ _)
        (isSigma0_mPairEqFormula _ _ _)))))))
  have hψ₂ : ψ₂.IsSigma0 := isSigma0_mPairMemFormula _ _ _
  let S : Fin 2 → Set M₀ := ![funGraph α, funGraph (prefCode (streamRep x))]
  have hS : ∀ j, S j ∈ 𝒮 := fun j ↦ by fin_cases j <;> assumption
  have hψ₁_iff : ∀ p w : M₀, ψ₁.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) w) S ↔
      w = mPair (mUnpair1 p) (mPair (prefCode (streamRep x) (mUnpair1 p)) (mUnpair2 p)) := by
    intro p w
    have hv0 : Fin.snoc (Fin.snoc Fin.elim0 p) w = ![p, w] := by ext i; fin_cases i <;> rfl
    simp only [ψ₁, tp, tw, tL, tts, tu, tr, hv0, L2Formula.holds_bdExLe, L2Formula.holds_and,
      holds_mPairEqFormula_iff hI0, holds_mPairMemFormula_iff hI0, L2Term.eval_lift,
      L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      S, mem_funGraph_mPair_iff hI0]
    constructor
    · rintro ⟨L, _, ts, _, u, _, r, _, hmp, hu, hr, hw⟩
      have hL : L = mUnpair1 p := by rw [← hmp, mUnpair1_mPair hI0]
      have hts : ts = mUnpair2 p := by rw [← hmp, mUnpair2_mPair hI0]
      rw [← hw, ← hr, ← hu, hL, hts]
    · intro hw
      let L := mUnpair1 p; let ts := mUnpair2 p
      let u := prefCode (streamRep x) L; let r := mPair u ts
      refine ⟨L, le_mPair_left hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 p), ts,
        le_mPair_right hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 p), u,
        (le_mPair_left hI0 u ts).trans (le_mPair_right hI0 L r |>.trans_eq hw.symm), r,
        le_mPair_right hI0 L r |>.trans_eq hw.symm, mPair_mUnpair hI0 p, rfl, rfl, hw.symm⟩
  refine isCodedFun_sigma0_witnessed hRCA.1 ψ₁ hψ₁ ψ₂ hψ₂ Fin.elim0 S hS
    (appRep (τ := τ₁ ⇒ τ₂) α x)
    (fun p ↦ ⟨_, (hψ₁_iff p _).mpr rfl⟩) fun p w y hw1 ↦ ?_
  have hw := (hψ₁_iff p w).mp hw1
  simp only [ψ₂, holds_mPairMemFormula_iff hI0, L2Term.eval_var, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, S, mem_funGraph_mPair_iff hI0, appRep_arrow, hw]

end AssociateRepresentation

section AssociatePERAndStructure

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

/-- Kohlenbach's extensional partial equivalence relation `AssocRel` on `ObjRep M₀ σ`. -/
@[expose] def AssocRel (hRCA : ModelsRCA0 M₀ 𝒮) :
    (σ : SimpleType) → ObjRep M₀ σ → ObjRep M₀ σ → Prop
  | .base, a, b => a = b
  | σ ⇒ .base, α₁, α₂ =>
      IsCodedFun M₀ 𝒮 α₁ ∧ IsCodedFun M₀ 𝒮 α₂ ∧
      ∀ x₁ x₂ : ObjRep M₀ σ, AssocRel hRCA σ x₁ x₂ →
        HasUniqueAssocVal α₁ (streamRep x₁) ∧ HasUniqueAssocVal α₂ (streamRep x₂) ∧
        evalAssocBase α₁ (streamRep x₁) = evalAssocBase α₂ (streamRep x₂)
  | σ ⇒ (τ₁ ⇒ τ₂), α₁, α₂ =>
      IsCodedFun M₀ 𝒮 α₁ ∧ IsCodedFun M₀ 𝒮 α₂ ∧
      ∀ x₁ x₂ : ObjRep M₀ σ, AssocRel hRCA σ x₁ x₂ →
        AssocRel hRCA (τ₁ ⇒ τ₂) (appRep α₁ x₁) (appRep α₂ x₂)

theorem assocRel_base_iff (hRCA : ModelsRCA0 M₀ 𝒮) {a b : M₀} :
    AssocRel hRCA .base a b ↔ a = b := Iff.rfl

theorem assocRel_arrow_base_iff (hRCA : ModelsRCA0 M₀ 𝒮) {σ : SimpleType} {α₁ α₂ : M₀ → M₀} :
    AssocRel hRCA (σ ⇒ .base) α₁ α₂ ↔
      IsCodedFun M₀ 𝒮 α₁ ∧ IsCodedFun M₀ 𝒮 α₂ ∧
      ∀ x₁ x₂ : ObjRep M₀ σ, AssocRel hRCA σ x₁ x₂ →
        HasUniqueAssocVal α₁ (streamRep x₁) ∧ HasUniqueAssocVal α₂ (streamRep x₂) ∧
        evalAssocBase α₁ (streamRep x₁) = evalAssocBase α₂ (streamRep x₂) := Iff.rfl

theorem assocRel_arrow_arrow_iff (hRCA : ModelsRCA0 M₀ 𝒮) {σ τ₁ τ₂ : SimpleType}
    {α₁ α₂ : M₀ → M₀} :
    AssocRel hRCA (σ ⇒ τ₁ ⇒ τ₂) α₁ α₂ ↔
      IsCodedFun M₀ 𝒮 α₁ ∧ IsCodedFun M₀ 𝒮 α₂ ∧
      ∀ x₁ x₂ : ObjRep M₀ σ, AssocRel hRCA σ x₁ x₂ →
        AssocRel hRCA (τ₁ ⇒ τ₂) (appRep α₁ x₁) (appRep α₂ x₂) := Iff.rfl

theorem AssocRel.isCodedFun {hRCA : ModelsRCA0 M₀ 𝒮} {σ τ : SimpleType} {α₁ α₂ : M₀ → M₀}
    (h : AssocRel hRCA (σ ⇒ τ) α₁ α₂) : IsCodedFun M₀ 𝒮 α₁ ∧ IsCodedFun M₀ 𝒮 α₂ := by
  cases τ with
  | base => exact ⟨h.1, h.2.1⟩
  | arrow τ₁ τ₂ => exact ⟨h.1, h.2.1⟩

theorem AssocRel.isCodedFun_stream {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {x₁ x₂ : ObjRep M₀ σ},
      AssocRel hRCA σ x₁ x₂ → IsCodedFun M₀ 𝒮 (streamRep x₁)
  | .base, x₁, _, _ => isCodedFun_const hRCA.1 x₁
  | _ ⇒ _, _, _, h => h.isCodedFun.1

theorem AssocRel.symm {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {x₁ x₂ : ObjRep M₀ σ}, AssocRel hRCA σ x₁ x₂ → AssocRel hRCA σ x₂ x₁
  | .base, _, _, h => Eq.symm h
  | _ ⇒ .base, _, _, ⟨h1, h2, hall⟩ => ⟨h2, h1, fun x₁ x₂ hx ↦
      let ⟨u1, u2, heq⟩ := hall x₂ x₁ (AssocRel.symm hx)
      ⟨u2, u1, heq.symm⟩⟩
  | _ ⇒ (_ ⇒ _), _, _, ⟨h1, h2, hall⟩ =>
      ⟨h2, h1, fun x₁ x₂ hx ↦ AssocRel.symm (hall x₂ x₁ (AssocRel.symm hx))⟩

theorem AssocRel.trans {hRCA : ModelsRCA0 M₀ 𝒮} {σ : SimpleType} {x₁ x₂ x₃ : ObjRep M₀ σ}
    (h₁₂ : AssocRel hRCA σ x₁ x₂) (h₂₃ : AssocRel hRCA σ x₂ x₃) : AssocRel hRCA σ x₁ x₃ :=
  match σ, x₁, x₂, x₃, h₁₂, h₂₃ with
  | .base, _, _, _, h₁₂, h₂₃ => Eq.trans h₁₂ h₂₃
  | σ ⇒ .base, _, _, _, ⟨h1, _, hall12⟩, ⟨_, h3, hall23⟩ => ⟨h1, h3, fun x₁ x₃ hx ↦ by
      have hx₁₁ : AssocRel hRCA σ x₁ x₁ := AssocRel.trans hx (AssocRel.symm hx)
      obtain ⟨u1, _, heq12⟩ := hall12 x₁ x₁ hx₁₁
      obtain ⟨_, u3, heq23⟩ := hall23 x₁ x₃ hx
      exact ⟨u1, u3, heq12.trans heq23⟩⟩
  | σ ⇒ (τ₁ ⇒ τ₂), _, _, _, ⟨h1, _, hall12⟩, ⟨_, h3, hall23⟩ => ⟨h1, h3, fun x₁ x₃ hx ↦ by
      have hx₁₁ : AssocRel hRCA σ x₁ x₁ := AssocRel.trans hx (AssocRel.symm hx)
      exact AssocRel.trans (hall12 x₁ x₁ hx₁₁) (hall23 x₁ x₃ hx)⟩
termination_by σ

theorem AssocRel.appRep {hRCA : ModelsRCA0 M₀ 𝒮} {σ τ : SimpleType}
    {α₁ α₂ : ObjRep M₀ (σ ⇒ τ)} {x₁ x₂ : ObjRep M₀ σ}
    (hα : AssocRel hRCA (σ ⇒ τ) α₁ α₂) (hx : AssocRel hRCA σ x₁ x₂) :
    AssocRel hRCA τ (PaperLib.TypeStructure.appRep α₁ x₁)
      (PaperLib.TypeStructure.appRep α₂ x₂) := by
  cases τ with
  | base =>
    dsimp only [PaperLib.TypeStructure.appRep]
    exact (hα.2.2 x₁ x₂ hx).2.2
  | arrow τ₁ τ₂ => exact hα.2.2 x₁ x₂ hx

/-- Partial equivalence relation setoid on self-related associates at type $\sigma$. -/
@[expose] def ecfSetoid (hRCA : ModelsRCA0 M₀ 𝒮) (σ : SimpleType) :
    Setoid {x : ObjRep M₀ σ // AssocRel hRCA σ x x} where
  r x y := AssocRel hRCA σ x.val y.val
  iseqv := ⟨fun x ↦ x.property, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Kohlenbach's continuous associate model $\mathsf{ECF}(\mathcal{S})$ as a `TypeStructure`. -/
@[expose] noncomputable def ecf (hRCA : ModelsRCA0 M₀ 𝒮) : TypeStructure where
  natCarrier := M₀
  expArith := inferInstance
  carrier σ := Quotient (ecfSetoid hRCA σ)
  natEquiv :=
    { toFun := Quotient.lift (fun x ↦ x.val) (fun _ _ h ↦ h)
      invFun := fun a ↦ ⟦⟨a, rfl⟩⟧
      left_inv := fun x ↦ by induction x using Quotient.ind; rfl
      right_inv := fun _ ↦ rfl }
  app {σ τ} := Quotient.lift₂
    (fun α x ↦ ⟦⟨appRep α.val x.val, α.property.appRep x.property⟩⟧)
    (fun _ _ _ _ hα hx ↦ Quotient.sound (AssocRel.appRep hα hx))
  app_injective {σ τ} f₁ f₂ happ := by
    induction f₁ using Quotient.ind with
    | _ α₁ =>
      induction f₂ using Quotient.ind with
      | _ α₂ =>
        apply Quotient.sound
        have hpt : ∀ x : ObjRep M₀ σ, AssocRel hRCA σ x x →
            AssocRel hRCA τ (appRep α₁.val x) (appRep α₂.val x) := fun x hx ↦
          Quotient.exact (congrFun happ ⟦⟨x, hx⟩⟧)
        cases τ with
        | base =>
          refine ⟨α₁.property.isCodedFun.1, α₂.property.isCodedFun.1, fun x₁ x₂ hx ↦ ?_⟩
          have hx₁ : AssocRel hRCA σ x₁ x₁ := hx.trans hx.symm
          have hx₂ : AssocRel hRCA σ x₂ x₂ := hx.symm.trans hx
          obtain ⟨u₁, _, _⟩ := α₁.property.2.2 x₁ x₁ hx₁
          obtain ⟨u₂, _, _⟩ := α₂.property.2.2 x₂ x₂ hx₂
          have heq1 : evalAssocBase α₁.val (streamRep x₁) =
              evalAssocBase α₂.val (streamRep x₁) := by
            have h := hpt x₁ hx₁; dsimp only [appRep] at h; exact h
          have heq2 : evalAssocBase α₂.val (streamRep x₁) = evalAssocBase α₂.val (streamRep x₂) :=
            (α₂.property.2.2 x₁ x₂ hx).2.2
          exact ⟨u₁, u₂, heq1.trans heq2⟩
        | arrow τ₁ τ₂ =>
          refine ⟨α₁.property.isCodedFun.1, α₂.property.isCodedFun.1, fun x₁ x₂ hx ↦ ?_⟩
          have hx₁ : AssocRel hRCA σ x₁ x₁ := hx.trans hx.symm
          exact (hpt x₁ hx₁).trans (α₂.property.appRep hx)

@[simp, grind =] theorem ecf_natCarrier (hRCA : ModelsRCA0 M₀ 𝒮) :
    (ecf hRCA).natCarrier = M₀ := rfl

@[simp, grind =] theorem ecf_carrier (hRCA : ModelsRCA0 M₀ 𝒮) (σ : SimpleType) :
    (ecf hRCA).carrier σ = Quotient (ecfSetoid hRCA σ) := rfl

@[simp, grind =] theorem ecf_ofNat (hRCA : ModelsRCA0 M₀ 𝒮) (n : M₀) :
    (ecf hRCA).ofNat n = ⟦⟨n, rfl⟩⟧ := rfl

@[simp, grind =] theorem ecf_toNat_mk (hRCA : ModelsRCA0 M₀ 𝒮) (n : M₀)
    (hn : AssocRel hRCA .base n n) : (ecf hRCA).toNat ⟦⟨n, hn⟩⟧ = n := rfl

@[simp, grind =] theorem ecf_app_mk (hRCA : ModelsRCA0 M₀ 𝒮) {σ τ : SimpleType}
    (α : ObjRep M₀ (σ ⇒ τ)) (hα : AssocRel hRCA (σ ⇒ τ) α α)
    (x : ObjRep M₀ σ) (hx : AssocRel hRCA σ x x) :
    (ecf hRCA).app ⟦⟨α, hα⟩⟧ ⟦⟨x, hx⟩⟧ = ⟦⟨appRep α x, hα.appRep hx⟩⟧ := rfl

@[simp, grind =] theorem ecf_evalNat1_mk (hRCA : ModelsRCA0 M₀ 𝒮)
    (α : M₀ → M₀) (hα : AssocRel hRCA (.base ⇒ .base) α α) (x : M₀) :
    (ecf hRCA).evalNat1 ⟦⟨α, hα⟩⟧ x = evalAssocBase α (fun _ ↦ x) :=
  (evalNat1_def (ecf hRCA) ⟦⟨(α : ObjRep M₀ (.base ⇒ .base)), hα⟩⟧ x).trans
    (congrArg (ecf hRCA).toNat (ecf_app_mk hRCA (σ := .base) (τ := .base) α hα x rfl))

@[simp, grind =] theorem ecf_evalApp2_mk (hRCA : ModelsRCA0 M₀ 𝒮)
    (Γ : M₀ → M₀) (hΓ : AssocRel hRCA ((.base ⇒ .base) ⇒ .base) Γ Γ)
    (f : M₀ → M₀) (hf : AssocRel hRCA (.base ⇒ .base) f f) :
    (ecf hRCA).evalApp2 ⟦⟨Γ, hΓ⟩⟧ ⟦⟨f, hf⟩⟧ = evalAssocBase Γ f :=
  (evalApp2_def (ecf hRCA) ⟦⟨(Γ : ObjRep M₀ ((.base ⇒ .base) ⇒ .base)), hΓ⟩⟧
      ⟦⟨(f : ObjRep M₀ (.base ⇒ .base)), hf⟩⟧).trans
    (congrArg (ecf hRCA).toNat (ecf_app_mk hRCA (σ := .base ⇒ .base) (τ := .base) Γ hΓ f hf))

@[simp, grind =] theorem ecf_evalApp2Fun_mk (hRCA : ModelsRCA0 M₀ 𝒮)
    (Y : M₀ → M₀) (hY : AssocRel hRCA ((.base ⇒ .base) ⇒ .base ⇒ .base) Y Y)
    (f : M₀ → M₀) (hf : AssocRel hRCA (.base ⇒ .base) f f) :
    (ecf hRCA).evalApp2Fun ⟦⟨Y, hY⟩⟧ ⟦⟨f, hf⟩⟧ =
      ⟦⟨appRep (σ := .base ⇒ .base) Y f, hY.appRep hf⟩⟧ := rfl

end AssociatePERAndStructure

section IteratedApplication

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

/-- Arrow arity of a simple type $\sigma$, counting top-level argument slots before `.base`. -/
@[expose] def arity : SimpleType → ℕ
  | .base => 0
  | _ ⇒ τ => arity τ + 1

@[simp, grind =] theorem arity_base : arity .base = 0 := rfl

@[simp, grind =] theorem arity_arrow (σ τ : SimpleType) : arity (σ ⇒ τ) = arity τ + 1 := rfl

/-- Heterogeneous tuple of `ObjRep M₀` arguments consuming all arrow slots of $\sigma$ down to
`.base`. -/
@[expose] def ArgTuple (M₀ : Type) : SimpleType → Type
  | .base => PUnit
  | σ ⇒ τ => ObjRep M₀ σ × ArgTuple M₀ τ

/-- Iterated `appRep` over an `ArgTuple M₀ σ`, returning the ground `M₀` value. -/
@[expose] noncomputable def appArgs : {σ : SimpleType} → ObjRep M₀ σ → ArgTuple M₀ σ → M₀
  | .base, a, _ => a
  | _ ⇒ _, f, (x, xs) => appArgs (appRep f x) xs

/-- Pointwise `AssocRel` relation lifted to `ArgTuple M₀ σ`. -/
@[expose] def ArgRel (hRCA : ModelsRCA0 M₀ 𝒮) :
    {σ : SimpleType} → ArgTuple M₀ σ → ArgTuple M₀ σ → Prop
  | .base, _, _ => True
  | σ ⇒ _, (x₁, xs₁), (x₂, xs₂) => AssocRel hRCA σ x₁ x₂ ∧ ArgRel hRCA xs₁ xs₂

theorem ArgRel.symm {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {xs₁ xs₂ : ArgTuple M₀ σ}, ArgRel hRCA xs₁ xs₂ → ArgRel hRCA xs₂ xs₁
  | .base, _, _, _ => trivial
  | _ ⇒ _, (_, _), (_, _), ⟨h₁, h₂⟩ => ⟨h₁.symm, ArgRel.symm h₂⟩

theorem ArgRel.trans {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {xs₁ xs₂ xs₃ : ArgTuple M₀ σ},
      ArgRel hRCA xs₁ xs₂ → ArgRel hRCA xs₂ xs₃ → ArgRel hRCA xs₁ xs₃
  | .base, _, _, _, _, _ => trivial
  | _ ⇒ _, (_, _), (_, _), (_, _), ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩ => ⟨h₁.trans h₁', ArgRel.trans h₂ h₂'⟩

/-- Tuple of length-`L` prefix codes of the stream views of an `ArgTuple`. -/
@[expose] noncomputable def prefCodeTuple :
    {σ : SimpleType} → ArgTuple M₀ σ → M₀ → Fin (arity σ) → M₀
  | .base, _, _ => Fin.elim0
  | _ ⇒ _, (x, xs), L => Fin.cons (prefCode (streamRep x) L) (prefCodeTuple xs L)

/-- Penultimate `(assoc, lastStream)` pair obtained just before the final `.base` evaluation of
`appArgs`. -/
@[expose] noncomputable def penultApp :
    {σ τ : SimpleType} → ObjRep M₀ (σ ⇒ τ) → ArgTuple M₀ (σ ⇒ τ) → (M₀ → M₀) × (M₀ → M₀)
  | _, .base, f, (x, _) => (f, streamRep x)
  | _, _ ⇒ _, f, (x, xs) => penultApp (appRep f x) xs

theorem appArgs_eq_evalAssocBase :
    ∀ {σ τ : SimpleType} (f : ObjRep M₀ (σ ⇒ τ)) (xs : ArgTuple M₀ (σ ⇒ τ)),
      appArgs f xs = evalAssocBase (penultApp f xs).1 (penultApp f xs).2
  | _, .base, _, (_, _) => rfl
  | _, _ ⇒ _, f, (x, xs) => appArgs_eq_evalAssocBase (appRep f x) xs

theorem penultApp_packCall (hI0 : ModelsISigma 0 M₀ 𝒮) :
    ∀ {σ τ : SimpleType} (f : ObjRep M₀ (σ ⇒ τ)) (xs : ArgTuple M₀ (σ ⇒ τ)) (L : M₀),
      (penultApp f xs).1 (packCall L ![prefCode (penultApp f xs).2 L]) =
        f (packCall L (prefCodeTuple xs L))
  | _, .base, f, (x, xs), L => by
    rcases xs with ⟨⟩
    have htu : Fin.cons (prefCode (streamRep x) L) Fin.elim0 =
        ![prefCode (streamRep x) L] := by ext i; fin_cases i; rfl
    exact congrArg (f : M₀ → M₀) (congrArg (packCall L) htu.symm)
  | _, _ ⇒ _, f, (x, xs), L => by
    dsimp only [penultApp, prefCodeTuple]
    exact (penultApp_packCall hI0 (appRep f x) xs L).trans
      (appRep_arrow_apply hI0 f x L (prefCodeTuple xs L))

theorem penultApp_isCodedFun_snd (hRCA : ModelsRCA0 M₀ 𝒮) :
    ∀ {σ τ : SimpleType} (f : ObjRep M₀ (σ ⇒ τ)) {xs : ArgTuple M₀ (σ ⇒ τ)},
      ArgRel hRCA xs xs → IsCodedFun M₀ 𝒮 (penultApp f xs).2
  | _, .base, _, (_, _), ⟨hx, _⟩ => hx.isCodedFun_stream
  | _, _ ⇒ _, f, (_, _), ⟨_, hxs⟩ => penultApp_isCodedFun_snd hRCA (appRep f _) hxs

/-- Characterization of `AssocRel` at arbitrary arrow types via penultimate evaluations over
`ArgTuple`s. -/
theorem assocRel_of_penultApp {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ τ : SimpleType} {f₁ f₂ : ObjRep M₀ (σ ⇒ τ)},
      IsCodedFun M₀ 𝒮 f₁ → IsCodedFun M₀ 𝒮 f₂ →
      (∀ xs₁ xs₂ : ArgTuple M₀ (σ ⇒ τ), ArgRel hRCA xs₁ xs₂ →
        HasUniqueAssocVal (penultApp f₁ xs₁).1 (penultApp f₁ xs₁).2 ∧
        HasUniqueAssocVal (penultApp f₂ xs₂).1 (penultApp f₂ xs₂).2 ∧
        evalAssocBase (penultApp f₁ xs₁).1 (penultApp f₁ xs₁).2 =
          evalAssocBase (penultApp f₂ xs₂).1 (penultApp f₂ xs₂).2) →
      AssocRel hRCA (σ ⇒ τ) f₁ f₂
  | _, .base, _, _, hf₁, hf₂, hall => ⟨hf₁, hf₂, fun x₁ x₂ hx ↦
      hall (x₁, PUnit.unit) (x₂, PUnit.unit) ⟨hx, trivial⟩⟩
  | _, _ ⇒ _, _, _, hf₁, hf₂, hall => ⟨hf₁, hf₂, fun x₁ x₂ hx ↦
      assocRel_of_penultApp
        (isCodedFun_appRep hRCA hf₁ hx.isCodedFun_stream)
        (isCodedFun_appRep hRCA hf₂ hx.symm.isCodedFun_stream)
        fun xs₁ xs₂ hxs ↦ hall (x₁, xs₁) (x₂, xs₂) ⟨hx, hxs⟩⟩

/-- Iterated `app` in `ecf hRCA` on an `ArgTuple` of self-related representatives. -/
@[expose] noncomputable def ecfAppArgs (hRCA : ModelsRCA0 M₀ 𝒮) :
    {σ : SimpleType} → (ecf hRCA).carrier σ → (xs : ArgTuple M₀ σ) → ArgRel hRCA xs xs → M₀
  | .base, f, _, _ => (ecf hRCA).toNat f
  | _ ⇒ _, f, (x, xs), ⟨hx, hxs⟩ =>
      ecfAppArgs hRCA ((ecf hRCA).app f ⟦⟨x, hx⟩⟧) xs hxs

theorem ecfAppArgs_mk (hRCA : ModelsRCA0 M₀ 𝒮) :
    ∀ {σ : SimpleType} (f : ObjRep M₀ σ) (hf : AssocRel hRCA σ f f)
      (xs : ArgTuple M₀ σ) (hxs : ArgRel hRCA xs xs),
      ecfAppArgs hRCA ⟦⟨f, hf⟩⟧ xs hxs = appArgs f xs
  | .base, _, _, _, _ => rfl
  | _ ⇒ _, f, hf, (x, xs), ⟨hx, hxs⟩ => by
    change ecfAppArgs hRCA ((ecf hRCA).app ⟦⟨f, hf⟩⟧ ⟦⟨x, hx⟩⟧) xs hxs = appArgs (appRep f x) xs
    rw [ecf_app_mk]
    exact ecfAppArgs_mk hRCA (appRep f x) (hf.appRep hx) xs hxs

theorem ecf_ext_appArgs (hRCA : ModelsRCA0 M₀ 𝒮) :
    ∀ {σ : SimpleType} {f₁ f₂ : (ecf hRCA).carrier σ},
      (∀ (xs : ArgTuple M₀ σ) (hxs : ArgRel hRCA xs xs),
        ecfAppArgs hRCA f₁ xs hxs = ecfAppArgs hRCA f₂ xs hxs) → f₁ = f₂
  | .base, _, _, h => (ecf hRCA).toNat_inj.mp (h PUnit.unit trivial)
  | _ ⇒ _, _, _, h => (ecf hRCA).ext_app fun x ↦ by
      induction x using Quotient.ind with
      | _ x₀ =>
        exact ecf_ext_appArgs hRCA fun xs hxs ↦ h (x₀.val, xs) ⟨x₀.property, hxs⟩

end IteratedApplication

section CanonicalAssociateAndOmegaModel

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

/-- Canonical type-$1$ associate encoding a coded function $f : M_0 \to M_0$. -/
@[expose] noncomputable def canonAssoc (f : M₀ → M₀) (p : M₀) : M₀ := by
  classical exact if mUnpair1 p = 0 then 0 else f (prefAt (mUnpair1 (mUnpair2 p)) 0) + 1

theorem canonAssoc_def (f : M₀ → M₀) (p : M₀) : canonAssoc f p = (by
    classical exact if mUnpair1 p = 0 then 0 else f (prefAt (mUnpair1 (mUnpair2 p)) 0) + 1) :=
  rfl

/-- Any sequence entry `seqAt k c i` is bounded above by the sequence code `c`. -/
theorem seqAt_le {hI0 : ModelsISigma 0 M₀ 𝒮} (k c i : M₀) : seqAt k c i ≤ c := by
  have hc : exp2 k * divM (divM c (exp2 (k * i))) (exp2 k) + seqAt k c i =
      divM c (exp2 (k * i)) := mul_divM_add_modM hI0 (exp2_pos k)
  exact le_trans (hc ▸ le_add_self) (divM_le hI0 (exp2_pos _))

/-- If $f$ is coded in $\mathcal{S}$, then `canonAssoc f` is coded in $\mathcal{S}$. -/
theorem isCodedFun_canonAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {f : M₀ → M₀}
    (hf : IsCodedFun M₀ 𝒮 f) : IsCodedFun M₀ 𝒮 (canonAssoc f) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tp2 : L2Term 2 := .var (Fin.last 0).castSucc
  let ty2 : L2Term 2 := .var (Fin.last 1)
  let hZero : L2Formula 2 1 := .and (mUnpair1EqFormula tp2 .zero) (.eq ty2 .zero)
  let hPos : L2Formula 2 1 :=
    .and (mUnpair1EqFormula tp2 .zero).not
      (L2Formula.bdExLe tp2 (L2Formula.bdExLe tp2.lift
        (L2Formula.bdExLe tp2.lift.lift (L2Formula.bdExLe ty2.lift.lift.lift
          (.and (mUnpair2EqFormula tp2.lift.lift.lift.lift
              (.var (Fin.last 2).castSucc.castSucc.castSucc))
            (.and (mUnpair1EqFormula (.var (Fin.last 2).castSucc.castSucc.castSucc)
                (.var (Fin.last 3).castSucc.castSucc))
              (.and (prefAtEqFormula (.var (Fin.last 3).castSucc.castSucc) .zero
                  (.var (Fin.last 4).castSucc))
                (.and (.eq ty2.lift.lift.lift.lift (.add (.var (Fin.last 5)) .one))
                  (mPairMemFormula 0 (.var (Fin.last 4).castSucc) (.var (Fin.last 5)))))))))))
  let φ : L2Formula 2 1 := .or hZero hPos
  have hφ : φ.IsSigma0 :=
    .or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _))
      (.and (isSigma0_mUnpair1EqFormula _ _).not
        (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair2EqFormula _ _)
          (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_prefAtEqFormula _ _ _)
            (.and (.eq _ _) (isSigma0_mPairMemFormula _ _ _))))))))))
  refine hRCA.1.isCodedFun_of_isSigma0 φ hφ Fin.elim0 ![funGraph f]
    (fun j ↦ by fin_cases j; exact hf) (canonAssoc f) fun p y ↦ ?_
  simp only [φ, hZero, hPos, tp2, ty2, L2Formula.holds_or, L2Formula.holds_and,
    L2Formula.holds_not, holds_mUnpair1EqFormula_iff hI0, L2Formula.holds_eq,
    L2Formula.holds_bdExLe, holds_mUnpair2EqFormula_iff hI0, holds_prefAtEqFormula_iff hI0,
    holds_mPairMemFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero,
    L2Term.eval_add, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    mem_funGraph_mPair_iff hI0]
  classical rw [canonAssoc_def]
  constructor
  · rintro (⟨hL0, rfl⟩ | ⟨hLne, ts, _, u, _, a, _, fy, _, hts, hu, ha, rfl, hfy⟩)
    · simp [hL0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hLne), hts, hu, ha, hfy]
  · intro hy; split_ifs at hy with hL0
    · exact Or.inl ⟨hL0, hy.symm⟩
    · have hts_p : mUnpair2 p ≤ p := (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)
      have hu_ts : mUnpair1 (mUnpair2 p) ≤ mUnpair2 p :=
        (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 (mUnpair2 p))
      have hcu_u : mUnpair2 (mUnpair1 (mUnpair2 p)) ≤ mUnpair1 (mUnpair2 p) :=
        (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 (mUnpair1 (mUnpair2 p)))
      have ha_p : prefAt (mUnpair1 (mUnpair2 p)) 0 ≤ p :=
        le_trans (seqAt_le (hI0 := hI0) _ _ _) (le_trans hcu_u (le_trans hu_ts hts_p))
      exact Or.inr ⟨hL0, mUnpair2 p, hts_p, mUnpair1 (mUnpair2 p), le_trans hu_ts hts_p,
        prefAt (mUnpair1 (mUnpair2 p)) 0, ha_p, f (prefAt (mUnpair1 (mUnpair2 p)) 0),
        hy ▸ le_self_add, rfl, rfl, rfl, hy.symm, rfl⟩

/-- `canonAssoc f` is self-related in `AssocRel (.base ⇒ .base)` and evaluates to `f`. -/
theorem assocRel_canonAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {f : M₀ → M₀}
    (hf : IsCodedFun M₀ 𝒮 f) :
    AssocRel hRCA (.base ⇒ .base) (canonAssoc f) (canonAssoc f) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hcod := isCodedFun_canonAssoc hRCA hf
  refine ⟨hcod, hcod, fun x₁ x₂ hx ↦ ?_⟩
  subst hx
  have hval : ∀ L : M₀, 0 < L →
      canonAssoc f (packCall L ![prefCode (fun _ ↦ x₁) L]) = f x₁ + 1 := fun L hL ↦ by
    classical
    have htu : (![prefCode (fun _ ↦ x₁) L] : Fin 1 → M₀) =
        Fin.cons (prefCode (fun _ ↦ x₁) L) Fin.elim0 := by ext i; fin_cases i; rfl
    rw [canonAssoc_def, packCall_def, htu, tupleCode_cons, mUnpair1_mPair hI0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hL)), mUnpair2_mPair hI0,
      mUnpair1_mPair hI0, prefAt_prefCode hRCA (isCodedFun_const hRCA.1 x₁) hL]
  have hpos : ∀ L : M₀, 0 < canonAssoc f (packCall L ![prefCode (fun _ ↦ x₁) L]) →
      canonAssoc f (packCall L ![prefCode (fun _ ↦ x₁) L]) = f x₁ + 1 := fun L hL ↦ by
    classical
    by_cases h0 : L = 0
    · rw [canonAssoc_def, packCall_def, mUnpair1_mPair hI0] at hL
      split_ifs at hL
      exact absurd hL (lt_irrefl 0)
    · exact hval L (lt_of_le_of_ne zero_le (Ne.symm h0))
  have hu : HasUniqueAssocVal (canonAssoc f) (fun _ ↦ x₁) :=
    ⟨⟨1, by rw [hval 1 zero_lt_one]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)⟩,
     fun L₁ L₂ h₁ h₂ ↦ (hpos L₁ h₁).trans (hpos L₂ h₂).symm⟩
  exact ⟨hu, hu, rfl⟩

@[simp, grind =] theorem ecf_evalNat1_canonAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {f : M₀ → M₀}
    (hf : IsCodedFun M₀ 𝒮 f) (x : M₀) :
    (ecf hRCA).evalNat1 ⟦⟨canonAssoc f, assocRel_canonAssoc hRCA hf⟩⟧ x = f x := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  rw [ecf_evalNat1_mk]
  have hu := ((assocRel_canonAssoc hRCA hf).2.2 x x rfl).1
  have h1 : canonAssoc f (packCall (1 : M₀) ![prefCode (fun _ ↦ x) 1]) = f x + 1 := by
    classical
    have htu : (![prefCode (fun _ ↦ x) (1 : M₀)] : Fin 1 → M₀) =
        Fin.cons (prefCode (fun _ ↦ x) 1) Fin.elim0 := by ext i; fin_cases i; rfl
    rw [canonAssoc_def, packCall_def, htu, tupleCode_cons, mUnpair1_mPair hI0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), mUnpair2_mPair hI0,
      mUnpair1_mPair hI0, prefAt_prefCode hRCA (isCodedFun_const hRCA.1 x) zero_lt_one]
  exact add_right_cancel' ((evalAssocBase_eq_of_pos hu (h1 ▸ lt_of_le_of_lt zero_le
    (ExpArith.lt_add_one _))).trans h1)

/-- For a self-related type-1 associate `α`, the base evaluation map
`x ↦ evalAssocBase α (fun _ ↦ x)` is coded in `𝒮`. -/
theorem isCodedFun_evalAssocBase_const (hRCA : ModelsRCA0 M₀ 𝒮) {α : M₀ → M₀}
    (hα : AssocRel hRCA (.base ⇒ .base) α α) :
    IsCodedFun M₀ 𝒮 (fun x ↦ evalAssocBase α (fun _ ↦ x)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tx : L2Term 2 := .var (Fin.last 0).castSucc
  let tw : L2Term 2 := .var (Fin.last 1)
  let tz : L2Term 6 := .var (Fin.last 2).castSucc.castSucc.castSucc
  let tp : L2Term 6 := .var (Fin.last 3).castSucc.castSucc
  let tL : L2Term 6 := .var (Fin.last 4).castSucc
  let tu : L2Term 6 := .var (Fin.last 5)
  let ψ₁ : L2Formula 2 1 :=
    L2Formula.bdExLe tw (L2Formula.bdExLe tw.lift
      (L2Formula.bdExLe (.var (Fin.last 3)) (L2Formula.bdExLe (.var (Fin.last 3).castSucc)
        (.and (mPairEqFormula tz tp tw.lift.lift.lift.lift)
          (.and (packCallEqFormula tL ![tu] tp)
            (.and (isConstPrefCodeFormula tx.lift.lift.lift.lift tL tu)
              (.and (mPairMemFormula 0 tp tz) (.lt .zero tz))))))))
  let ψ₂ : L2Formula 3 1 :=
    L2Formula.bdExLe (.var (Fin.last 1).castSucc)
      (mPairEqFormula (.add (.var (Fin.last 2).castSucc) .one) (.var (Fin.last 3))
        (.var (Fin.last 1).castSucc.castSucc))
  have hψ₁ : ψ₁.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
      (.and (isSigma0_packCallEqFormula _ _ _) (.and (isSigma0_isConstPrefCodeFormula _ _ _)
        (.and (isSigma0_mPairMemFormula _ _ _) (.lt _ _))))))))
  have hψ₂ : ψ₂.IsSigma0 := .bdExLe _ (isSigma0_mPairEqFormula _ _ _)
  have hS : ∀ j : Fin 1, (![funGraph α] : Fin 1 → Set M₀) j ∈ 𝒮 :=
    fun j ↦ by fin_cases j; exact hα.isCodedFun.1
  have hψ₁_iff : ∀ x w : M₀, ψ₁.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) w) ![funGraph α] ↔
      ∃ z p L u : M₀, w = mPair z p ∧ packCall L ![u] = p ∧ IsPrefCode (fun _ ↦ x) L u ∧
        α p = z ∧ 0 < z := by
    intro x w
    simp only [ψ₁, tx, tw, tz, tp, tL, tu, L2Formula.holds_bdExLe, L2Formula.holds_and,
      holds_mPairEqFormula_iff hI0, holds_packCallEqFormula_iff hI0,
      holds_isConstPrefCodeFormula_iff hI0, holds_mPairMemFormula_iff hI0, L2Formula.holds_lt,
      L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, Fin.snoc_last, Fin.snoc_castSucc,
      Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
    have hpack : ∀ z p L u : M₀,
        (fun i : Fin 1 ↦ (![(L2Term.var (Fin.last 5) : L2Term 6)] i).eval
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) w) z) p) L)
            u)) = ![u] :=
      fun _ _ _ _ ↦ by ext i; fin_cases i; rfl
    simp only [hpack]
    exact ⟨fun ⟨z, _, p, _, L, _, u, _, hw, hp, hpref, hz, hpos⟩ ↦
        ⟨z, p, L, u, hw.symm, hp, hpref, hz, hpos⟩,
      fun ⟨z, p, L, u, hw, hp, hpref, hz, hpos⟩ ↦
        ⟨z, hw ▸ le_mPair_left hI0 _ _, p, hw ▸ le_mPair_right hI0 _ _,
         L, hp ▸ le_packCall_left hI0 L ![u], u, hp ▸ arg_le_packCall hI0 L ![u] 0,
         hw.symm, hp, hpref, hz, hpos⟩⟩
  refine isCodedFun_sigma0_witnessed hRCA.1 ψ₁ hψ₁ ψ₂ hψ₂ Fin.elim0 ![funGraph α] hS
    (fun x ↦ evalAssocBase α (fun _ ↦ x)) (fun x ↦ ?_) fun x w y hw1 ↦ ?_
  · obtain ⟨L, hL⟩ := ((hα.2.2 x x rfl).1).1
    let u := prefCode (fun _ ↦ x) L; let p := packCall L ![u]; let z := α p
    exact ⟨mPair z p, (hψ₁_iff x _).mpr
      ⟨z, p, L, u, rfl, rfl, prefCode_spec hRCA (isCodedFun_const hRCA.1 x) L, rfl, hL⟩⟩
  · obtain ⟨z, p, L, u, hw, rfl, hpref, rfl, hpos⟩ := (hψ₁_iff x w).mp hw1
    have hu : u = prefCode (fun _ ↦ x) L := (prefCode_eq_of_isPrefCode hI0 hpref).symm
    have hev : evalAssocBase α (fun _ ↦ x) + 1 = α (packCall L ![u]) :=
      hu ▸ evalAssocBase_eq_of_pos (hα.2.2 x x rfl).1 (hu ▸ hpos)
    simp only [ψ₂, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨q, _, hwq⟩
      obtain ⟨hyz, _⟩ := mPair_injective hI0 (hwq.trans hw)
      exact add_right_cancel' (hev.trans hyz.symm)
    · intro heq
      exact ⟨packCall L ![u], hw ▸ le_mPair_right hI0 _ _, by rw [← heq, hev, ← hw]⟩

/-- Exact $\omega$-model projection: the second-order sets represented in `ecf hRCA` are precisely
$\mathcal{S}$. -/
@[simp, grind =] theorem ecf_omegaModel (hRCA : ModelsRCA0 M₀ 𝒮) :
    (ecf hRCA).omegaModel = 𝒮 := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  ext X
  change X ∈ (ecf hRCA).omegaModel ↔ X ∈ 𝒮
  rw [mem_omegaModel_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    induction χ using Quotient.ind with
    | _ α =>
      rcases α with ⟨α, hα⟩
      let g : M₀ → M₀ := fun x ↦ evalAssocBase α (fun _ ↦ x)
      have hg : IsCodedFun M₀ 𝒮 g := isCodedFun_evalAssocBase_const hRCA hα
      let φ : L2Formula 1 1 := mPairMemFormula 0 (.var 0) .one
      have hmem := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ (isSigma0_mPairMemFormula _ _ _)
        Fin.elim0 ![funGraph g] (fun j ↦ by fin_cases j; exact hg)
      let X' : Set M₀ := X
      have hset : X' = {x : M₀ | φ.Holds (Fin.snoc Fin.elim0 x) ![funGraph g]} := by
        ext x
        have hv1 : Fin.snoc Fin.elim0 x = ![x] := by ext i; fin_cases i; rfl
        rw [Set.mem_ofPred_eq, hv1]
        simp only [φ, holds_mPairMemFormula_iff hI0, L2Term.eval_var, L2Term.eval_one,
          Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
        have hx1 : (ecf hRCA).evalNat1 ⟦⟨α, hα⟩⟧ x = g x := ecf_evalNat1_mk hRCA α hα x
        exact (hχ x).trans (by rw [hx1]; rfl)
      change X' ∈ 𝒮; rw [hset]; exact hmem
  · intro hX
    classical
    let X' : Set M₀ := X
    have hX' : X' ∈ 𝒮 := hX
    let χf : M₀ → M₀ := fun x ↦ if x ∈ X' then 1 else 0
    have hχf : IsCodedFun M₀ 𝒮 χf := by
      let φ : L2Formula 2 1 :=
        .or (.and (.mem 0 (.var 0)) (.eq (.var 1) .one))
          (.and (.not (.mem 0 (.var 0))) (.eq (.var 1) .zero))
      refine hRCA.1.isCodedFun_of_isSigma0 φ
        (.or (.and (.mem _ _) (.eq _ _)) (.and (.not (.mem _ _)) (.eq _ _)))
        Fin.elim0 ![X'] (fun j ↦ by fin_cases j; exact hX') χf fun x y ↦ ?_
      have hv : Fin.snoc (Fin.snoc Fin.elim0 x) y = ![x, y] := by ext i; fin_cases i <;> rfl
      simp only [φ, hv, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_mem,
        L2Formula.holds_eq, L2Formula.holds_not, L2Term.eval_var, L2Term.eval_one,
        L2Term.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [χf]; split_ifs with hx <;> simp [hx, eq_comm]
    refine ⟨⟦⟨canonAssoc χf, assocRel_canonAssoc hRCA hχf⟩⟧, fun x ↦ ?_⟩
    let x₀ : M₀ := x
    have hx' := ecf_evalNat1_canonAssoc hRCA hχf x₀
    change x₀ ∈ X' ↔ (ecf hRCA).evalNat1 ⟦⟨canonAssoc χf, assocRel_canonAssoc hRCA hχf⟩⟧ x₀ = 1
    rw [hx']
    dsimp only [χf]; split_ifs with hx
    · exact iff_of_true hx rfl
    · exact iff_of_false hx (zero_lt_one : (0 : M₀) < 1).ne

/-- `ecf hRCA` satisfies quantifier-free induction $\mathsf{QF\text{-}IA}$. -/
theorem ecf_modelsQFIA (hRCA : ModelsRCA0 M₀ 𝒮) : (ecf hRCA).ModelsQFIA := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  intro P h0 hstep
  induction P using Quotient.ind with
  | _ α =>
    rcases α with ⟨α, hα⟩
    let g : M₀ → M₀ := fun x ↦ evalAssocBase α (fun _ ↦ x)
    have hg : IsCodedFun M₀ 𝒮 g := isCodedFun_evalAssocBase_const hRCA hα
    let φ : L2Formula 1 1 := mPairMemFormula 0 (.var 0) .zero
    have hev : ∀ x : M₀, φ.Holds (Fin.snoc Fin.elim0 x) ![funGraph g] ↔ g x = 0 := fun x ↦ by
      have hv1 : Fin.snoc Fin.elim0 x = ![x] := by ext i; fin_cases i; rfl
      simp only [φ, hv1, holds_mPairMemFormula_iff hI0, L2Term.eval_var, L2Term.eval_zero,
        Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
    have hg_eq : ∀ x : M₀, (ecf hRCA).evalNat1 ⟦⟨α, hα⟩⟧ x = g x := ecf_evalNat1_mk hRCA α hα
    have hres : ∀ x : M₀, g x = 0 := fun x ↦ (hev x).mp (hI0 φ (isSigma0_mPairMemFormula _ _ _)
      Fin.elim0 ![funGraph g] (fun j ↦ by fin_cases j; exact hg)
      ((hev 0).mpr ((hg_eq 0).symm.trans h0))
      (fun t ht ↦ (hev (t + 1)).mpr ((hg_eq (t + 1)).symm.trans (hstep t ((hg_eq t).trans
        ((hev t).mp ht))))) x)
    intro x; exact (hg_eq x).trans (hres x)

end CanonicalAssociateAndOmegaModel
end PaperLib.TypeStructure

module

public import PaperLib.Computability.Realizability.Defs
public import Mathlib.Computability.PartrecCode
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.GDelta.Basic

/-!
# Kleene's First and Second Partial Combinatory Algebras

This module constructs Kleene's first partial combinatory algebra $\mathcal{K}_1$ (`KleeneFirst`)
of Gödel-numbered unary partial recursive functions on $\mathbb{N}$ and Kleene's second partial
combinatory algebra $\mathcal{K}_2$ (`KleeneSecond`) of continuous prefix-coded partial operators
on Baire space $\mathbb{N}^{\mathbb{N}}$, together with the proper elementary subalgebra
`KleeneSecond.effectiveSubPCA` of total computable sequences.

## Main declarations

- `Realizability.KleeneFirst`, `Realizability.KleeneFirst.papp`,
  `Realizability.KleeneFirst.kCode`, `Realizability.KleeneFirst.sCode`,
  `Realizability.KleeneFirst.instPartialCombinatoryAlgebra`,
  `Realizability.KleeneFirst.papp₃_sComb_eq`: Kleene's first PCA.
- `Realizability.KleeneFirst.exists_not_dom_papp`,
  `Realizability.KleeneFirst.partrec_iff_exists_code_elem`,
  `Realizability.KleeneFirst.exists_realizer_natFun_iff_computable`,
  `Realizability.KleeneFirst.realizerToCodeComb`,
  `Realizability.KleeneFirst.exists_code_of_realizer`: partiality, representation, and Church's
  Thesis in $\mathcal{K}_1$.
- `Realizability.KleeneSecond`, `Realizability.KleeneSecond.homeomorphSeq`,
  `Realizability.KleeneSecond.baireOut`, `Realizability.KleeneSecond.papp`,
  `Realizability.KleeneSecond.kSeq`, `Realizability.KleeneSecond.sSeq`,
  `Realizability.KleeneSecond.instPartialCombinatoryAlgebra`,
  `Realizability.KleeneSecond.exists_not_dom_papp`,
  `Realizability.KleeneSecond.exists_papp_eq_of_isGδ_continuous`: Kleene's second PCA
  $\mathcal{K}_2$ and representation of $G_\delta$-domain partial continuous maps.
- `Realizability.KleeneSecond.effectiveSubPCA`,
  `Realizability.KleeneSecond.effectiveSubPCA_ne_top`,
  `Realizability.KleeneSecond.decodeNumeralComb`,
  `Realizability.KleeneSecond.encodeNumeralComb`,
  `Realizability.KleeneSecond.exists_realizer_natFun`,
  `Realizability.KleeneSecond.exists_effective_realizer_natFun_iff`: effective Baire subalgebra and
  function representation on Curry numerals in $\mathcal{K}_2$.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Realizability

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (ofNatCode encodeCode eval_part exists_code primrec₂_curry eval_curry
  ofNatCode_eq encodeCode_eq)

/-! ### Kleene's First Partial Combinatory Algebra $\mathcal{K}_1$ -/

/-- Carrier of Kleene's first PCA $\mathcal{K}_1$, wrapping Gödel indices in `ℕ`. -/
@[ext] structure KleeneFirst where
  /-- Wraps a natural number `n : ℕ` as an element of `KleeneFirst`. -/
  ofNat ::
  /-- Underlying natural number index in `ℕ`. -/
  toNat : ℕ
  deriving DecidableEq, Repr

namespace KleeneFirst

/-- Default element `ofNat 0` in `KleeneFirst`. -/
instance instInhabited : Inhabited KleeneFirst := ⟨⟨0⟩⟩

/-- Nontriviality of `KleeneFirst`, witnessed by `ofNat 0 ≠ ofNat 1`. -/
instance instNontrivial : Nontrivial KleeneFirst := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Canonical equivalence between `KleeneFirst` and `ℕ`. -/
@[expose] def equivNat : KleeneFirst ≃ ℕ := ⟨toNat, ofNat, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivNat_apply (x : KleeneFirst) : equivNat x = x.toNat := rfl

@[simp, grind =] lemma equivNat_symm_apply (n : ℕ) : equivNat.symm n = ofNat n := rfl

/-- Injectivity of `KleeneFirst.ofNat`. -/
theorem ofNat_injective : Function.Injective ofNat := equivNat.symm.injective

/-- Injectivity of `KleeneFirst.toNat`. -/
theorem toNat_injective : Function.Injective toNat := equivNat.injective

/-- `KleeneFirst.ofNat` is injective as an equivalence. -/
@[grind =] lemma ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n := ofNat_injective.eq_iff

@[simp, grind =] lemma toNat_inj {x y : KleeneFirst} : x.toNat = y.toNat ↔ x = y :=
  toNat_injective.eq_iff

/-- Partial recursive application $e \cdot x = \varphi_e(x)$ in Kleene's first PCA. -/
@[expose] def papp (e x : KleeneFirst) : Part KleeneFirst :=
  ((ofNatCode e.toNat).eval x.toNat).map ofNat

lemma papp_def (e x : KleeneFirst) : papp e x = ((ofNatCode e.toNat).eval x.toNat).map ofNat := rfl

@[simp, grind =] lemma dom_papp_iff {e x : KleeneFirst} :
    (papp e x).Dom ↔ ((ofNatCode e.toNat).eval x.toNat).Dom := Iff.rfl

@[simp, grind =] lemma mem_papp_iff {e x w : KleeneFirst} :
    w ∈ papp e x ↔ w.toNat ∈ (ofNatCode e.toNat).eval x.toNat := by
  rw [papp_def, Part.mem_map_iff]; exact ⟨fun ⟨n, hn, h⟩ ↦ h ▸ hn, fun hw ↦ ⟨w.toNat, hw, rfl⟩⟩

private lemma ofNatCode_encodeCode (c : Code) : ofNatCode (encodeCode c) = c := by
  rw [← ofNatCode_eq, ← encodeCode_eq]; exact ofNat_encode c

private lemma computable_ofNatCode : Computable ofNatCode := by
  rw [← ofNatCode_eq]; exact Computable.ofNat Code

private noncomputable def codeOfComputable (f : ℕ → ℕ) (hf : Computable f) : Code :=
  Classical.choose (exists_code.mp (Partrec.nat_iff.mp hf.partrec))

private lemma eval_codeOfComputable {f : ℕ → ℕ} (hf : Computable f) (n : ℕ) :
    (codeOfComputable f hf).eval n = Part.some (f n) :=
  congrFun (Classical.choose_spec (exists_code.mp (Partrec.nat_iff.mp hf.partrec))) n

private lemma computable_curryEncode (c : Code) :
    Computable fun x : ℕ ↦ encodeCode (c.curry x) := by
  rw [← encodeCode_eq]; exact (Primrec.encode.comp (primrec₂_curry.comp (.const c) .id)).to_comp

/-- Underlying `Nat.Partrec.Code` of the constant combinator $\mathsf{k}_1$ in `KleeneFirst`. -/
noncomputable def kCode : Code := codeOfComputable _ (computable_curryEncode .left)

private lemma papp_kCode (x : KleeneFirst) :
    papp (ofNat (encodeCode kCode)) x = Part.some (ofNat (encodeCode (Code.left.curry x.toNat))) :=
  Part.eq_some_iff.mpr (by simp [kCode, ofNatCode_encodeCode, eval_codeOfComputable])

private def sEvalRaw : ℕ →. ℕ := fun n ↦
  ((ofNatCode n.unpair.1.unpair.1).eval n.unpair.2).bind fun u ↦
    ((ofNatCode n.unpair.1.unpair.2).eval n.unpair.2).bind fun v ↦ (ofNatCode u).eval v

private lemma partrec_sEvalRaw : Nat.Partrec sEvalRaw := by
  rw [← Partrec.nat_iff]; have hu1 := Computable.fst.comp Computable.unpair
  have hx := computable_ofNatCode.comp (Computable.fst.comp (Computable.unpair.comp hu1))
  have hy := computable_ofNatCode.comp (Computable.snd.comp (Computable.unpair.comp hu1))
  have hz := Computable.snd.comp Computable.unpair
  have h3 : Partrec fun p : (ℕ × ℕ) × ℕ ↦ (ofNatCode p.1.2).eval p.2 :=
    eval_part.comp (computable_ofNatCode.comp (Computable.snd.comp Computable.fst)) Computable.snd
  exact (eval_part.comp hx hz).bind
    (Partrec.bind ((eval_part.comp hy hz).comp Computable.fst) h3.to₂).to₂

private noncomputable def sCode3 : Code := Classical.choose (exists_code.mp partrec_sEvalRaw)

private lemma eval_sCode3 (x y z : ℕ) :
    sCode3.eval (Nat.pair (Nat.pair x y) z) = ((ofNatCode x).eval z).bind fun u ↦
      ((ofNatCode y).eval z).bind fun v ↦ (ofNatCode u).eval v := by
  rw [sCode3, congrFun (Classical.choose_spec (exists_code.mp partrec_sEvalRaw)) _]
  simp only [sEvalRaw, Nat.unpair_pair]

private noncomputable def sCode2 : Code := codeOfComputable _ (computable_curryEncode sCode3)

/-- Underlying `Nat.Partrec.Code` of the substitution combinator $\mathsf{s}_1$ in `KleeneFirst`. -/
noncomputable def sCode : Code := codeOfComputable _ (computable_curryEncode sCode2)

private lemma mem_papp₂_sCode (x y : KleeneFirst) :
    ofNat (encodeCode (sCode3.curry (Nat.pair x.toNat y.toNat))) ∈
      (papp (ofNat (encodeCode sCode)) x).bind fun u ↦ papp u y :=
  Part.mem_bind_iff.mpr ⟨ofNat (encodeCode (sCode2.curry x.toNat)),
    by simp [sCode, ofNatCode_encodeCode, eval_codeOfComputable],
    by simp [sCode2, ofNatCode_encodeCode, eval_codeOfComputable]⟩

/-- Kleene's first partial combinatory algebra $\mathcal{K}_1$ on `KleeneFirst`. -/
noncomputable instance instPartialCombinatoryAlgebra : PartialCombinatoryAlgebra KleeneFirst where
  papp := papp
  kComb := ofNat (encodeCode kCode)
  sComb := ofNat (encodeCode sCode)
  dom_papp_kComb x := by rw [papp_kCode]; exact Part.some_dom _
  papp_kComb_papp x y := by
    rw [papp_kCode, Part.bind_some]; apply Part.eq_some_iff.mpr
    rw [mem_papp_iff, ofNatCode_encodeCode, eval_curry]
    change x.toNat ∈ Part.some (Nat.pair x.toNat y.toNat).unpair.1
    rw [Nat.unpair_pair]; exact Part.mem_some _
  dom_papp_sComb x y := by exact Part.dom_iff_mem.mpr ⟨_, mem_papp₂_sCode x y⟩
  mem_papp_sComb {x y z w} hw := by
    obtain ⟨u, hu⟩ := Part.mem_bind_iff.mp (mem_papp₂_sCode x y)
    simp only [Part.mem_bind_iff, mem_papp_iff] at hw ⊢; rcases hw with ⟨a, ha, b, hb, hw'⟩
    refine ⟨u, mem_papp_iff.mp hu.1, _, mem_papp_iff.mp hu.2, ?_⟩
    simp only [ofNatCode_encodeCode, eval_curry, eval_sCode3, Part.mem_bind_iff]
    exact ⟨a.toNat, ha, b.toNat, hb, hw'⟩

open PartialCombinatoryAlgebra hiding papp

lemma papp_eq (e x : KleeneFirst) : PartialCombinatoryAlgebra.papp e x = papp e x := rfl

/-- Exact Kleene equality $(((\mathsf{s}_1 \cdot x) \cdot y) \cdot z) =
(x \cdot z) \cdot (y \cdot z)$ in `KleeneFirst`. -/
theorem papp₃_sComb_eq (x y z : KleeneFirst) :
    papp₃ sComb x y z = (PartialCombinatoryAlgebra.papp x z).bind fun u ↦
      (PartialCombinatoryAlgebra.papp y z).bind fun v ↦ PartialCombinatoryAlgebra.papp u v := by
  apply Part.ext; intro w; rw [papp₃_sComb]; refine ⟨fun hw ↦ ?_, mem_papp_sApp₂⟩
  have hs : sApp₂ x y = ofNat (encodeCode (sCode3.curry (Nat.pair x.toNat y.toNat))) := by
    have h := papp₂_sComb x y; rw [papp₂_def] at h
    exact Part.mem_unique (Part.mem_some _) (h ▸ mem_papp₂_sCode x y)
  rw [hs, papp_eq, mem_papp_iff, ofNatCode_encodeCode, eval_curry, eval_sCode3,
    Part.mem_bind_iff] at hw
  rcases hw with ⟨u, hu, hm⟩; rw [Part.mem_bind_iff] at hm; rcases hm with ⟨v, hv, hw'⟩
  simp only [Part.mem_bind_iff, papp_eq, mem_papp_iff]; exact ⟨ofNat u, hu, ofNat v, hv, hw'⟩

/-- Index in `KleeneFirst` of the everywhere-divergent unary partial recursive function. -/
noncomputable def divergeElem : KleeneFirst :=
  ofNat (encodeCode (Classical.choose (exists_code.mp Nat.Partrec.none)))

@[simp, grind =] theorem papp_divergeElem (x : KleeneFirst) :
    PartialCombinatoryAlgebra.papp divergeElem x = Part.none := by
  have hc := congrFun (Classical.choose_spec (exists_code.mp Nat.Partrec.none)) x.toNat
  rw [papp_eq, papp_def, divergeElem]; change ((ofNatCode (encodeCode _)).eval _).map ofNat = _
  rw [ofNatCode_encodeCode, hc, Part.map_none]

/-- Strict partiality of `KleeneFirst`: application is not everywhere defined. -/
theorem exists_not_dom_papp : ∃ e x : KleeneFirst, ¬ (PartialCombinatoryAlgebra.papp e x).Dom :=
  ⟨divergeElem, ofNat 0, by rw [papp_divergeElem]; exact Part.not_none_dom⟩

/-- Universal representation of unary partial recursive functions in `KleeneFirst`. -/
theorem partrec_iff_exists_code_elem {f : ℕ →. ℕ} :
    Nat.Partrec f ↔ ∃ e : KleeneFirst, ∀ n : ℕ,
      PartialCombinatoryAlgebra.papp e (ofNat n) = (f n).map ofNat := by
  refine ⟨fun hf ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := exists_code.mp hf; refine ⟨ofNat (encodeCode c), fun n ↦ ?_⟩
    rw [papp_eq, papp_def]; change ((ofNatCode (encodeCode c)).eval n).map ofNat = _
    rw [ofNatCode_encodeCode]
  · refine (exists_code.mpr ⟨ofNatCode e.toNat, rfl⟩).of_eq fun n ↦ Part.ext fun m ↦ ?_
    simpa only [papp_eq, mem_papp_iff, Part.mem_map_iff, ofNat_inj, exists_eq_right] using
      (congrArg (fun p ↦ ofNat m ∈ p) (he n)).to_iff

/-- Total function `g : ℕ → ℕ` is computable iff computed by some Gödel code index `m : ℕ`. -/
theorem computable_iff_exists_code_index {g : ℕ → ℕ} :
    Computable g ↔ ∃ m : ℕ, ∀ k : ℕ, (ofNatCode m).eval k = Part.some (g k) := by
  refine ⟨fun hg ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    exact ⟨encodeCode c, fun k ↦ by rw [ofNatCode_encodeCode, congrFun hc k]; rfl⟩
  · exact (Partrec.nat_iff.mpr (exists_code.mpr ⟨ofNatCode m, rfl⟩)).of_eq_tot fun k ↦ by
      rw [hm k]; exact Part.mem_some _

/-- Encoding `n ↦ (numeral n : KleeneFirst).toNat` into Curry numerals is total computable. -/
theorem computable_numeral_toNat : Computable fun n : ℕ ↦ (numeral n : KleeneFirst).toNat := by
  let cSucc := ofNatCode (succComb : KleeneFirst).toNat
  let recPart : ℕ →. ℕ := fun n ↦ Nat.rec (Part.some (numeral 0 : KleeneFirst).toNat)
    (fun _ ih ↦ ih.bind fun u ↦ cSucc.eval u) n
  have hrec : Partrec recPart := Partrec.nat_rec Computable.id (Partrec.const' _)
    (eval_part.comp (.const cSucc) (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq_tot fun n ↦ ?_; induction n with
  | zero => exact Part.mem_some _
  | succ k ih =>
    change _ ∈ (recPart k).bind fun u ↦ cSucc.eval u
    refine Part.mem_bind_iff.mpr ⟨(numeral k : KleeneFirst).toNat, ih, ?_⟩
    have hm : (numeral (k + 1) : KleeneFirst) ∈
        PartialCombinatoryAlgebra.papp succComb (numeral k) := by
      rw [papp_succComb_numeral]; exact Part.mem_some _
    rwa [papp_eq, mem_papp_iff] at hm

private noncomputable def numeralEqPred (x : ℕ) : ℕ →. Bool := fun m ↦
  Part.some (decide ((numeral m : KleeneFirst).toNat = x))

/-- Partial recursive inverse of Curry-numeral encoding on `ℕ`. -/
noncomputable def decodeNumeralPart : ℕ →. ℕ := fun x ↦ Nat.rfind (numeralEqPred x)

/-- Partial recursiveness of `KleeneFirst.decodeNumeralPart`. -/
theorem partrec_decodeNumeralPart : Partrec decodeNumeralPart :=
  Partrec.rfind ((Primrec.beq.to_comp.comp
    (computable_numeral_toNat.comp Computable.snd) Computable.fst).to₂).partrec₂

@[simp, grind =] theorem decodeNumeralPart_numeral (n : ℕ) :
    decodeNumeralPart (numeral n : KleeneFirst).toNat = Part.some n := by
  apply Part.eq_some_iff.mpr; rw [decodeNumeralPart, Nat.mem_rfind]
  refine ⟨by simp [numeralEqPred], fun {m} hm ↦ ?_⟩
  simp only [numeralEqPred, Part.mem_some_iff, Bool.false_eq, decide_eq_false_iff_not, toNat_inj,
    numeral_eq_numeral_iff]; exact ne_of_lt hm

private noncomputable def realizerEvalStep : ℕ → ℕ →. ℕ := fun e k ↦
  ((ofNatCode e).eval (numeral k : KleeneFirst).toNat).bind fun u ↦ decodeNumeralPart u

private lemma partrec_realizerEvalUnpaired : Nat.Partrec (Nat.unpaired realizerEvalStep) := by
  rw [Partrec₂.unpaired']
  exact (eval_part.comp (computable_ofNatCode.comp Computable.fst)
    (computable_numeral_toNat.comp Computable.snd)).bind
    (partrec_decodeNumeralPart.comp Computable.snd).to₂

private noncomputable def realizerEvalCode : Code :=
  Classical.choose (exists_code.mp partrec_realizerEvalUnpaired)

/-- Uniform $s$-$m$-$n$ translator mapping a realizer index `e` to a `Nat.Partrec.Code` index. -/
noncomputable def codeIndexOfRealizer (e : ℕ) : ℕ := encodeCode (realizerEvalCode.curry e)

/-- Combinator translating a Curry-numeral realizer `r` to `numeral m` of a code index `m`. -/
noncomputable def realizerToCodeComb : KleeneFirst :=
  ofNat (encodeCode
    (codeOfComputable _ (computable_numeral_toNat.comp (computable_curryEncode realizerEvalCode))))

@[simp, grind =] theorem papp_realizerToCodeComb (r : KleeneFirst) :
    PartialCombinatoryAlgebra.papp realizerToCodeComb r =
      Part.some (numeral (codeIndexOfRealizer r.toNat)) := by
  apply Part.eq_some_iff.mpr; rw [papp_eq, mem_papp_iff, realizerToCodeComb]
  change _ ∈ (ofNatCode (encodeCode _)).eval r.toNat
  rw [ofNatCode_encodeCode, eval_codeOfComputable]; exact Part.mem_some _

/-- Uniform Church's Thesis witness in `KleeneFirst`: `realizerToCodeComb` maps any Curry-numeral
realizer `r` of `g : ℕ → ℕ` to `Part.some (numeral m)` for a code index `m` computing `g`. -/
theorem exists_code_of_realizer {g : ℕ → ℕ} {r : KleeneFirst}
    (hr : ∀ k : ℕ, PartialCombinatoryAlgebra.papp r (numeral k) = Part.some (numeral (g k))) :
    ∃ m : ℕ, PartialCombinatoryAlgebra.papp realizerToCodeComb r = Part.some (numeral m) ∧
      ∀ k : ℕ, (ofNatCode m).eval k = Part.some (g k) := by
  refine ⟨codeIndexOfRealizer r.toNat, papp_realizerToCodeComb r, fun k ↦ ?_⟩
  rw [codeIndexOfRealizer, ofNatCode_encodeCode, eval_curry, realizerEvalCode,
    congrFun (Classical.choose_spec (exists_code.mp partrec_realizerEvalUnpaired)) _]
  change realizerEvalStep (Nat.pair r.toNat k).unpair.1 (Nat.pair r.toNat k).unpair.2 = _
  rw [Nat.unpair_pair, realizerEvalStep]
  have hm : numeral (g k) ∈ PartialCombinatoryAlgebra.papp r (numeral k) := by
    rw [hr k]; exact Part.mem_some _
  rw [papp_eq, mem_papp_iff, ← Part.eq_some_iff] at hm
  rw [hm, Part.bind_some, decodeNumeralPart_numeral]

/-- Total function `g : ℕ → ℕ` is represented on Curry numerals in `KleeneFirst` iff computable. -/
theorem exists_realizer_natFun_iff_computable {g : ℕ → ℕ} :
    (∃ r : KleeneFirst, ∀ n : ℕ,
      PartialCombinatoryAlgebra.papp r (numeral n) = Part.some (numeral (g n))) ↔ Computable g := by
  refine ⟨fun ⟨r, hr⟩ ↦ let ⟨m, _, hm⟩ := exists_code_of_realizer hr
    computable_iff_exists_code_index.mpr ⟨m, hm⟩, fun hg ↦ ?_⟩
  have hh : Partrec fun x : ℕ ↦
      (decodeNumeralPart x).map fun n ↦ (numeral (g n) : KleeneFirst).toNat :=
    partrec_decodeNumeralPart.map ((computable_numeral_toNat.comp hg).comp Computable.snd).to₂
  obtain ⟨r, hr⟩ := partrec_iff_exists_code_elem.mp (Partrec.nat_iff.mp hh)
  refine ⟨r, fun n ↦ ?_⟩; have hn := hr (numeral n : KleeneFirst).toNat
  have hmk : ofNat (numeral n : KleeneFirst).toNat = numeral n := rfl
  rwa [hmk, decodeNumeralPart_numeral, Part.map_some, Part.map_some] at hn

end KleeneFirst

/-! ### Kleene's Second Partial Combinatory Algebra $\mathcal{K}_2$ -/

/-- Carrier of Kleene's second PCA $\mathcal{K}_2$, wrapping sequences `ℕ → ℕ` in Baire space. -/
structure KleeneSecond where
  /-- Wraps a sequence `α : ℕ → ℕ` as an element of `KleeneSecond`. -/
  ofSeq ::
  /-- Underlying sequence `ℕ → ℕ` in Baire space. -/
  toSeq : ℕ → ℕ

namespace KleeneSecond

/-- Function coercion evaluating an element of `KleeneSecond` at a coordinate `n : ℕ`. -/
instance instCoeFun : CoeFun KleeneSecond (fun _ ↦ ℕ → ℕ) := ⟨toSeq⟩

/-- Pointwise extensionality for `KleeneSecond`. -/
@[ext] theorem ext {α β : KleeneSecond} (h : ∀ n : ℕ, α n = β n) : α = β := by
  cases α; cases β; congr; exact funext h

/-- Default constant-zero sequence in `KleeneSecond`. -/
instance instInhabited : Inhabited KleeneSecond := ⟨⟨fun _ ↦ 0⟩⟩

/-- Nontriviality of `KleeneSecond`, witnessed by the constant-`0` and constant-`1` sequences. -/
instance instNontrivial : Nontrivial KleeneSecond :=
  ⟨⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩, fun h ↦ by simpa using congrArg (fun x : KleeneSecond ↦ x 0) h⟩⟩

/-- Canonical equivalence between `KleeneSecond` and `ℕ → ℕ`. -/
@[expose] def equivSeq : KleeneSecond ≃ (ℕ → ℕ) := ⟨toSeq, ofSeq, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivSeq_apply (α : KleeneSecond) : equivSeq α = α.toSeq := rfl

@[simp, grind =] lemma equivSeq_symm_apply (f : ℕ → ℕ) : equivSeq.symm f = ofSeq f := rfl

/-- Baire-space product topology on `KleeneSecond`, induced from `ℕ → ℕ`. -/
instance instTopologicalSpace : TopologicalSpace KleeneSecond :=
  TopologicalSpace.induced toSeq inferInstance

/-- Canonical homeomorphism between `KleeneSecond` and Baire space `ℕ → ℕ`. -/
@[expose] def homeomorphSeq : KleeneSecond ≃ₜ (ℕ → ℕ) :=
  ⟨equivSeq, continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

/-- Stream prepend operation $(n \mathbin{::} \beta)$ on `ℕ → ℕ`, with head `n` and tail `β`. -/
@[expose] def consSeq (n : ℕ) (β : ℕ → ℕ) : ℕ → ℕ | 0 => n | m + 1 => β m

@[simp, grind =] lemma consSeq_zero (n : ℕ) (β : ℕ → ℕ) : consSeq n β 0 = n := rfl

@[simp, grind =] lemma consSeq_succ (n : ℕ) (β : ℕ → ℕ) (m : ℕ) : consSeq n β (m + 1) = β m := rfl

private lemma computable₂_consSeq {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable₂ fun n m : ℕ ↦ consSeq (f n) (g n) m := by
  have hc : Computable fun p : ℕ × ℕ ↦ cond (p.2 == 0) (f p.1) (g p.1 (p.2 - 1)) :=
    Computable.cond (Primrec.beq.to_comp.comp Computable.snd (.const 0))
      (hf.comp Computable.fst) (hg.comp Computable.fst (Computable.pred.comp Computable.snd))
  exact Computable₂.mk (hc.of_eq fun ⟨_, m⟩ ↦ by cases m <;> rfl)

/-- Length-`k` prefix list $[\delta(0), \dots, \delta(k - 1)]$ of a sequence `δ : ℕ → ℕ`. -/
@[expose] def prefixList (δ : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range k).map δ

lemma prefixList_def (δ : ℕ → ℕ) (k : ℕ) : prefixList δ k = (List.range k).map δ := rfl

@[simp, grind =] lemma prefixList_zero (δ : ℕ → ℕ) : prefixList δ 0 = [] := rfl

@[simp, grind =] lemma length_prefixList (δ : ℕ → ℕ) (k : ℕ) : (prefixList δ k).length = k := by
  simp only [prefixList_def, List.length_map, List.length_range]

lemma getD_prefixList_of_lt (δ : ℕ → ℕ) {k i : ℕ} (hi : i < k) (d : ℕ) :
    (prefixList δ k).getD i d = δ i := by
  simp only [prefixList_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]

@[simp, grind =] lemma prefixList_consSeq_succ (n : ℕ) (β : ℕ → ℕ) (k : ℕ) :
    prefixList (consSeq n β) (k + 1) = n :: prefixList β k := by
  apply List.ext_getElem; · simp
  intro i _ _; cases i <;> simp [prefixList_def]

lemma take_prefixList (δ : ℕ → ℕ) {m L : ℕ} (hm : m ≤ L) :
    (prefixList δ L).take m = prefixList δ m := by
  simp only [prefixList_def, ← List.map_take, List.take_range, Nat.min_eq_left hm]

/-- Natural-number code $\overline{\delta}(k)$ of the length-`k` prefix of `δ : ℕ → ℕ`. -/
@[expose] def prefixCode (δ : ℕ → ℕ) (k : ℕ) : ℕ := encode (prefixList δ k)

lemma prefixCode_def (δ : ℕ → ℕ) (k : ℕ) : prefixCode δ k = encode (prefixList δ k) := rfl

@[simp, grind =] lemma prefixCode_zero (δ : ℕ → ℕ) : prefixCode δ 0 = 0 := rfl

@[simp, grind =] lemma ofNat_prefixCode (δ : ℕ → ℕ) (k : ℕ) :
    ofNat (List ℕ) (prefixCode δ k) = prefixList δ k := ofNat_encode _

/-- Auxiliary pointwise continuous evaluation $\alpha(\beta) \in \mathrm{Part}\,\mathbb{N}$ on
Baire space, returning $\alpha(\overline{\beta}(k_0)) - 1$ at the least $k_0$ with
$\alpha(\overline{\beta}(k_0)) > 0$. -/
@[expose] def baireOut (α β : ℕ → ℕ) : Part ℕ := by
  classical exact ⟨∃ k : ℕ, 0 < α (prefixCode β k), fun h ↦ α (prefixCode β (Nat.find h)) - 1⟩

@[simp, grind =] lemma dom_baireOut_iff {α β : ℕ → ℕ} :
    (baireOut α β).Dom ↔ ∃ k : ℕ, 0 < α (prefixCode β k) := Iff.rfl

lemma baireOut_eq_some_of_unique {α β : ℕ → ℕ} {k y : ℕ}
    (hk : α (prefixCode β k) = y + 1) (hmin : ∀ j < k, α (prefixCode β j) = 0) :
    baireOut α β = Part.some y := by
  classical
  have hdom : ∃ m : ℕ, 0 < α (prefixCode β m) := ⟨k, by omega⟩
  have hfind : Nat.find hdom = k := le_antisymm (Nat.find_min' hdom (by omega))
    (by by_contra! hlt; have := hmin _ hlt; have := Nat.find_spec hdom; omega)
  refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
  change α (prefixCode β (Nat.find hdom)) - 1 = y; rw [hfind, hk]; omega

lemma baireOut_eq_some_of_all_pos {α β : ℕ → ℕ} {y : ℕ}
    (hex : ∃ k : ℕ, 0 < α (prefixCode β k))
    (hall : ∀ k : ℕ, 0 < α (prefixCode β k) → α (prefixCode β k) = y + 1) :
    baireOut α β = Part.some y := by
  classical
  refine Part.eq_some_iff.mpr ⟨hex, ?_⟩
  change α (prefixCode β (Nat.find hex)) - 1 = y; rw [hall _ (Nat.find_spec hex)]; omega

/-- Continuous partial binary application $\alpha \mid \beta$ in Kleene's second PCA. -/
@[expose] def papp (α β : KleeneSecond) : Part KleeneSecond :=
  ⟨∀ n : ℕ, (baireOut α.toSeq (consSeq n β.toSeq)).Dom,
    fun h ↦ ofSeq fun n ↦ (baireOut α.toSeq (consSeq n β.toSeq)).get (h n)⟩

lemma papp_def (α β : KleeneSecond) :
    papp α β = ⟨∀ n : ℕ, (baireOut α.toSeq (consSeq n β.toSeq)).Dom,
      fun h ↦ ofSeq fun n ↦ (baireOut α.toSeq (consSeq n β.toSeq)).get (h n)⟩ := rfl

@[simp, grind =] lemma dom_papp_iff {α β : KleeneSecond} :
    (papp α β).Dom ↔ ∀ n : ℕ, (baireOut α.toSeq (consSeq n β.toSeq)).Dom := Iff.rfl

@[simp, grind =] lemma mem_papp_iff {α β γ : KleeneSecond} :
    γ ∈ papp α β ↔ ∀ n : ℕ, γ n ∈ baireOut α.toSeq (consSeq n β.toSeq) :=
  ⟨fun ⟨hdom, hget⟩ n ↦ hget ▸ Part.get_mem (hdom n),
    fun h ↦ ⟨fun n ↦ (h n).fst, ext fun n ↦ (h n).snd⟩⟩

private abbrev pPair := Primrec₂.natPair

private abbrev pOfList := Primrec.ofNat (List ℕ)

private lemma pPair3 {α : Type*} [Primcodable α] {f g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a ↦ Nat.pair (Nat.pair (f a) (g a)) (h a) :=
  pPair.comp (pPair.comp hf hg) hh

private def waitLenSeq (lenFn : ℕ → ℕ) (valFn : ℕ → List ℕ → ℕ) (p : ℕ) : ℕ :=
  let l := ofNat (List ℕ) p
  if l.length = 0 then 0
  else if l.tail.length = lenFn (l.getD 0 0) then valFn (l.getD 0 0) l.tail + 1 else 0

private lemma papp_waitLenSeq (lenFn : ℕ → ℕ) (valFn : ℕ → List ℕ → ℕ) (α : KleeneSecond) :
    papp (ofSeq (waitLenSeq lenFn valFn)) α =
      Part.some (ofSeq fun x ↦ valFn x (prefixList α.toSeq (lenFn x))) := by
  apply Part.eq_some_iff.mpr; rw [mem_papp_iff]; intro x; rw [← Part.eq_some_iff]
  refine baireOut_eq_some_of_unique (k := lenFn x + 1) ?_ fun j hj ↦ ?_
  · simp only [waitLenSeq, ofNat_prefixCode, prefixList_consSeq_succ, List.length_cons,
      Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero, List.tail_cons, length_prefixList]
  · cases j with
    | zero => simp [waitLenSeq]
    | succ m =>
      have hne : m ≠ lenFn x := by omega
      simp only [waitLenSeq, ofNat_prefixCode, prefixList_consSeq_succ, List.length_cons,
        Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero, List.tail_cons, length_prefixList, hne]

private lemma primrec_waitLenSeq {lenFn : ℕ → ℕ} {valFn : ℕ → List ℕ → ℕ}
    (hlen : Primrec lenFn) (hval : Primrec fun p : ℕ × List ℕ ↦ valFn p.1 p.2) :
    Primrec (waitLenSeq lenFn valFn) := by
  have hx := (Primrec.list_getD 0).comp pOfList (.const 0)
  have ht := Primrec.list_tail.comp pOfList
  exact (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp pOfList) (.const 0)) (.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp ht) (hlen.comp hx))
      (Primrec.succ.comp (hval.comp (hx.pair ht))) (.const 0))).of_eq fun _ ↦ rfl

/-- Primitive recursive sequence $\mathsf{k}_2 : \mathbb{N} \to \mathbb{N}$ for `KleeneSecond`. -/
def kSeq : ℕ → ℕ :=
  waitLenSeq (fun w ↦ let wl := ofNat (List ℕ) w; if wl.length = 1 then wl.getD 0 0 + 1 else 0)
    (fun w aPref ↦
      let wl := ofNat (List ℕ) w; if wl.length = 1 then aPref.getD (wl.getD 0 0) 0 + 1 else 0)

/-- Primitive recursiveness of `KleeneSecond.kSeq`. -/
theorem primrec_kSeq : Primrec kSeq := by
  have hlen := Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp pOfList) (.const 1))
    (Primrec.succ.comp ((Primrec.list_getD 0).comp pOfList (.const 0))) (.const 0)
  have hwp : Primrec fun p : ℕ × List ℕ ↦ ofNat (List ℕ) p.1 := pOfList.comp Primrec.fst
  have hval := Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hwp) (.const 1))
    (Primrec.succ.comp ((Primrec.list_getD 0).comp Primrec.snd
      ((Primrec.list_getD 0).comp hwp (.const 0)))) (.const 0)
  exact primrec_waitLenSeq hlen hval

private def kAppSeq (α : ℕ → ℕ) (w : ℕ) : ℕ :=
  let wl := ofNat (List ℕ) w; if wl.length = 1 then α (wl.getD 0 0) + 1 else 0

private lemma papp_ofSeq_kSeq (α : KleeneSecond) :
    papp (ofSeq kSeq) α = Part.some (ofSeq (kAppSeq α.toSeq)) := by
  rw [kSeq, papp_waitLenSeq]; congr 2; ext w; dsimp only [kAppSeq]; split_ifs with hw
  · rw [getD_prefixList_of_lt _ (Nat.lt_succ_self _) 0]
  · rfl

private lemma papp_kAppSeq (α β : KleeneSecond) :
    papp (ofSeq (kAppSeq α.toSeq)) β = Part.some α := by
  apply Part.eq_some_iff.mpr; rw [mem_papp_iff]; intro n; rw [← Part.eq_some_iff]
  refine baireOut_eq_some_of_unique (k := 1) ?_ fun j hj ↦ ?_
  · simp only [kAppSeq, prefixCode_def, prefixList_consSeq_succ, prefixList_zero, ofNat_encode,
      List.length_singleton, ↓reduceIte, List.getD_cons_zero]
  · obtain rfl : j = 0 := by omega
    simp [kAppSeq]

/-! #### Explicit Primitive Recursive $\mathsf{s}_2$ Combinator -/

private def consPrefix (x : ℕ) (gPref : List ℕ) : ℕ → List ℕ | 0 => [] | m + 1 => x :: gPref.take m

private lemma consPrefix_prefixList (x : ℕ) (γ : ℕ → ℕ) {m L : ℕ} (hm : m ≤ L) :
    consPrefix x (prefixList γ L) m = prefixList (consSeq x γ) m := by
  cases m with
  | zero => rfl
  | succ r => simp only [consPrefix, prefixList_consSeq_succ, take_prefixList γ (by omega : r ≤ L)]

private lemma primrec_u1 : Primrec fun z : ℕ ↦ z.unpair.1 := Primrec.fst.comp Primrec.unpair

private lemma primrec_u2 : Primrec fun z : ℕ ↦ z.unpair.2 := Primrec.snd.comp Primrec.unpair

private def consPrefixPacked (z : ℕ) : ℕ :=
  encode (consPrefix z.unpair.1.unpair.1 (ofNat (List ℕ) z.unpair.1.unpair.2) z.unpair.2)

private lemma primrec_consPrefixPacked : Primrec consPrefixPacked := by
  have hc := Primrec.ite (Primrec.eq.comp primrec_u2 (.const 0)) (.const ([] : List ℕ))
    (Primrec.list_cons.comp (primrec_u1.comp primrec_u1)
      (Primrec.list_take.comp (Primrec.pred.comp primrec_u2)
        (pOfList.comp (primrec_u2.comp primrec_u1))))
  refine (Primrec.encode.comp hc).of_eq fun z ↦ ?_
  dsimp only [consPrefixPacked]; cases z.unpair.2 <;> simp [consPrefix]

private def firstNonzero (l : List ℕ) : ℕ := (l.filter (· != 0)).getD 0 0

private lemma primrec_firstNonzero : Primrec firstNonzero :=
  (Primrec.list_getD 0).comp
    (Primrec.listFilter (PrimrecPred.not (Primrec.eq.comp Primrec.id (.const 0)))) (.const 0)

private lemma firstNonzero_pos_exists :
    ∀ {α : Type*} {f : α → ℕ} {l : List α}, 0 < firstNonzero (l.map f) →
      ∃ i : Fin l.length,
        f l[i] = firstNonzero (l.map f) ∧ 0 < f l[i] ∧ ∀ j : Fin l.length, j < i → f l[j] = 0
  | _, _, [], h => by simp [firstNonzero] at h
  | _, f, a :: t, h => by
    by_cases ha : f a = 0
    · have h' : firstNonzero ((a :: t).map f) = firstNonzero (t.map f) := by simp [firstNonzero, ha]
      rw [h'] at h ⊢; obtain ⟨i, hi₁, hi₂, hi₃⟩ := firstNonzero_pos_exists h
      refine ⟨i.succ, hi₁, hi₂, fun j hj ↦ ?_⟩; cases j using Fin.cases with
      | zero => exact ha
      | succ j' => exact hi₃ j' (Fin.succ_lt_succ_iff.mp hj)
    · have h' : firstNonzero ((a :: t).map f) = f a := by simp [firstNonzero, ha]
      rw [h']; exact ⟨0, rfl, Nat.pos_of_ne_zero ha, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩

private lemma firstNonzero_map_range_pos {f : ℕ → ℕ} {N : ℕ}
    (h : 0 < firstNonzero ((List.range N).map f)) :
    ∃ m < N, f m = firstNonzero ((List.range N).map f) ∧ 0 < f m ∧ ∀ m' < m, f m' = 0 := by
  obtain ⟨i, hi₁, hi₂, hi₃⟩ := firstNonzero_pos_exists h; have hiN : i.val < N := by
    simpa using i.isLt
  exact ⟨i.val, hiN, by simpa using hi₁, by simpa using hi₂,
    fun m' hm' ↦ by simpa using hi₃ ⟨m', by simp [Nat.lt_trans hm' hiN]⟩ hm'⟩

private lemma firstNonzero_pos_of_exists {f : ℕ → ℕ} {N m : ℕ} (hm : m < N) (hpos : 0 < f m) :
    0 < firstNonzero ((List.range N).map f) := by
  have hmem : f m ∈ ((List.range N).map f).filter (· != 0) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
      bne_iff_ne.mpr (ne_of_gt hpos)⟩
  rcases hflt : ((List.range N).map f).filter (· != 0) with _ | ⟨x, xs⟩
  · rw [hflt] at hmem; cases hmem
  · have hx : x ∈ ((List.range N).map f).filter (· != 0) := by rw [hflt]; simp
    simp only [firstNonzero, hflt, List.getD_cons_zero]
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hx).2)

private lemma firstNonzero_map_range_eq {f : ℕ → ℕ} {N m : ℕ}
    (hm : m < N) (hpos : 0 < f m) (hmin : ∀ m' < m, f m' = 0) :
    firstNonzero ((List.range N).map f) = f m := by
  obtain ⟨m₁, _, hm₁_eq, hm₁_pos, hm₁_min⟩ :=
    firstNonzero_map_range_pos (firstNonzero_pos_of_exists hm hpos)
  rcases lt_trichotomy m₁ m with hlt | rfl | hgt
  · exact absurd (hmin m₁ hlt) (ne_of_gt hm₁_pos)
  · exact hm₁_eq.symm
  · exact absurd (hm₁_min m hgt) (ne_of_gt hpos)

private def stepChecked (tab : List ℕ) (x : ℕ) (gPref : List ℕ) (m : ℕ) : ℕ :=
  if encode (consPrefix x gPref m) < tab.length then
    if tab.getD (encode (consPrefix x gPref m)) 0 = 0 then 0
    else tab.getD (encode (consPrefix x gPref m)) 0 + 1
  else 1

private def checkedBaire (tab : List ℕ) (x : ℕ) (gPref : List ℕ) : ℕ :=
  firstNonzero ((List.range (gPref.length + 1)).map (stepChecked tab x gPref))

private def checkedBairePacked (z : ℕ) : ℕ :=
  checkedBaire (ofNat (List ℕ) z.unpair.1.unpair.1) z.unpair.1.unpair.2 (ofNat (List ℕ) z.unpair.2)

private lemma primrec_checkedBairePacked : Primrec checkedBairePacked := by
  have htab : Primrec fun q : ℕ × ℕ ↦ ofNat (List ℕ) q.1.unpair.1.unpair.1 :=
    pOfList.comp ((primrec_u1.comp primrec_u1).comp Primrec.fst)
  have hu : Primrec fun q : ℕ × ℕ ↦ _ := primrec_consPrefixPacked.comp (pPair3
    ((primrec_u2.comp primrec_u1).comp Primrec.fst) (primrec_u2.comp Primrec.fst) Primrec.snd)
  have hv := (Primrec.list_getD 0).comp htab hu
  have hstep : Primrec fun q : ℕ × ℕ ↦ stepChecked (ofNat (List ℕ) q.1.unpair.1.unpair.1)
      q.1.unpair.1.unpair.2 (ofNat (List ℕ) q.1.unpair.2) q.2 :=
    (Primrec.ite (Primrec.nat_lt.comp hu (Primrec.list_length.comp htab))
      (Primrec.ite (Primrec.eq.comp hv (.const 0)) (.const 0) (Primrec.succ.comp hv))
      (.const 1)).of_eq fun _ ↦ by simp only [stepChecked, consPrefixPacked, Nat.unpair_pair]
  have hlen := Primrec.succ.comp (Primrec.list_length.comp (pOfList.comp primrec_u2))
  exact (primrec_firstNonzero.comp
    (Primrec.list_map (Primrec.list_range.comp hlen) hstep.to₂)).of_eq fun _ ↦ rfl

private def candOutCode (aCode bCode n gCode k : ℕ) : ℕ :=
  let aTab := ofNat (List ℕ) aCode; let bTab := ofNat (List ℕ) bCode
  let gPref := ofNat (List ℕ) gCode
  let rawBs := (List.range k).map fun j ↦ checkedBaire bTab j gPref
  let bList := rawBs.map (· - 2)
  let rawAs := (List.range k).map fun k' ↦ checkedBaire aTab (encode (consPrefix n bList k')) gPref
  let rLast := checkedBaire aTab (encode (consPrefix n bList k)) gPref
  if (∀ r ∈ rawBs, 2 ≤ r) ∧ (∀ r ∈ rawAs, r = 2) ∧ 3 ≤ rLast then rLast - 2 else 0

private def candOutPacked (z : ℕ) : ℕ :=
  candOutCode z.unpair.1.unpair.1 z.unpair.1.unpair.2 z.unpair.2.unpair.1
    z.unpair.2.unpair.2.unpair.1 z.unpair.2.unpair.2.unpair.2

private lemma primrec_candOutPacked : Primrec candOutPacked := by
  have ha := primrec_u1.comp primrec_u1; have hb := primrec_u2.comp primrec_u1
  have hn := primrec_u1.comp primrec_u2; have hg := primrec_u1.comp (primrec_u2.comp primrec_u2)
  have hk := primrec_u2.comp (primrec_u2.comp primrec_u2)
  have hrawBs := Primrec.list_map (Primrec.list_range.comp hk)
    (primrec_checkedBairePacked.comp (pPair3 (hb.comp Primrec.fst) Primrec.snd
      (hg.comp Primrec.fst))).to₂
  have hbCode := Primrec.encode.comp
    (Primrec.list_map hrawBs (Primrec.nat_sub.comp Primrec.snd (.const 2)).to₂)
  have hqStep : Primrec fun q : ℕ × ℕ ↦ _ := primrec_checkedBairePacked.comp
    (pPair3 (ha.comp Primrec.fst) (primrec_consPrefixPacked.comp
      (pPair3 (hn.comp Primrec.fst) (hbCode.comp Primrec.fst) Primrec.snd)) (hg.comp Primrec.fst))
  have hrawAs := Primrec.list_map (Primrec.list_range.comp hk) hqStep.to₂
  have hrLast := hqStep.comp (Primrec.id.pair hk)
  have hc1 := (PrimrecPred.forall_mem_list (Primrec.nat_le.comp (.const 2) Primrec.id)).comp hrawBs
  have hc2 := (PrimrecPred.forall_mem_list (Primrec.eq.comp Primrec.id (.const 2))).comp hrawAs
  exact (Primrec.ite (hc1.and (hc2.and (Primrec.nat_le.comp (.const 3) hrLast)))
    (Primrec.nat_sub.comp hrLast (.const 2)) (.const 0)).of_eq fun _ ↦ by
    simp only [candOutPacked, candOutCode, checkedBairePacked, consPrefixPacked, Nat.unpair_pair,
      ofNat_encode, id_eq]

private def evalSCodeList (aTab bTab : List ℕ) (c : ℕ) : ℕ :=
  let l := ofNat (List ℕ) c
  if l.length = 0 then 0
  else firstNonzero ((List.range (l.tail.length + 1)).map
    (candOutCode (encode aTab) (encode bTab) (l.getD 0 0) (encode l.tail)))

private def evalSCodePacked (z : ℕ) : ℕ :=
  evalSCodeList (ofNat (List ℕ) z.unpair.1.unpair.1)
    (ofNat (List ℕ) z.unpair.1.unpair.2) z.unpair.2

private lemma primrec_evalSCodePacked : Primrec evalSCodePacked := by
  have hl := pOfList.comp primrec_u2; have htail := Primrec.list_tail.comp hl
  have hstep : Primrec fun q : ℕ × ℕ ↦ _ := primrec_candOutPacked.comp
    (pPair.comp (primrec_u1.comp Primrec.fst)
      (pPair.comp (((Primrec.list_getD 0).comp hl (.const 0)).comp Primrec.fst)
        (pPair.comp ((Primrec.encode.comp htail).comp Primrec.fst) Primrec.snd)))
  exact (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hl) (.const 0)) (.const 0)
    (primrec_firstNonzero.comp (Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp htail)))
      hstep.to₂))).of_eq fun _ ↦ by
    simp only [evalSCodePacked, evalSCodeList, candOutPacked, encode_ofNat, Nat.unpair_pair]

private def prefixLenBound (c : ℕ) : ℕ := (ofNat (List ℕ) c).tail.length

private lemma primrec_prefixLenBound : Primrec prefixLenBound :=
  Primrec.list_length.comp (Primrec.list_tail.comp pOfList)

private def evalSCode (α β : ℕ → ℕ) (c : ℕ) : ℕ :=
  evalSCodeList (prefixList α (prefixLenBound c)) (prefixList β (prefixLenBound c)) c

private def sStage1 (α : ℕ → ℕ) : ℕ → ℕ :=
  waitLenSeq prefixLenBound fun c bPref ↦ evalSCodeList (prefixList α (prefixLenBound c)) bPref c

private def stage1Len (d : ℕ) : ℕ :=
  let dl := ofNat (List ℕ) d; if dl.length = 0 then 0 else prefixLenBound (dl.getD 0 0)

/-- Primitive recursive sequence $\mathsf{s}_2 : \mathbb{N} \to \mathbb{N}$ for `KleeneSecond`. -/
def sSeq : ℕ → ℕ :=
  waitLenSeq stage1Len fun d aPref ↦
    let dl := ofNat (List ℕ) d
    if dl.length = 0 then 0
    else if dl.tail.length = prefixLenBound (dl.getD 0 0) then
      evalSCodeList aPref dl.tail (dl.getD 0 0) + 1
    else 0

/-- Primitive recursiveness of `KleeneSecond.sSeq`. -/
theorem primrec_sSeq : Primrec sSeq := by
  have hlen := Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp pOfList) (.const 0))
    (.const 0) (primrec_prefixLenBound.comp ((Primrec.list_getD 0).comp pOfList (.const 0)))
  have hdl : Primrec fun p : ℕ × List ℕ ↦ ofNat (List ℕ) p.1 := pOfList.comp Primrec.fst
  have hc := (Primrec.list_getD 0).comp hdl (.const 0); have hb := Primrec.list_tail.comp hdl
  have hev := primrec_evalSCodePacked.comp
    (pPair3 (Primrec.encode.comp Primrec.snd) (Primrec.encode.comp hb) hc)
  have hval : Primrec fun p : ℕ × List ℕ ↦
      if (ofNat (List ℕ) p.1).length = 0 then 0
      else if (ofNat (List ℕ) p.1).tail.length = prefixLenBound ((ofNat (List ℕ) p.1).getD 0 0) then
        evalSCodeList p.2 (ofNat (List ℕ) p.1).tail ((ofNat (List ℕ) p.1).getD 0 0) + 1
      else 0 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hdl) (.const 0)) (.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hb) (primrec_prefixLenBound.comp hc))
        (Primrec.succ.comp hev) (.const 0))).of_eq fun _ ↦ by
      simp only [evalSCodePacked, Nat.unpair_pair, ofNat_encode]
  exact primrec_waitLenSeq hlen hval

private lemma papp_ofSeq_sSeq (α : KleeneSecond) :
    papp (ofSeq sSeq) α = Part.some (ofSeq (sStage1 α.toSeq)) := by
  rw [sSeq, papp_waitLenSeq]; congr 2; ext d
  dsimp only [sStage1, waitLenSeq, stage1Len]; split_ifs <;> rfl

private lemma papp_sStage1 (α β : KleeneSecond) :
    papp (ofSeq (sStage1 α.toSeq)) β = Part.some (ofSeq (evalSCode α.toSeq β.toSeq)) :=
  papp_waitLenSeq _ _ _

private lemma checkedBaire_sound {δ γ : ℕ → ℕ} {B x L r : ℕ}
    (hr : checkedBaire (prefixList δ B) x (prefixList γ L) = r) (hge : 2 ≤ r) :
    baireOut δ (consSeq x γ) = Part.some (r - 2) := by
  obtain ⟨m, hmL, hfm, _, hmin⟩ := firstNonzero_map_range_pos (hr.symm ▸ Nat.zero_lt_of_lt hge)
  unfold checkedBaire at hr; rw [hr] at hfm; rw [length_prefixList] at hmL
  have hm_le := Nat.le_of_lt_succ hmL
  refine baireOut_eq_some_of_unique (k := m) ?_ fun j hj ↦ ?_
  · unfold stepChecked at hfm
    rw [consPrefix_prefixList x γ hm_le, ← prefixCode_def, length_prefixList] at hfm
    split_ifs at hfm with hu hv
    · omega
    · rw [getD_prefixList_of_lt δ hu 0] at hfm; omega
    · omega
  · have hj0 := hmin j hj; unfold stepChecked at hj0
    rw [consPrefix_prefixList x γ (le_trans (le_of_lt hj) hm_le), ← prefixCode_def,
      length_prefixList] at hj0
    by_cases hu : prefixCode (consSeq x γ) j < B
    · simp only [hu, ↓reduceIte, getD_prefixList_of_lt δ hu 0] at hj0
      by_cases hv : δ (prefixCode (consSeq x γ) j) = 0
      · exact hv
      · simp only [hv, ↓reduceIte] at hj0; omega
    · simp only [hu, ↓reduceIte] at hj0; omega

private lemma checkedBaire_complete {δ γ : ℕ → ℕ} {x y : ℕ}
    (hy : y ∈ baireOut δ (consSeq x γ)) :
    ∃ M : ℕ, ∀ {L : ℕ}, M ≤ L → checkedBaire (prefixList δ L) x (prefixList γ L) = y + 2 := by
  classical
  rcases hy with ⟨hdom, rfl⟩; let m₀ := Nat.find hdom
  have hp : 0 < δ (prefixCode (consSeq x γ) m₀) := Nat.find_spec hdom
  refine ⟨max m₀ ((Finset.range (m₀ + 1)).sup (fun m ↦ prefixCode (consSeq x γ) m) + 1),
    fun {L} hML ↦ ?_⟩
  have hm₀L := le_trans (le_max_left _ _) hML
  have hstep : ∀ m ≤ m₀, stepChecked (prefixList δ L) x (prefixList γ L) m =
      if δ (prefixCode (consSeq x γ) m) = 0 then 0 else δ (prefixCode (consSeq x γ) m) + 1 := by
    intro m hm
    have hu : prefixCode (consSeq x γ) m < L := lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ prefixCode (consSeq x γ) i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))) (le_trans (le_max_right _ _) hML)
    unfold stepChecked
    simp only [consPrefix_prefixList x γ (le_trans hm hm₀L), ← prefixCode_def, length_prefixList,
      hu, ↓reduceIte, getD_prefixList_of_lt δ hu 0]
  have hmL : m₀ < (prefixList γ L).length + 1 := by rw [length_prefixList]; omega
  unfold checkedBaire; rw [firstNonzero_map_range_eq hmL]
  · rw [hstep m₀ le_rfl]; have hm₀_eq : m₀ = Nat.find hdom := rfl; split_ifs with hv
    · omega
    · change δ (prefixCode (consSeq x γ) m₀) + 1 =
        δ (prefixCode (consSeq x γ) (Nat.find hdom)) - 1 + 2
      rw [← hm₀_eq]; omega
  · rw [hstep m₀ le_rfl]; split_ifs <;> omega
  · intro m' hm'; have := Nat.find_min hdom hm'
    rw [hstep m' (le_of_lt hm')]; split_ifs <;> omega

private lemma mem_papp_evalSCode {α β γ w : KleeneSecond}
    (hw : w ∈ (papp α γ).bind fun δ₁ ↦ (papp β γ).bind fun δ₂ ↦ papp δ₁ δ₂) :
    w ∈ papp (ofSeq (evalSCode α.toSeq β.toSeq)) γ := by
  classical
  simp only [Part.mem_bind_iff] at hw; rcases hw with ⟨δ₁, hδ₁, δ₂, hδ₂, hw'⟩
  rw [mem_papp_iff] at hδ₁ hδ₂ hw' ⊢; intro n; rw [← Part.eq_some_iff]
  let rawBs (L k : ℕ) := (List.range k).map fun j ↦
    checkedBaire (prefixList β.toSeq L) j (prefixList γ.toSeq L)
  let bLst (L k : ℕ) := (rawBs L k).map (· - 2)
  let candAt (L k : ℕ) := candOutCode (encode (prefixList α.toSeq L))
    (encode (prefixList β.toSeq L)) n (encode (prefixList γ.toSeq L)) k
  have hbList_eq : ∀ (L k : ℕ), (∀ r ∈ rawBs L k, 2 ≤ r) → bLst L k = prefixList δ₂.toSeq k := by
    intro L k hbOk; apply List.ext_getElem; · simp [bLst, rawBs]
    intro j hj₁ _; have hjk : j < k := by simpa [bLst, rawBs] using hj₁
    have hbo := checkedBaire_sound rfl (hbOk _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hjk, rfl⟩))
    simp only [bLst, rawBs, List.getElem_map, List.getElem_range, prefixList_def]
    exact Part.some_injective (hbo.symm.trans (Part.eq_some_iff.mpr (hδ₂ j)))
  have hq_eq : ∀ {bList : List ℕ} {K k' : ℕ}, bList = prefixList δ₂.toSeq K → k' ≤ K →
      encode (consPrefix n bList k') = prefixCode (consSeq n δ₂.toSeq) k' := fun hb hk' ↦ by
    simp only [hb, consPrefix_prefixList n δ₂.toSeq hk', prefixCode_def]
  have ha_at : ∀ {L K k' v : ℕ}, (∀ r ∈ rawBs L K, 2 ≤ r) → k' ≤ K →
      checkedBaire (prefixList α.toSeq L) (encode (consPrefix n (bLst L K) k'))
        (prefixList γ.toSeq L) = v → 2 ≤ v → δ₁ (prefixCode (consSeq n δ₂.toSeq) k') = v - 2 := by
    intro L K k' v hbOk hk' hcb hv
    have hbo := checkedBaire_sound hcb hv
    rw [← hq_eq (hbList_eq L K hbOk) hk']
    exact (Part.some_injective (hbo.symm.trans (Part.eq_some_iff.mpr (hδ₁ _)))).symm
  have hcand_sound : ∀ {L k v : ℕ}, candAt L k = v → 0 < v → v = w n + 1 := by
    intro L k v hcand hv; dsimp only [candAt, candOutCode] at hcand
    simp only [ofNat_encode] at hcand; split_ifs at hcand with hcond
    · rcases hcond with ⟨hbOk, haZero, hrLast⟩
      have ha_prev : ∀ k' < k, δ₁ (prefixCode (consSeq n δ₂.toSeq) k') = 0 := fun k' hk' ↦
        ha_at hbOk (le_of_lt hk') (haZero _ (List.mem_map.mpr ⟨k', List.mem_range.mpr hk', rfl⟩))
          (le_refl 2)
      have hval_k := ha_at hbOk le_rfl rfl (Nat.le_of_succ_le hrLast)
      have hrLast' : 3 ≤ checkedBaire (prefixList α.toSeq L)
          (encode (consPrefix n (bLst L k) k)) (prefixList γ.toSeq L) := hrLast
      have hcand' : checkedBaire (prefixList α.toSeq L)
          (encode (consPrefix n (bLst L k) k)) (prefixList γ.toSeq L) - 2 = v := hcand
      have hbo_out := baireOut_eq_some_of_unique
        (k := k) (y := δ₁ (prefixCode (consSeq n δ₂.toSeq) k) - 1) (by omega) ha_prev
      have hw_eq := Part.some_injective (hbo_out.symm.trans (Part.eq_some_iff.mpr (hw' n)))
      omega
    · omega
  refine baireOut_eq_some_of_all_pos ?_ fun k' hpos ↦ ?_
  · rcases hw' n with ⟨hdom_w, _⟩; let k₀ := Nat.find hdom_w
    have hk₀_pos : 0 < δ₁ (prefixCode (consSeq n δ₂.toSeq) k₀) := Nat.find_spec hdom_w
    have hk₀_min : ∀ k' < k₀, δ₁ (prefixCode (consSeq n δ₂.toSeq) k') = 0 := fun k' hk' ↦ by
      have := Nat.find_min hdom_w hk'; omega
    choose Mβ hMβ using fun j ↦ checkedBaire_complete (hδ₂ j)
    choose Mα hMα using fun k' ↦ checkedBaire_complete (hδ₁ (prefixCode (consSeq n δ₂.toSeq) k'))
    let L := max k₀ (max ((Finset.range k₀).sup Mβ) ((Finset.range (k₀ + 1)).sup Mα))
    refine ⟨L + 1, ?_⟩
    have hrawB_eq : ∀ j < k₀,
        checkedBaire (prefixList β.toSeq L) j (prefixList γ.toSeq L) = δ₂ j + 2 := fun j hj ↦
      hMβ j (le_trans (Finset.le_sup (f := Mβ) (Finset.mem_range.mpr hj))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hbOk₀ : ∀ r ∈ rawBs L k₀, 2 ≤ r := fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩; rw [hrawB_eq j (List.mem_range.mp hj)]; omega
    have hrawA_eq : ∀ k' ≤ k₀,
        checkedBaire (prefixList α.toSeq L) (encode (consPrefix n (bLst L k₀) k'))
          (prefixList γ.toSeq L) = δ₁ (prefixCode (consSeq n δ₂.toSeq) k') + 2 := fun k' hk' ↦ by
      rw [hq_eq (hbList_eq L k₀ hbOk₀) hk']
      exact hMα k' (le_trans (Finset.le_sup (f := Mα)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk')))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hc_pos : 0 < candAt L k₀ := by
      dsimp only [candAt, candOutCode]; simp only [ofNat_encode]; split_ifs with hcond
      · have hrk := hrawA_eq k₀ le_rfl; omega
      · exfalso; apply hcond; refine ⟨hbOk₀, fun r hr ↦ ?_, by rw [hrawA_eq k₀ le_rfl]; omega⟩
        rcases List.mem_map.mp hr with ⟨k', hk', rfl⟩; rw [List.mem_range] at hk'
        rw [hrawA_eq k' (le_of_lt hk'), hk₀_min k' hk']
    rw [prefixCode_def, prefixList_consSeq_succ]
    simp only [evalSCode, evalSCodeList, prefixLenBound, ofNat_encode, List.length_cons,
      Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero, List.tail_cons, length_prefixList]
    exact firstNonzero_pos_of_exists (Nat.lt_succ_of_le (le_max_left _ _)) hc_pos
  · cases k' with
    | zero => simp [evalSCode, evalSCodeList] at hpos
    | succ L =>
      rw [prefixCode_def, prefixList_consSeq_succ] at hpos ⊢
      simp only [evalSCode, evalSCodeList, prefixLenBound, ofNat_encode, List.length_cons,
        Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero, List.tail_cons, length_prefixList]
        at hpos ⊢
      obtain ⟨k, _, hck, hck_pos, _⟩ := firstNonzero_map_range_pos hpos
      rw [← hck]; exact hcand_sound rfl hck_pos

/-- Kleene's second partial combinatory algebra $\mathcal{K}_2$ on `KleeneSecond`. -/
instance instPartialCombinatoryAlgebra : PartialCombinatoryAlgebra KleeneSecond where
  papp := papp
  kComb := ofSeq kSeq
  sComb := ofSeq sSeq
  dom_papp_kComb α := by rw [papp_ofSeq_kSeq]; exact Part.some_dom _
  papp_kComb_papp α β := by rw [papp_ofSeq_kSeq, Part.bind_some, papp_kAppSeq]
  dom_papp_sComb α β := by rw [papp_ofSeq_sSeq, Part.bind_some, papp_sStage1]; exact Part.some_dom _
  mem_papp_sComb hw := by
    rw [papp_ofSeq_sSeq, Part.bind_some, papp_sStage1, Part.bind_some]; exact mem_papp_evalSCode hw

open PartialCombinatoryAlgebra hiding papp

lemma papp_eq (α β : KleeneSecond) : PartialCombinatoryAlgebra.papp α β = papp α β := rfl

/-- Constant-zero sequence $0^\omega$ in `KleeneSecond`, which diverges on every argument. -/
@[expose] def divergeElem : KleeneSecond := ofSeq fun _ ↦ 0

@[simp, grind =] theorem papp_divergeElem (β : KleeneSecond) :
    PartialCombinatoryAlgebra.papp divergeElem β = Part.none := by
  rw [Part.eq_none_iff']; simp [papp_eq, divergeElem]

/-- Strict partiality of `KleeneSecond`: application is not everywhere defined. -/
theorem exists_not_dom_papp : ∃ α β : KleeneSecond, ¬ (PartialCombinatoryAlgebra.papp α β).Dom :=
  ⟨divergeElem, divergeElem, by rw [papp_divergeElem]; exact Part.not_none_dom⟩

/-! #### Representation of Partial Continuous Maps with $G_\delta$ Domains -/

private lemma exists_prefixList_subset_of_isOpen {W : Set KleeneSecond} (hW : IsOpen W)
    {β : KleeneSecond} (hβ : β ∈ W) :
    ∃ k : ℕ, ∀ γ : KleeneSecond, prefixList γ.toSeq k = prefixList β.toSeq k → γ ∈ W := by
  rw [isOpen_induced_iff] at hW; obtain ⟨V, hV, rfl⟩ := hW
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hV β.toSeq hβ
  refine ⟨I.sup id + 1, fun γ hγ ↦ hsub fun i hi ↦ ?_⟩
  have hik : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hgi : γ.toSeq i = β.toSeq i := by
    rw [← getD_prefixList_of_lt γ.toSeq hik 0, hγ, getD_prefixList_of_lt β.toSeq hik 0]
  rw [hgi]; exact (hu i hi).2

/-- Every partial continuous map `F : D → KleeneSecond` on a $G_\delta$ domain `D` is represented
with exact domain `D` by partial application `papp α` of some `α : KleeneSecond`. -/
theorem exists_papp_eq_of_isGδ_continuous {D : Set KleeneSecond} (hD : IsGδ D)
    {F : D → KleeneSecond} (hF : Continuous F) :
    ∃ α : KleeneSecond, (∀ β : KleeneSecond, (PartialCombinatoryAlgebra.papp α β).Dom ↔ β ∈ D) ∧
      ∀ (β : KleeneSecond) (h : β ∈ D),
        PartialCombinatoryAlgebra.papp α β = Part.some (F ⟨β, h⟩) := by
  classical
  obtain ⟨U, hUopen, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hD
  let cyl (w : List ℕ) : Set KleeneSecond := {γ | prefixList γ.toSeq w.length = w}
  let ready (n : ℕ) (w : List ℕ) : Prop :=
    (cyl w ⊆ ⋂ m ≤ n, U m) ∧ ((⋂ m, U m) ∩ cyl w).Nonempty ∧
      ∃ y : ℕ, ∀ x : ↥(⋂ m, U m), x.val ∈ cyl w → (F x) n = y
  let αSeq (p : ℕ) : ℕ := match ofNat (List ℕ) p with
    | [] => 0 | n :: w => if h : ready n w then Classical.choose h.2.2 + 1 else 0
  have hval : ∀ (β : KleeneSecond) (hβ : β ∈ ⋂ m, U m) (n : ℕ),
      baireOut αSeq (consSeq n β.toSeq) = Part.some ((F ⟨β, hβ⟩) n) := fun β hβ n ↦ by
    have hcont_n : Continuous fun x : ↥(⋂ m, U m) ↦ (F x) n :=
      (continuous_apply n).comp (homeomorphSeq.continuous.comp hF)
    obtain ⟨V, hV_open, hV_eq⟩ :=
      isOpen_induced_iff.mp ((isOpen_discrete {(F ⟨β, hβ⟩) n}).preimage hcont_n)
    have hβV : β ∈ V := by
      change (⟨β, hβ⟩ : ↥(⋂ m, U m)) ∈ Subtype.val ⁻¹' V; rw [hV_eq]; exact Set.mem_singleton _
    have hβU : β ∈ ⋂ m ≤ n, U m := Set.mem_iInter₂.mpr fun m _ ↦ Set.mem_iInter.mp hβ m
    obtain ⟨k, hk⟩ := exists_prefixList_subset_of_isOpen
      (hV_open.inter ((Set.finite_le_nat n).isOpen_biInter fun m _ ↦ hUopen m)) ⟨hβV, hβU⟩
    have hready_k : ready n (prefixList β.toSeq k) :=
      ⟨fun γ hγ ↦ by dsimp only [cyl] at hγ; rw [length_prefixList] at hγ; exact (hk γ hγ).2,
        ⟨β, hβ, by simp [cyl]⟩, (F ⟨β, hβ⟩) n, fun x hx ↦ by
          dsimp only [cyl] at hx; rw [length_prefixList] at hx
          change x ∈ (fun z : ↥(⋂ m, U m) ↦ (F z) n) ⁻¹' {(F ⟨β, hβ⟩) n}
          rw [← hV_eq]; exact (hk x.val hx).1⟩
    refine baireOut_eq_some_of_all_pos ⟨k + 1, ?_⟩ fun j hj ↦ ?_
    · simp only [αSeq, ofNat_prefixCode, prefixList_consSeq_succ, hready_k, ↓reduceDIte]; omega
    · cases j with
      | zero => simp [αSeq] at hj
      | succ m =>
        simp only [αSeq, ofNat_prefixCode, prefixList_consSeq_succ] at hj ⊢
        split_ifs at hj ⊢ with hr <;> [have := Classical.choose_spec hr.2.2 ⟨β, hβ⟩ (by simp [cyl]);
          skip] <;> omega
  refine ⟨ofSeq αSeq, fun β ↦ ⟨fun hdom ↦ Set.mem_iInter.mpr fun n ↦ ?_,
    fun hβ n ↦ by rw [hval β hβ n]; exact Part.some_dom _⟩, fun β hβ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hdom n; cases j with
    | zero => simp [αSeq] at hj
    | succ m =>
      simp only [αSeq, ofNat_prefixCode, prefixList_consSeq_succ] at hj
      split_ifs at hj with hr
      · exact Set.mem_iInter₂.mp (hr.1 (by simp [cyl])) n le_rfl
      · omega
  · apply Part.eq_some_iff.mpr; rw [papp_eq, mem_papp_iff]
    intro n; rw [hval β hβ n]; exact Part.mem_some _

/-! ### Effective Baire Subalgebra and Function Representation in $\mathcal{K}_2$ -/

private lemma computable₂_prefixCode {β : ℕ → ℕ → ℕ} (hβ : Computable₂ β) :
    Computable₂ fun n k : ℕ ↦ prefixCode (β n) k := by
  have hrec : Computable fun p : ℕ × ℕ ↦ prefixList (β p.1) p.2 :=
    (Computable.nat_rec Computable.snd (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hβ.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).to₂).of_eq fun ⟨n, k⟩ ↦ by
      dsimp only; induction k with
      | zero => rfl
      | succ m ih =>
        rw [prefixList_def, List.range_succ, List.map_append, List.map_singleton, ← prefixList_def,
          ← ih]
  exact Computable.encode.comp₂ hrec.to₂

private lemma computable_of_forall_mem_baireOut {α : ℕ → ℕ} {β : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
    (hα : Computable α) (hβ : Computable₂ β) (hg : ∀ n : ℕ, g n ∈ baireOut α (β n)) :
    Computable g := by
  classical
  have hval := hα.comp₂ (computable₂_prefixCode hβ)
  let predPart : ℕ → ℕ →. Bool := fun n k ↦ Part.some (decide (0 < α (prefixCode (β n) k)))
  have hpred : Partrec₂ predPart :=
    ((Primrec.nat_lt.decide.to_comp.comp (.const 0) hval).to₂).partrec₂
  let searchK : ℕ →. ℕ := fun n ↦ Nat.rfind (predPart n)
  have hout : Partrec fun n : ℕ ↦ (searchK n).map fun k ↦ α (prefixCode (β n) k) - 1 :=
    (Partrec.rfind hpred).map (Primrec.nat_sub.to_comp.comp
      (hval.comp Computable.fst Computable.snd) (.const 1)).to₂
  refine hout.of_eq_tot fun n ↦ ?_
  rcases hg n with ⟨hdom, hget⟩; rw [← hget, Part.mem_map_iff]
  refine ⟨Nat.find hdom, ?_, rfl⟩; dsimp only [searchK]; rw [Nat.mem_rfind]
  exact ⟨by simp [predPart, Nat.find_spec hdom],
    fun {m} hm ↦ by simp [predPart, Nat.find_min hdom hm]⟩

/-- The effective Baire subalgebra $(\mathbb{N}^{\mathbb{N}})_{\mathrm{eff}}$ of `KleeneSecond`,
consisting of all total Turing-computable sequences `α : ℕ → ℕ`. -/
@[expose] def effectiveSubPCA : ElementarySubPCA KleeneSecond where
  carrier := {α : KleeneSecond | Computable α.toSeq}
  papp_mem' {α β w} hα hβ hw := by
    rw [papp_eq, mem_papp_iff] at hw
    exact computable_of_forall_mem_baireOut hα
      (computable₂_consSeq Computable.id (hβ.comp Computable.snd).to₂) hw
  kComb_mem' := primrec_kSeq.to_comp
  sComb_mem' := primrec_sSeq.to_comp

@[grind =] lemma mem_effectiveSubPCA_iff {α : KleeneSecond} :
    α ∈ effectiveSubPCA ↔ Computable α.toSeq := Iff.rfl

/-- Diagonal sequence $n \mapsto \varphi_n(n) + 1$ (when defined, else $0$) in Baire space. -/
noncomputable def diagSeq (n : ℕ) : ℕ := by
  classical exact if h : ((ofNatCode n).eval n).Dom then ((ofNatCode n).eval n).get h + 1 else 0

/-- Cantor diagonalization: `KleeneSecond.diagSeq` is not Turing-computable. -/
theorem not_computable_diagSeq : ¬ Computable diagSeq := by
  classical
  intro hd; obtain ⟨m, hm⟩ := KleeneFirst.computable_iff_exists_code_index.mp hd
  have hdom : ((ofNatCode m).eval m).Dom := by rw [hm m]; exact Part.some_dom _
  have hget := Part.mem_unique (Part.get_mem hdom) (Part.eq_some_iff.mp (hm m))
  have heq : diagSeq m = ((ofNatCode m).eval m).get hdom + 1 := by simp [diagSeq, hdom]
  omega

/-- Existence of an element of `KleeneSecond` outside `effectiveSubPCA`. -/
theorem exists_not_mem_effectiveSubPCA : ∃ α : KleeneSecond, α ∉ effectiveSubPCA :=
  ⟨ofSeq diagSeq, not_computable_diagSeq⟩

/-- Strict properness `effectiveSubPCA ≠ ⊤` in the lattice of elementary sub-PCAs. -/
theorem effectiveSubPCA_ne_top : effectiveSubPCA ≠ ⊤ := fun h ↦
  let ⟨α, hα⟩ := exists_not_mem_effectiveSubPCA; hα (h ▸ ElementarySubPCA.mem_top α)

/-! #### Curry Numeral Decoding, Encoding, and Function Representation in $\mathcal{K}_2$ -/

/-- Constant sequence $m \mapsto n$ in `KleeneSecond`. -/
@[expose] def constSeq (n : ℕ) : KleeneSecond := ofSeq fun _ ↦ n

@[simp, grind =] lemma constSeq_apply (n m : ℕ) : constSeq n m = n := rfl

@[simp] theorem constSeq_mem_effectiveSubPCA (n : ℕ) : constSeq n ∈ effectiveSubPCA :=
  Computable.const n

private def headDispatch (G : ℕ → KleeneSecond) : KleeneSecond :=
  ofSeq (waitLenSeq (fun _ ↦ 1) fun w bPref ↦ G (bPref.getD 0 0) w)

private lemma papp_headDispatch (G : ℕ → KleeneSecond) (β : KleeneSecond) :
    PartialCombinatoryAlgebra.papp (headDispatch G) β = Part.some (G (β 0)) := by
  rw [papp_eq, headDispatch, papp_waitLenSeq]; rfl

private lemma headDispatch_mem_effectiveSubPCA {G : ℕ → KleeneSecond}
    (hG : Computable₂ fun b w : ℕ ↦ G b w) : headDispatch G ∈ effectiveSubPCA := by
  rw [mem_effectiveSubPCA_iff]
  have hl : Computable fun p : ℕ ↦ ofNat (List ℕ) p := Computable.ofNat (List ℕ)
  have ht := Primrec.list_tail.to_comp.comp hl
  have h1 := Primrec.beq.to_comp.comp (Computable.list_length.comp hl) (.const 0)
  have h2 := Primrec.beq.to_comp.comp (Computable.list_length.comp ht) (.const 1)
  have hval := hG.comp ((Primrec.list_getD 0).to_comp.comp ht (.const 0))
    ((Primrec.list_getD 0).to_comp.comp hl (.const 0))
  refine (Computable.cond h1 (.const 0)
    (Computable.cond h2 (Computable.succ.comp hval) (.const 0))).of_eq fun _ ↦ ?_
  dsimp only [headDispatch, waitLenSeq]; simp only [Bool.cond_eq_ite, beq_iff_eq]

private def tailRecHelper (stepArgComb postComb : KleeneSecond) : PCATerm KleeneSecond 3 :=
  .app (.const postComb) (.app (.var 0) (.app (.const stepArgComb) (.var 1)))

private def tailRecComb (zVal testComb stepArgComb postComb : KleeneSecond) : KleeneSecond :=
  fixElem (abst₂ (.app (.app (.app (.app (.const testComb) (.var 1)) (.const (kApp zVal)))
    (.app (.app (.const (abst₃ (tailRecHelper stepArgComb postComb))) (.var 0)) (.var 1)))
    (.const iComb)))

private lemma tailRecComb_mem {zVal testComb stepArgComb postComb : KleeneSecond}
    (hz : zVal ∈ effectiveSubPCA) (ht : testComb ∈ effectiveSubPCA)
    (hs : stepArgComb ∈ effectiveSubPCA) (hp : postComb ∈ effectiveSubPCA) :
    tailRecComb zVal testComb stepArgComb postComb ∈ effectiveSubPCA := by
  have hh : abst₃ (tailRecHelper stepArgComb postComb) ∈ effectiveSubPCA :=
    abst₃_mem (by simp [tailRecHelper, hs, hp])
  exact fixElem_mem (abst₂_mem (by simp [hz, ht, hh]))

private lemma papp_tailRecComb_of_true {zVal testComb stepArgComb postComb x : KleeneSecond}
    (ht : PartialCombinatoryAlgebra.papp testComb x = Part.some trueComb) :
    PartialCombinatoryAlgebra.papp (tailRecComb zVal testComb stepArgComb postComb) x =
      Part.some zVal := by
  apply Part.eq_some_iff.mpr; apply mem_papp_fixElem; apply mem_papp₂_abst₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pappPart_some_some, papp_abst₃, papp_abst₃App₁,
    ht, papp_trueComb, papp_kApp, Part.mem_some_iff]

private lemma papp_tailRecComb_of_false {zVal testComb stepArgComb postComb x x' y w : KleeneSecond}
    (ht : PartialCombinatoryAlgebra.papp testComb x = Part.some falseComb)
    (hs : PartialCombinatoryAlgebra.papp stepArgComb x = Part.some x')
    (hrec : PartialCombinatoryAlgebra.papp (tailRecComb zVal testComb stepArgComb postComb) x' =
      Part.some y)
    (hp : PartialCombinatoryAlgebra.papp postComb y = Part.some w) :
    PartialCombinatoryAlgebra.papp (tailRecComb zVal testComb stepArgComb postComb) x =
      Part.some w := by
  apply Part.eq_some_iff.mpr; apply mem_papp_fixElem; apply mem_papp₂_abst₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pappPart_some_some, papp_abst₃, papp_abst₃App₁,
    ht, papp_falseComb, papp_iComb]; apply mem_papp_abst₃App₂
  have hf : fixElem _ = tailRecComb zVal testComb stepArgComb postComb := rfl
  rw [hf, tailRecHelper]
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, pappPart_some_some, hs, hrec, hp, Part.mem_some_iff]

/-- Effective combinator in `KleeneSecond` decoding `numeral n` to `constSeq n`. -/
def decodeNumeralComb : KleeneSecond :=
  tailRecComb (constSeq 0) isZeroComb predComb (headDispatch fun b ↦ constSeq (b + 1))

/-- Membership of `KleeneSecond.decodeNumeralComb` in `effectiveSubPCA`. -/
@[simp] theorem decodeNumeralComb_mem_effectiveSubPCA : decodeNumeralComb ∈ effectiveSubPCA :=
  tailRecComb_mem (constSeq_mem_effectiveSubPCA 0) (isZeroComb_mem effectiveSubPCA)
    (predComb_mem effectiveSubPCA)
    (headDispatch_mem_effectiveSubPCA (Computable.succ.comp Computable.fst).to₂)

/-- Decoding identity in `KleeneSecond`: `decodeNumeralComb` maps `numeral n` to `constSeq n`. -/
@[simp, grind =] theorem papp_decodeNumeralComb_numeral (n : ℕ) :
    PartialCombinatoryAlgebra.papp decodeNumeralComb (numeral n) = Part.some (constSeq n) := by
  induction n with
  | zero => exact papp_tailRecComb_of_true papp_isZeroComb_zero
  | succ k ih =>
    exact papp_tailRecComb_of_false (papp_isZeroComb_succ k) (papp_predComb_succ k) ih
      (papp_headDispatch _ _)

private def headTestComb : KleeneSecond :=
  headDispatch fun b ↦ if b = 0 then trueComb else falseComb

private lemma headTestComb_mem : headTestComb ∈ effectiveSubPCA := by
  apply headDispatch_mem_effectiveSubPCA
  have ht := mem_effectiveSubPCA_iff.mp (trueComb_mem effectiveSubPCA)
  have hf := mem_effectiveSubPCA_iff.mp (falseComb_mem effectiveSubPCA)
  have hc : Computable fun p : ℕ × ℕ ↦
      cond (p.1 == 0) ((trueComb : KleeneSecond) p.2) ((falseComb : KleeneSecond) p.2) :=
    Computable.cond (Primrec.beq.to_comp.comp Computable.fst (.const 0))
      (ht.comp Computable.snd) (hf.comp Computable.snd)
  exact Computable₂.mk (hc.of_eq fun ⟨_, _⟩ ↦ by
    dsimp only; simp only [Bool.cond_eq_ite, beq_iff_eq]; split_ifs <;> rfl)

/-- Effective combinator in `KleeneSecond` encoding any sequence `β` into `numeral (β 0)`. -/
def encodeNumeralComb : KleeneSecond :=
  tailRecComb (numeral 0) headTestComb (headDispatch fun b ↦ constSeq (b - 1)) succComb

/-- Membership of `KleeneSecond.encodeNumeralComb` in `effectiveSubPCA`. -/
@[simp] theorem encodeNumeralComb_mem_effectiveSubPCA : encodeNumeralComb ∈ effectiveSubPCA :=
  tailRecComb_mem (numeral_mem effectiveSubPCA 0) headTestComb_mem
    (headDispatch_mem_effectiveSubPCA ((Primrec.nat_sub.comp Primrec.fst (.const 1)).to_comp).to₂)
    (succComb_mem effectiveSubPCA)

/-- Encoding identity in `KleeneSecond`: `encodeNumeralComb` sends `β` to
`Part.some (numeral (β 0))`. -/
@[simp, grind =] theorem papp_encodeNumeralComb (β : KleeneSecond) :
    PartialCombinatoryAlgebra.papp encodeNumeralComb β = Part.some (numeral (β 0)) := by
  suffices ∀ (m : ℕ) (γ : KleeneSecond), γ 0 = m →
      PartialCombinatoryAlgebra.papp encodeNumeralComb γ = Part.some (numeral m) from
    this (β 0) β rfl
  intro m; induction m with
  | zero =>
    intro γ hγ; exact papp_tailRecComb_of_true (by simp [headTestComb, papp_headDispatch, hγ])
  | succ k ih =>
    intro γ hγ; refine papp_tailRecComb_of_false ?_ ?_ (ih (constSeq k) rfl)
      (papp_succComb_numeral k)
    · simp [headTestComb, papp_headDispatch, hγ]
    · rw [papp_headDispatch, hγ]; rfl

/-- Applying `encodeNumeralComb` to `consSeq n β` returns Curry numeral `numeral n`. -/
@[grind =] theorem papp_encodeNumeralComb_consSeq (n : ℕ) (β : ℕ → ℕ) :
    PartialCombinatoryAlgebra.papp encodeNumeralComb (ofSeq (consSeq n β)) =
      Part.some (numeral n) :=
  papp_encodeNumeralComb (ofSeq (consSeq n β))

/-- Applying `encodeNumeralComb` to the constant stream `constSeq n` returns `numeral n`. -/
@[grind =] theorem papp_encodeNumeralComb_constSeq (n : ℕ) :
    PartialCombinatoryAlgebra.papp encodeNumeralComb (constSeq n) = Part.some (numeral n) :=
  papp_encodeNumeralComb (constSeq n)

/-- Canonical realizer in `KleeneSecond` representing an arbitrary `g : ℕ → ℕ` on Curry numerals. -/
def natFunRealizer (g : ℕ → ℕ) : KleeneSecond :=
  bCombApp₂ encodeNumeralComb (bCombApp₂ (headDispatch fun b ↦ constSeq (g b)) decodeNumeralComb)

@[simp, grind =] theorem papp_natFunRealizer_numeral (g : ℕ → ℕ) (n : ℕ) :
    PartialCombinatoryAlgebra.papp (natFunRealizer g) (numeral n) = Part.some (numeral (g n)) := by
  apply Part.eq_some_iff.mpr
  refine mem_papp_bCombApp₂ (u := constSeq (g n))
    (mem_papp_bCombApp₂ (u := constSeq n) ?_ ?_) ?_
  · rw [papp_decodeNumeralComb_numeral]; exact Part.mem_some _
  · rw [papp_headDispatch]; exact Part.mem_some _
  · rw [papp_encodeNumeralComb_constSeq]; exact Part.mem_some _

/-- Every total function `g : ℕ → ℕ` is represented on Curry numerals in `KleeneSecond`. -/
theorem exists_realizer_natFun (g : ℕ → ℕ) :
    ∃ r : KleeneSecond, ∀ n : ℕ,
      PartialCombinatoryAlgebra.papp r (numeral n) = Part.some (numeral (g n)) :=
  ⟨natFunRealizer g, papp_natFunRealizer_numeral g⟩

/-- A total function `g : ℕ → ℕ` is represented on Curry numerals by an element of
`KleeneSecond.effectiveSubPCA` if and only if `g` is Turing-computable. -/
theorem exists_effective_realizer_natFun_iff {g : ℕ → ℕ} :
    (∃ r ∈ effectiveSubPCA, ∀ n : ℕ,
      PartialCombinatoryAlgebra.papp r (numeral n) = Part.some (numeral (g n))) ↔ Computable g := by
  refine ⟨fun ⟨r, hr_mem, hr⟩ ↦ ?_, fun hg ↦ ?_⟩
  · let fComb := bCombApp₂ decodeNumeralComb (bCombApp₂ r encodeNumeralComb)
    have hf_mem : fComb ∈ effectiveSubPCA :=
      bCombApp₂_mem decodeNumeralComb_mem_effectiveSubPCA
        (bCombApp₂_mem hr_mem encodeNumeralComb_mem_effectiveSubPCA)
    refine computable_of_forall_mem_baireOut hf_mem
      (computable₂_consSeq (.const 0) Computable.fst.to₂) fun n ↦ ?_
    have hmem : constSeq (g n) ∈ PartialCombinatoryAlgebra.papp fComb (constSeq n) :=
      mem_papp_bCombApp₂
        (mem_papp_bCombApp₂
          (by rw [papp_encodeNumeralComb_constSeq]; exact Part.mem_some _)
          (by rw [hr n]; exact Part.mem_some _))
        (by rw [papp_decodeNumeralComb_numeral]; exact Part.mem_some _)
    rw [papp_eq, mem_papp_iff] at hmem; exact hmem 0
  · exact ⟨natFunRealizer g, bCombApp₂_mem encodeNumeralComb_mem_effectiveSubPCA
      (bCombApp₂_mem (headDispatch_mem_effectiveSubPCA (hg.comp Computable.fst).to₂)
        decodeNumeralComb_mem_effectiveSubPCA), papp_natFunRealizer_numeral g⟩

end KleeneSecond

end Realizability

end

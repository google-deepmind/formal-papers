module

public import PaperLib.Computability.Complexity.DisjointCSPCombination
public import PaperLib.Logic.Temporal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# NP-Hardness of Essentially Unary $\omega$-Categorical CSPs

This module proves unconditionally under standard Lean axioms that if $M$ is a countably infinite
$\omega$-categorical relational structure of finite signature without constant endomorphisms whose
every polymorphism of arity $m \ge 1$ is essentially unary, then `StructureCSP L M` is `IsNPHard`
(Bodirsky Corollary 6.1.23).

## Main results

* `PaperLib.CSP.npHard_structureCSP_of_isEssentiallyUnary`: Bodirsky Corollary 6.1.23, proved via
  the Bodirsky–Nešetřil pp-definability characterization (`bodirsky_nesetril_iff`) and a
  polynomial-time reduction from monotone not-all-equal 3-SAT (`mnae3SATLanguage`).

## References

* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Corollary 6.1.23.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language _root_.Computability
open PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ModelTheory PaperLib.UniversalAlgebra

section EssentiallyUnaryHardness

private theorem ptFrameBits_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  have hblk : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ => [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  exact (papp ((plen (computableInPolyTime_id _)).build_flatMap_bool hblk)
    (pconst [false])).of_eq fun w => by
      simp only [frameBits, id_eq]; congr 1
      induction w with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]
        simpa using congrArg ([true, b] ++ ·) ih

private inductive NAE5Rel : ℕ → Type where
  | nae5 : NAE5Rel 5
  deriving DecidableEq

private abbrev NAE5Lang : Language.{0, 0} :=
  ⟨fun _ => Empty, NAE5Rel⟩

private instance : NAE5Lang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym NAE5Lang) := by
  let f : AtomSym NAE5Lang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .nae5 => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable def encNAE5Atom : AtomSym NAE5Lang ↪ List Bool :=
  ⟨fun
    | .falsum => [false]
    | .eq => [true]
    | .rel _ .nae5 => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

/-- **NP-hardness from essentially unary polymorphism clones (Bodirsky Corollary 6.1.23).**
If `M` is a countably infinite $\omega$-categorical relational structure of finite signature
without constant endomorphisms whose every polymorphism of arity `m ≥ 1` is essentially unary,
then `StructureCSP L M` is `IsNPHard`. -/
theorem npHard_structureCSP_of_isEssentiallyUnary {L : Language.{0, 0}}
    [L.IsRelational] [Finite (AtomSym L)] {M : Type} [Infinite M] [L.Structure M]
    (enc : AtomSym L ↪ List Bool)
    (hcat : IsOmegaCategorical L M)
    (hconst : ¬HasConstantEndomorphism L M)
    (hunary : ∀ (m : ℕ), 1 ≤ m → ∀ f : (Fin m → M) → M,
      IsStructurePolymorphism L f → IsEssentiallyUnary f) :
    IsNPHard (encCSP enc encNat) (StructureCSP L M) := by
  classical
  have _ : Countable (Σ l, L.Relations l) := by
    have : Finite (Σ l, L.Relations l) :=
      Finite.of_injective (fun p : Σ l, L.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let IsEnd (e : M → M) : Prop :=
    IsStructurePolymorphism L (fun u : Fin 1 → M => e (u 0))
  have hEnd_id : IsEnd id := by
    change IsStructurePolymorphism L (fun u : Fin 1 → M => u 0)
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows; exact hrows 0
  have hEnd_comp : ∀ {e₁ e₂ : M → M}, IsEnd e₁ → IsEnd e₂ → IsEnd (e₂ ∘ e₁) := by
    intro e₁ e₂ h1 h2
    change IsStructurePolymorphism L _ at h1 h2 ⊢
    rw [isStructurePolymorphism_iff_forall_rel] at h1 h2 ⊢
    intro k r rows hrows
    exact h2 r (fun _ => fun i => e₁ (rows 0 i)) (fun _ => h1 r rows hrows)
  have hex_pair : ∃ a₀ b₀ : M, ∀ e : M → M, IsEnd e → e a₀ ≠ e b₀ := by
    by_contra hall
    push Not at hall
    have hcollapse : ∀ S : Finset M, S.Nonempty →
        ∃ e : M → M, IsEnd e ∧ ∃ c : M, ∀ x ∈ S, e x = c := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a T ha ih =>
        intro _
        by_cases hT : T.Nonempty
        · obtain ⟨e₁, he₁, c₁, hc₁⟩ := ih hT
          obtain ⟨e₂, he₂, hcol⟩ := hall (e₁ a) c₁
          refine ⟨e₂ ∘ e₁, hEnd_comp he₁ he₂, e₂ c₁, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hcol
          · exact congrArg e₂ (hc₁ x hxT)
        · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
          exact ⟨id, hEnd_id, a, fun x hx => by simp [Finset.mem_singleton.mp hx]⟩
    let _ : Fintype (AtomSym L) := Fintype.ofFinite (AtomSym L)
    let tupOf (s : AtomSym L) : Finset M :=
      match s with
      | .falsum => ∅
      | .eq => ∅
      | .rel k r =>
        if h : ∃ x : Fin k → M, Structure.RelMap r x then
          Finset.univ.image h.choose
        else ∅
    let S : Finset M := insert (Classical.arbitrary M) (Finset.univ.biUnion tupOf)
    obtain ⟨e, he, c, hc⟩ := hcollapse S (Finset.insert_nonempty _ _)
    apply hconst
    refine ⟨c, ?_⟩
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    have hex : ∃ x : Fin k → M, Structure.RelMap r x := ⟨rows 0, hrows 0⟩
    have hrel := (isStructurePolymorphism_iff_forall_rel.mp he) r (fun _ => hex.choose)
      (fun _ => hex.choose_spec)
    have hconst_eq : (fun i : Fin k => e (hex.choose i)) = (fun _ : Fin k => c) := by
      ext i
      apply hc
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.rel k r, Finset.mem_univ _, ?_⟩)
      simp only [tupOf, hex, ↓reduceDIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact hconst_eq ▸ hrel
  obtain ⟨a₀, b₀, hab_ne⟩ := hex_pair
  let R_nae5 : Set (Fin 5 → M) :=
    {w | ∃ e : M → M, IsEnd e ∧ ∃ p q r : Bool, ¬(p = q ∧ q = r) ∧
      w = fun i => e (![if p then b₀ else a₀, if q then b₀ else a₀,
        if r then b₀ else a₀, a₀, b₀] i)}
  have hR_pp : IsPPDefinable L M R_nae5 := by
    rw [bodirsky_nesetril_iff hcat]
    intro m hm f hf rows hrows
    obtain ⟨j₀, g, hfg⟩ := (isEssentiallyUnary_iff_exists_coord hm).mp (hunary m hm f hf)
    have hg_end : IsEnd g := by
      change IsStructurePolymorphism L _
      rw [isStructurePolymorphism_iff_forall_rel] at hf ⊢
      intro k r rs hrs
      have h := hf r (fun _ => rs 0) (fun _ => hrs 0)
      have heq : (fun i : Fin k => f (fun _ => rs 0 i)) = (fun i : Fin k => g (rs 0 i)) :=
        funext fun i => hfg _
      exact heq ▸ h
    obtain ⟨e, he, p, q, r, hnae, hw⟩ := hrows j₀
    refine ⟨g ∘ e, hEnd_comp he hg_end, p, q, r, hnae, ?_⟩
    ext i
    rw [hfg, hw]
    rfl
  let _ : NAE5Lang.Structure M :=
    { funMap := fun fn => isEmptyElim fn
      RelMap := fun | .nae5, x => x ∈ R_nae5 }
  have hpp_red : PolyTimeManyOneReducible (encCSP encNAE5Atom encNat) (encCSP enc encNat)
      (StructureCSP NAE5Lang M) (StructureCSP L M) :=
    polyTimeReducible_of_ppDef encNAE5Atom enc fun k r => by
      cases r
      obtain ⟨φ, hφ⟩ := hR_pp
      exact ⟨φ, fun x => by change x ∈ R_nae5 ↔ _; rw [hφ]; rfl⟩
  let compile (Φ : MNAE3SATInstance) : CSP (AtomSym NAE5Lang) ℕ :=
    Φ.clauses.map fun c => ⟨.rel 5 .nae5, [c.1.val + 2, c.2.1.val + 2, c.2.2.val + 2, 0, 1]⟩
  have hcomp_poly : ComputableInPolyTime encodeMNAE3 (encCSP encNAE5Atom encNat) compile := by
    have hFrameNat : ∀ {f : MNAE3SATInstance × ℕ → ℕ},
        ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) unaryUnit f →
        ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit) (id : List Bool → List Bool)
          (fun p => frameBits (encodeBinaryNat (f p))) := fun hf =>
      ((hf.comp computableInPolyTime_unary_to_bin).comp
        computableInPolyTime_encodeBinaryNat_raw).comp ptFrameBits_raw
    have hv1 := hFrameNat (padd computableInPolyTime_clauseVar1_mnae3 (pconst 2))
    have hv2 := hFrameNat (padd computableInPolyTime_clauseVar2_mnae3 (pconst 2))
    have hv3 := hFrameNat (padd computableInPolyTime_clauseVar3_mnae3 (pconst 2))
    have hrelBits : ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit)
        (id : List Bool → List Bool)
        (fun _ => frameBits (encNAE5Atom (.rel 5 .nae5))) := pconst _
    have htailBits : ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit)
        (id : List Bool → List Bool)
        (fun _ => frameBits (encodeBinaryNat 0) ++ frameBits (encodeBinaryNat 1)) := pconst _
    have hcell : ComputableInPolyTime (encodeProdList encodeMNAE3 unaryUnit)
        (id : List Bool → List Bool)
        (fun p => frameBits (frameBits (encNAE5Atom (.rel 5 .nae5)) ++
          (frameBits (encodeBinaryNat ((p.1.clauses[p.2]?.map fun c => c.1.val).getD 0 + 2)) ++
          (frameBits (encodeBinaryNat ((p.1.clauses[p.2]?.map fun c => c.2.1.val).getD 0 + 2)) ++
          (frameBits (encodeBinaryNat ((p.1.clauses[p.2]?.map fun c => c.2.2.val).getD 0 + 2)) ++
          (frameBits (encodeBinaryNat 0) ++ frameBits (encodeBinaryNat 1))))))) :=
      (papp hrelBits (papp hv1 (papp hv2 (papp hv3 htailBits)))).comp ptFrameBits_raw
    refine computableInPolyTime_of_encode_eq
      (computableInPolyTime_numClauses_mnae3.build_flatMap_bool hcell) fun Φ => ?_
    dsimp only [Function.comp_apply, id_eq]
    have hEncRow : ∀ c : MNAE3Clause Φ.numVars,
        frameBits (encConstraint encNAE5Atom encNat
          ⟨.rel 5 .nae5, [c.1.val + 2, c.2.1.val + 2, c.2.2.val + 2, 0, 1]⟩) =
        frameBits (frameBits (encNAE5Atom (.rel 5 .nae5)) ++
          (frameBits (encodeBinaryNat (c.1.val + 2)) ++
          (frameBits (encodeBinaryNat (c.2.1.val + 2)) ++
          (frameBits (encodeBinaryNat (c.2.2.val + 2)) ++
          (frameBits (encodeBinaryNat 0) ++ frameBits (encodeBinaryNat 1)))))) := fun c => by
      simp only [encConstraint_apply, encPair_apply, encList_cons, encList_nil, encNat_apply,
        List.append_nil]
    have hFlat : ∀ l : List (MNAE3Clause Φ.numVars),
        encCSP encNAE5Atom encNat (l.map fun c =>
          ⟨.rel 5 .nae5, [c.1.val + 2, c.2.1.val + 2, c.2.2.val + 2, 0, 1]⟩) =
        (List.range l.length).flatMap fun j =>
          frameBits (frameBits (encNAE5Atom (.rel 5 .nae5)) ++
            (frameBits (encodeBinaryNat ((l[j]?.map fun c => c.1.val).getD 0 + 2)) ++
            (frameBits (encodeBinaryNat ((l[j]?.map fun c => c.2.1.val).getD 0 + 2)) ++
            (frameBits (encodeBinaryNat ((l[j]?.map fun c => c.2.2.val).getD 0 + 2)) ++
            (frameBits (encodeBinaryNat 0) ++ frameBits (encodeBinaryNat 1)))))) := fun l => by
      induction l with
      | nil => simp [encCSP]
      | cons c cs ih =>
        rw [List.map_cons, encCSP, encList_cons, List.length_cons, List.range_succ_eq_map,
          List.flatMap_cons, List.flatMap_map, hEncRow c]
        exact congrArg (_ ++ ·) ih
    exact hFlat Φ.clauses
  have hnae_red : PolyTimeManyOneReducible encodeMNAE3 (encCSP encNAE5Atom encNat)
      mnae3SATLanguage (StructureCSP NAE5Lang M) := by
    refine polyTimeManyOneReducible_iff.mpr ⟨compile, hcomp_poly, fun Φ => ?_⟩
    rw [mem_mnae3SATLanguage_iff, MNAE3SATInstance.isFeasible_iff, mem_structureCSP_iff]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
      · let σ : ℕ → M := fun n =>
          if n = 0 then a₀
          else if n = 1 then b₀
          else if h : n - 2 < Φ.numVars then (if τ ⟨n - 2, h⟩ then b₀ else a₀)
          else a₀
        have hσ0 : σ 0 = a₀ := rfl
        have hσ1 : σ 1 = b₀ := rfl
        have hσvar : ∀ v : Fin Φ.numVars, σ (v.val + 2) = if τ v then b₀ else a₀ := fun v => by
          have hne0 : v.val + 2 ≠ 0 := by omega
          have hne1 : v.val + 2 ≠ 1 := by omega
          have hlt : v.val + 2 - 2 < Φ.numVars := by omega
          simp only [σ, hne0, hne1, ↓reduceIte, hlt, ↓reduceDIte]
          have hfin : (⟨v.val + 2 - 2, hlt⟩ : Fin Φ.numVars) = v :=
            Fin.ext (show v.val + 2 - 2 = v.val by omega)
          rw [hfin]
        refine ⟨σ, fun c hc => ?_⟩
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
        refine ⟨rfl, id, hEnd_id, τ cl.1, τ cl.2.1, τ cl.2.2,
          MNAE3Clause.satisfies_iff.mp (hτ cl hcl), ?_⟩
        ext i; fin_cases i <;> simp [hσ0, hσ1, hσvar]
    · rintro ⟨_, σ, hσ⟩
      let τ : Fin Φ.numVars → Bool := fun v => decide (σ (v.val + 2) = σ 1)
      refine ⟨τ, fun cl hcl => MNAE3Clause.satisfies_iff.mpr ?_⟩
      have hc := hσ ⟨.rel 5 .nae5, [cl.1.val + 2, cl.2.1.val + 2, cl.2.2.val + 2, 0, 1]⟩
        (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
      obtain ⟨_, e, he, p, q, r, hnae, hw⟩ := hc
      have h3 : σ 0 = e a₀ := congrFun hw 3
      have h4 : σ 1 = e b₀ := congrFun hw 4
      have hne : σ 0 ≠ σ 1 := by rw [h3, h4]; exact hab_ne e he
      have hval : ∀ (v : Fin Φ.numVars) (b : Bool),
          σ (v.val + 2) = e (if b then b₀ else a₀) → τ v = b := fun v b heq => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          simp [τ, heq, ← h3, hne]
        · simp only [↓reduceIte] at heq
          simp [τ, heq, ← h4]
      rw [hval cl.1 p (congrFun hw 0), hval cl.2.1 q (congrFun hw 1),
        hval cl.2.2 r (congrFun hw 2)]
      exact hnae
  exact IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_mnae3.trans hnae_red).trans hpp_red)

end EssentiallyUnaryHardness

end PaperLib.CSP

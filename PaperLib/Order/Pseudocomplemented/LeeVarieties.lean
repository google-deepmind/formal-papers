module

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.Order.Pseudocomplemented.Distributive

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.PrimeSeparator
import Mathlib.Order.Zorn

/-!
# Lee Algebras and Lee's Classification of Distributive $p$-Algebra Subvarieties

Lee algebras $\overline{\mathbf{B}}_n$ and Lee's equational representation theorem for the
chain of varieties $\mathsf{Pa}_n$ of distributive pseudocomplemented lattices (distributive
$p$-algebras):

1. **Lee Algebras $\overline{\mathbf{B}}_n$ (`ComplPseudocomplementedLattice.LeeAlgebra`)**:
   The finite distributive $p$-algebras `LeeAlgebra n := WithTop (Finset (Fin n))` (isomorphic to
   $\mathbf{2}^n \oplus \mathbf{1}$ for $n \ge 1$ and $\mathbf{2}$ for $n = 0$), with canonical
   embeddings `LeeAlgebra.embedOfLE` for $m \le n$.
2. **Lee Varieties $\mathsf{Pa}_n$ and Lee's Theorem (`FirstOrder.Language.leeVariety`)**:
   Lee's identities `leeEquation n`, varieties `leeVariety n`, bundled classes
   `leeVarietyClass n`, satisfaction for $m \le n$ (`leeAlgebra_satisfies_leeEquation_of_le`),
   refutation for $m < n$ (`not_leeAlgebra_satisfies_leeEquation_of_lt`), and **Lee's Theorem**
   (`models_leeVariety_iff_mem_classS_classP`, `models_leeVariety_iff_mem_classHSP`, and
   universe-polymorphic `models_leeVariety_iff_mem_classS_classP_ulift`,
   `models_leeVariety_iff_mem_classHSP_ulift`).

## Main declarations

- `ComplPseudocomplementedLattice.LeeAlgebra`, `ComplPseudocomplementedLattice.LeeAlgebra.ofFinset`,
  `ComplPseudocomplementedLattice.LeeAlgebra.embedOfLE`,
  `ComplPseudocomplementedLattice.LeeAlgebra.card_leeAlgebra`
- `FirstOrder.Language.leeEquationSucc`, `FirstOrder.Language.leeEquation`,
  `FirstOrder.Language.leeVariety`, `FirstOrder.Language.leeVarietyClass`,
  `FirstOrder.Language.leeAlgebra_satisfies_leeEquation_of_le`,
  `FirstOrder.Language.leeAlgebra_models_leeVariety`,
  `FirstOrder.Language.not_leeAlgebra_satisfies_leeEquation_of_lt`,
  `FirstOrder.Language.models_leeVariety_iff_mem_classS_classP`,
  `FirstOrder.Language.models_leeVariety_iff_mem_classHSP`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory PaperLib

universe u v w w'

/-! ### Lee Algebras $\overline{\mathbf{B}}_n$ -/

namespace ComplPseudocomplementedLattice

/-- The $n$-th Lee algebra
$\overline{\mathbf{B}}_n = \mathrm{WithTop}(\mathcal{P}(\mathrm{Fin}\,n))$
(isomorphic to $\mathbf{2}^n \oplus \mathbf{1}$ for $n \ge 1$ and to $\mathbf{2}$ for $n = 0$). -/
def LeeAlgebra (n : ℕ) : Type := WithTop (Finset (Fin n))

namespace LeeAlgebra

open FirstOrder.Language

instance instDistribLattice (n : ℕ) : DistribLattice (LeeAlgebra n) :=
  inferInstanceAs (DistribLattice (WithTop (Finset (Fin n))))

instance instBoundedOrder (n : ℕ) : BoundedOrder (LeeAlgebra n) :=
  inferInstanceAs (BoundedOrder (WithTop (Finset (Fin n))))

instance instFintype (n : ℕ) : Fintype (LeeAlgebra n) :=
  inferInstanceAs (Fintype (Option (Finset (Fin n))))

instance instDecidableEq (n : ℕ) : DecidableEq (LeeAlgebra n) :=
  inferInstanceAs (DecidableEq (WithTop (Finset (Fin n))))

instance instNontrivial (n : ℕ) : Nontrivial (LeeAlgebra n) :=
  inferInstanceAs (Nontrivial (WithTop (Finset (Fin n))))

/-- Canonical injection `Finset (Fin n) → LeeAlgebra n`. -/
def ofFinset {n : ℕ} (s : Finset (Fin n)) : LeeAlgebra n := (s : WithTop (Finset (Fin n)))

/-- Eliminator for `LeeAlgebra n` splitting into `⊤` and `ofFinset s`. -/
@[elab_as_elim]
protected def recTopCoe {n : ℕ} {motive : LeeAlgebra n → Sort*}
    (top : motive ⊤) (coe : ∀ s : Finset (Fin n), motive (ofFinset s)) (x : LeeAlgebra n) :
    motive x :=
  Option.rec top coe x

@[simp] theorem recTopCoe_top {n : ℕ} {motive : LeeAlgebra n → Sort*}
    (top : motive ⊤) (coe : ∀ s : Finset (Fin n), motive (ofFinset s)) :
    LeeAlgebra.recTopCoe top coe ⊤ = top := rfl

@[simp] theorem recTopCoe_ofFinset {n : ℕ} {motive : LeeAlgebra n → Sort*}
    (top : motive ⊤) (coe : ∀ s : Finset (Fin n), motive (ofFinset s)) (s : Finset (Fin n)) :
    LeeAlgebra.recTopCoe top coe (ofFinset s) = coe s := rfl

@[simp, grind =] theorem ofFinset_empty (n : ℕ) : ofFinset (∅ : Finset (Fin n)) = ⊥ := rfl

@[simp, grind =] theorem ofFinset_inj {n : ℕ} {s t : Finset (Fin n)} :
    ofFinset s = ofFinset t ↔ s = t := WithTop.coe_inj

@[simp, grind =] theorem ofFinset_le_ofFinset {n : ℕ} {s t : Finset (Fin n)} :
    ofFinset s ≤ ofFinset t ↔ s ⊆ t := WithTop.coe_le_coe

@[simp, grind =] theorem ofFinset_lt_ofFinset {n : ℕ} {s t : Finset (Fin n)} :
    ofFinset s < ofFinset t ↔ s ⊂ t := WithTop.coe_lt_coe

@[simp] theorem ofFinset_ne_top {n : ℕ} (s : Finset (Fin n)) : ofFinset s ≠ ⊤ :=
  WithTop.coe_ne_top

@[simp] theorem top_ne_ofFinset {n : ℕ} (s : Finset (Fin n)) : (⊤ : LeeAlgebra n) ≠ ofFinset s :=
  WithTop.top_ne_coe

@[simp, grind =] theorem ofFinset_sup {n : ℕ} (s t : Finset (Fin n)) :
    ofFinset (s ∪ t) = ofFinset s ⊔ ofFinset t := rfl

@[simp, grind =] theorem ofFinset_inf {n : ℕ} (s t : Finset (Fin n)) :
    ofFinset (s ∩ t) = ofFinset s ⊓ ofFinset t := rfl

@[simp] theorem ofFinset_finsetSup {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Finset (Fin n)) :
    ofFinset (S.sup f) = S.sup fun i ↦ ofFinset (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a t _ ih => simp [ih]

/-- Pseudocomplement operation on `LeeAlgebra n`: `⊤ᶜ = ⊥`, `(ofFinset ∅)ᶜ = ⊤`, and
`(ofFinset s)ᶜ = ofFinset sᶜ` for `s ≠ ∅`. -/
instance instCompl (n : ℕ) : Compl (LeeAlgebra n) where
  compl := LeeAlgebra.recTopCoe ⊥ fun s ↦ if s = ∅ then ⊤ else ofFinset sᶜ

theorem compl_ofFinset {n : ℕ} (s : Finset (Fin n)) :
    (ofFinset s)ᶜ = if s = ∅ then ⊤ else ofFinset sᶜ := rfl

theorem compl_top (n : ℕ) : (⊤ : LeeAlgebra n)ᶜ = ⊥ := rfl

theorem compl_bot (n : ℕ) : (⊥ : LeeAlgebra n)ᶜ = ⊤ := rfl

@[simp] theorem compl_ofFinset_of_ne_empty {n : ℕ} {s : Finset (Fin n)} (hs : s ≠ ∅) :
    (ofFinset s)ᶜ = ofFinset sᶜ := ite_eq_right fun h ↦ absurd h hs

theorem compl_singleton {n : ℕ} (i : Fin n) :
    (ofFinset ({i} : Finset (Fin n)))ᶜ = ofFinset ({i}ᶜ) :=
  compl_ofFinset_of_ne_empty (Finset.singleton_nonempty i).ne_empty

instance instComplPseudocomplementedLattice (n : ℕ) :
    ComplPseudocomplementedLattice (LeeAlgebra n) where
  inf_eq_bot_iff_le_compl x y := by
    induction x using LeeAlgebra.recTopCoe with
    | top => simp [compl_top]
    | coe s =>
      by_cases hs : s = ∅
      · subst hs; simp [compl_bot]
      · rw [compl_ofFinset_of_ne_empty hs]
        induction y using LeeAlgebra.recTopCoe with
        | top =>
          rw [inf_top_eq, ← ofFinset_empty, ofFinset_inj, top_le_iff]
          exact ⟨fun h ↦ absurd h hs, fun h ↦ absurd h (ofFinset_ne_top _)⟩
        | coe t =>
          rw [← ofFinset_inf, ← ofFinset_empty, ofFinset_inj, ofFinset_le_ofFinset,
            Finset.subset_compl_iff_disjoint_left, Finset.disjoint_iff_inter_eq_empty,
            Finset.inter_comm]

instance instPAlgStructure (n : ℕ) : pAlgLanguage.Structure (LeeAlgebra n) :=
  pAlgStructure (LeeAlgebra n)

/-- Cardinality of `LeeAlgebra n` is `2 ^ n + 1`. -/
@[simp] theorem card_leeAlgebra (n : ℕ) : Fintype.card (LeeAlgebra n) = 2 ^ n + 1 := by
  have h : Fintype.card (LeeAlgebra n) = Fintype.card (Option (Finset (Fin n))) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, Fintype.card_finset, Fintype.card_fin]

/-- Canonical `pAlgLanguage`-embedding `LeeAlgebra m ↪[pAlgLanguage] LeeAlgebra n` for `m ≤ n`. -/
def embedOfLE {m n : ℕ} (hmn : m ≤ n) :
    FirstOrder.Language.Embedding pAlgLanguage (LeeAlgebra m) (LeeAlgebra n) := by
  by_cases hm : m = 0
  · subst hm
    let φ : PAlgHom (LeeAlgebra 0) (LeeAlgebra n) :=
      { toFun := LeeAlgebra.recTopCoe ⊤ fun _ ↦ ⊥
        map_sup' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe <;> rfl
        map_inf' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe <;> rfl
        map_bot' := rfl
        map_compl' := fun a ↦ by
          induction a using LeeAlgebra.recTopCoe with
          | top => exact (compl_top n).symm
          | coe s => obtain rfl : s = ∅ := Subsingleton.elim s ∅; exact (compl_bot n).symm }
    exact φ.toLanguageEmbedding fun a b hab ↦ by
      induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe <;>
        first | rfl | exact absurd hab (top_ne_ofFinset _) | exact absurd hab (ofFinset_ne_top _) |
          exact congrArg ofFinset (Subsingleton.elim _ _)
  · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    let block : Fin m → Finset (Fin n) := fun i ↦
      if i.val + 1 < m then {⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩}
      else Finset.univ.filter fun k : Fin n ↦ m - 1 ≤ k.val
    have hblock_ne : ∀ i : Fin m, (block i).Nonempty := fun i ↦ by
      dsimp only [block]; split_ifs
      · exact ⟨_, Finset.mem_singleton_self _⟩
      · exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hblock_disj : ∀ {i j : Fin m}, i ≠ j → Disjoint (block i) (block j) := fun {i j} hij ↦ by
      rw [Finset.disjoint_left]; intro k hki hkj; dsimp only [block] at hki hkj
      split_ifs at hki hkj
      · rw [Finset.mem_singleton] at hki hkj
        exact hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hki.symm.trans hkj)))
      · rw [Finset.mem_singleton] at hki; rw [Finset.mem_filter] at hkj
        have hval : k.val = i.val := congrArg Fin.val hki; have hkj2 : m - 1 ≤ k.val := hkj.2; omega
      · rw [Finset.mem_filter] at hki; rw [Finset.mem_singleton] at hkj
        have hval : k.val = j.val := congrArg Fin.val hkj; have hki2 : m - 1 ≤ k.val := hki.2; omega
      · exact hij (Fin.ext (by omega))
    have hblock_cover : (Finset.univ : Finset (Fin m)).biUnion block = Finset.univ := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_cases hk : k.val < m - 1
      · refine ⟨⟨k.val, by omega⟩, ?_⟩
        dsimp only [block]; split_ifs <;> [exact Finset.mem_singleton_self _; omega]
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        dsimp only [block]
        split_ifs <;> [omega; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩]
    let f : Finset (Fin m) → Finset (Fin n) := fun S ↦ S.biUnion block
    have hf_inj : Function.Injective f := fun S T hST ↦ by
      ext i
      have hi : ∀ U : Finset (Fin m), i ∈ U ↔ block i ⊆ f U := fun U ↦
        ⟨fun hiU ↦ Finset.subset_biUnion_of_mem block hiU, fun hsub ↦ by
          obtain ⟨k, hk⟩ := hblock_ne i; obtain ⟨j, hjU, hkj⟩ := Finset.mem_biUnion.mp (hsub hk)
          by_cases hij : i = j
          · exact hij ▸ hjU
          · exact False.elim ((Finset.disjoint_left.mp (hblock_disj hij)) hk hkj)⟩
      rw [hi S, hi T, hST]
    have hf_compl : ∀ S : Finset (Fin m), f Sᶜ = (f S)ᶜ := fun S ↦ by
      ext k; simp only [f, Finset.mem_compl, Finset.mem_biUnion]
      refine ⟨fun ⟨i, hiS, hki⟩ ⟨j, hjS, hkj⟩ ↦ ?_, fun hnot ↦ ?_⟩
      · by_cases hij : i = j
        · exact hiS (hij ▸ hjS)
        · exact (Finset.disjoint_left.mp (hblock_disj hij)) hki hkj
      · obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp (hblock_cover ▸ Finset.mem_univ k)
        exact ⟨i, fun hiS ↦ hnot ⟨i, hiS, hki⟩, hki⟩
    let φ : PAlgHom (LeeAlgebra m) (LeeAlgebra n) :=
      { toFun := LeeAlgebra.recTopCoe ⊤ fun S ↦ ofFinset (f S)
        map_sup' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
          · rfl
          · rw [top_sup_eq, recTopCoe_top, top_sup_eq]
          · rw [sup_top_eq, recTopCoe_top, sup_top_eq]
          · rw [← ofFinset_sup, recTopCoe_ofFinset, recTopCoe_ofFinset, recTopCoe_ofFinset,
              ← ofFinset_sup]; dsimp only [f]; rw [Finset.union_biUnion]
        map_inf' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
          · rfl
          · rw [top_inf_eq, recTopCoe_top, top_inf_eq]
          · rw [inf_top_eq, recTopCoe_top, inf_top_eq]
          · rw [← ofFinset_inf, recTopCoe_ofFinset, recTopCoe_ofFinset, recTopCoe_ofFinset,
              ← ofFinset_inf, ofFinset_inj]
            ext k; simp only [f, Finset.mem_inter, Finset.mem_biUnion]
            refine ⟨fun ⟨i, hiST, hki⟩ ↦ ⟨⟨i, hiST.1, hki⟩, ⟨i, hiST.2, hki⟩⟩,
              fun ⟨⟨i, hiS, hki⟩, ⟨j, hjT, hkj⟩⟩ ↦ ?_⟩
            by_cases hij : i = j
            · exact ⟨i, ⟨hiS, hij ▸ hjT⟩, hki⟩
            · exact False.elim ((Finset.disjoint_left.mp (hblock_disj hij)) hki hkj)
        map_bot' := by
          rw [← ofFinset_empty, recTopCoe_ofFinset, ← ofFinset_empty, ofFinset_inj]
          exact Finset.biUnion_empty
        map_compl' := fun a ↦ by
          induction a using LeeAlgebra.recTopCoe with
          | top => exact (compl_top n).symm
          | coe S =>
            by_cases hS : S = ∅
            · subst hS
              change LeeAlgebra.recTopCoe ⊤ (fun T ↦ ofFinset (f T)) ⊤ = (ofFinset (f ∅))ᶜ
              have hf0 : f ∅ = ∅ := Finset.biUnion_empty
              rw [hf0, ofFinset_empty, compl_bot]; rfl
            · have hfS : f S ≠ ∅ := fun h ↦ hS (hf_inj (h.trans Finset.biUnion_empty.symm))
              simp [compl_ofFinset_of_ne_empty hS, compl_ofFinset_of_ne_empty hfS, hf_compl S] }
    exact φ.toLanguageEmbedding fun a b hab ↦ by
      induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe <;>
        first | rfl | exact absurd hab (top_ne_ofFinset _) | exact absurd hab (ofFinset_ne_top _) |
          exact congrArg ofFinset (hf_inj (ofFinset_inj.mp hab))

end LeeAlgebra

end ComplPseudocomplementedLattice

/-! ### Lee Varieties $\mathsf{Pa}_n$ and Lee's Theorem -/

namespace FirstOrder.Language

open _root_.ComplPseudocomplementedLattice (LeeAlgebra PAlgHom PAlgEquiv)

/-- Left-hand term of `leeEquation (k + 1)` over `pAlgLanguage`. -/
def leeEquationSucc (k : ℕ) : pAlgLanguage.Term (Fin (k + 1)) :=
  let allInf := finInfTerm ((List.finRange (k + 1)).map Term.var)
  let termI : Fin (k + 1) → pAlgLanguage.Term (Fin (k + 1)) := fun i ↦
    pAlgCompl (pAlgInf (pAlgCompl (Term.var i))
      (finInfTerm (((List.finRange (k + 1)).filter fun j ↦ decide (j ≠ i)).map Term.var)))
  pAlgSup (pAlgCompl allInf) (finSupTerm ((List.finRange (k + 1)).map termI))

/-- Lee's $n$-th equational axiom $\lambda_n$ over `pAlgLanguage`. -/
def leeEquation (n : ℕ) : pAlgLanguage.FinEquation :=
  match n with
  | 0 => ⟨1, pAlgSup (Term.var 0) (pAlgCompl (Term.var 0)), pAlgTop⟩
  | k + 1 => ⟨k + 1, leeEquationSucc k, pAlgTop⟩

private lemma toFinset_finRange (n : ℕ) :
    (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp

private lemma toFinset_filter_ne {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter fun j ↦ decide (j ≠ i)).toFinset = Finset.univ.erase i := by
  ext j; simp [Finset.mem_erase]

private lemma realizes_leeEquation_succ {A : Type*} [ComplPseudocomplementedLattice A] [OrderTop A]
    (k : ℕ) (v : Fin (k + 1) → A) :
    @Term.realize pAlgLanguage A (pAlgStructure A) (Fin (k + 1)) v (leeEquationSucc k) =
      (Finset.univ.inf v)ᶜ ⊔
        Finset.univ.sup (fun i : Fin (k + 1) ↦ ((v i)ᶜ ⊓ (Finset.univ.erase i).inf v)ᶜ) := by
  let _ := pAlgStructure A; dsimp only [leeEquationSucc]
  change (@Term.realize pAlgLanguage A (pAlgStructure A) (Fin (k + 1)) v
    (finInfTerm ((List.finRange (k + 1)).map Term.var)))ᶜ ⊔
    @Term.realize pAlgLanguage A (pAlgStructure A) (Fin (k + 1)) v
      (finSupTerm ((List.finRange (k + 1)).map fun i ↦
        pAlgCompl (pAlgInf (pAlgCompl (Term.var i))
          (finInfTerm (((List.finRange (k + 1)).filter fun j ↦ decide (j ≠ i)).map Term.var))))) = _
  rw [realize_finInfTerm_map, toFinset_finRange, realize_finSupTerm_map, toFinset_finRange]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
  change ((v i)ᶜ ⊓ @Term.realize pAlgLanguage A (pAlgStructure A) (Fin (k + 1)) v
    (finInfTerm (((List.finRange (k + 1)).filter fun j ↦ decide (j ≠ i)).map Term.var)))ᶜ = _
  rw [realize_finInfTerm_map, toFinset_filter_ne]; rfl

/-- The $n$-th Lee variety $\mathcal{P}_n$ over `pAlgLanguage`. -/
def leeVariety (n : ℕ) : pAlgLanguage.Variety := ⟨insert (leeEquation n) pAlgVariety.equations⟩

theorem leeVariety_def (n : ℕ) :
    leeVariety n = ⟨insert (leeEquation n) pAlgVariety.equations⟩ := rfl

@[grind =] theorem models_leeVariety_iff (n : ℕ) (M : Type w) [pAlgLanguage.Structure M] :
    (leeVariety n).Models M ↔
      pAlgVariety.Models M ∧ SatisfiesEquation M (leeEquation n).2.1 (leeEquation n).2.2 := by
  simp [leeVariety_def, Variety.models_iff, and_comm]

/-- The bundled model class $\mathcal{P}_n$ in universe `w` cut out by `leeVariety n`. -/
def leeVarietyClass (n : ℕ) : Set (Bundled.{w} pAlgLanguage.Structure) :=
  {B : Bundled.{w} pAlgLanguage.Structure | (leeVariety n).Models B}

theorem leeVarietyClass_def (n : ℕ) :
    leeVarietyClass.{w} n = {B : Bundled.{w} pAlgLanguage.Structure | (leeVariety n).Models B} :=
  rfl

@[simp, grind =] theorem mem_leeVarietyClass_iff (n : ℕ) (B : Bundled.{w} pAlgLanguage.Structure) :
    B ∈ leeVarietyClass.{w} n ↔ (leeVariety n).Models B := Iff.rfl

private lemma exists_eq_bot_of_pairwise_disjoint_leeAlgebra {m k : ℕ} (hmk : m ≤ k + 1)
    (w : Fin (k + 2) → LeeAlgebra m) (hw : ∀ r s : Fin (k + 2), r ≠ s → w r ⊓ w s = ⊥) :
    ∃ r : Fin (k + 2), w r = ⊥ := by
  by_contra hno; push Not at hno
  by_cases htop : ∃ r₀ : Fin (k + 2), w r₀ = ⊤
  · obtain ⟨r₀, hr₀⟩ := htop; have hr₀2 := r₀.isLt
    let r₁ : Fin (k + 2) := ⟨(r₀.val + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩
    have hrne : r₁ ≠ r₀ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [r₁] at hval
      by_cases hlt : r₀.val + 1 < k + 2
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : r₀.val + 1 = k + 2 := by omega
        rw [heq, Nat.mod_self] at hval; omega
    exact hno r₁ (by calc w r₁ = w r₁ ⊓ ⊤ := (inf_top_eq _).symm
      _ = w r₁ ⊓ w r₀ := by rw [hr₀]
      _ = ⊥ := hw r₁ r₀ hrne)
  · push Not at htop
    have hex : ∀ r : Fin (k + 2), ∃ s : Finset (Fin m), w r = LeeAlgebra.ofFinset s := fun r ↦ by
      induction hr : w r using LeeAlgebra.recTopCoe with
      | top => exact absurd hr (htop r) | coe s => exact ⟨s, rfl⟩
    choose S hS using hex
    have hSne : ∀ r : Fin (k + 2), (S r).Nonempty := fun r ↦
      Finset.ne_empty_iff_nonempty.mp fun hempty ↦
        hno r (by rw [hS r, hempty, LeeAlgebra.ofFinset_empty])
    choose f hf using hSne
    have hfinj : Function.Injective f := fun r₁ r₂ hfr ↦ by
      by_contra hne
      have hinter : (S r₁ ∩ S r₂).Nonempty := ⟨f r₁, Finset.mem_inter.mpr ⟨hf r₁, hfr ▸ hf r₂⟩⟩
      have heq : LeeAlgebra.ofFinset (S r₁ ∩ S r₂) = ⊥ := by
        rw [LeeAlgebra.ofFinset_inf, ← hS r₁, ← hS r₂, hw r₁ r₂ hne]
      rw [← LeeAlgebra.ofFinset_empty, LeeAlgebra.ofFinset_inj] at heq
      exact hinter.ne_empty heq
    have hcard : k + 2 ≤ m := by simpa using Fintype.card_le_of_injective f hfinj
    omega

/-- `LeeAlgebra m` satisfies `leeEquation n` whenever `m ≤ n`. -/
theorem leeAlgebra_satisfies_leeEquation_of_le {m n : ℕ} (hmn : m ≤ n) :
    SatisfiesEquation (LeeAlgebra m) (leeEquation n).2.1 (leeEquation n).2.2 := by
  cases n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rw [satisfiesEquation_iff]; intro v; dsimp only [leeEquation] at v
    change (v 0 : LeeAlgebra 0) ⊔ (v 0)ᶜ = ⊤
    induction hv : (v 0 : LeeAlgebra 0) using LeeAlgebra.recTopCoe with
    | top => simp
    | coe s => obtain rfl : s = ∅ := Subsingleton.elim s ∅; simp
  | succ k =>
    rw [satisfiesEquation_iff]; intro v; dsimp only [leeEquation] at v
    let v' : Fin (k + 1) → LeeAlgebra m := v
    let u : Fin (k + 1) → LeeAlgebra m := fun i ↦ (v' i)ᶜ ⊓ (Finset.univ.erase i).inf v'
    let uLast : LeeAlgebra m := Finset.univ.inf v'
    let w : Fin (k + 2) → LeeAlgebra m := Fin.snoc u uLast
    have hw : ∀ r s : Fin (k + 2), r ≠ s → w r ⊓ w s = ⊥ := fun r s hrs ↦ by
      induction r using Fin.lastCases <;> induction s using Fin.lastCases
      · exact absurd rfl hrs
      · simp only [w, Fin.snoc_last, Fin.snoc_castSucc]
        exact le_bot_iff.mp ((inf_le_inf (Finset.inf_le (Finset.mem_univ _)) inf_le_left).trans_eq
          (PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot _))
      · simp only [w, Fin.snoc_last, Fin.snoc_castSucc]
        exact le_bot_iff.mp ((inf_le_inf inf_le_left (Finset.inf_le (Finset.mem_univ _))).trans_eq
          (PaperLib.ComplPseudocomplementedLattice.compl_inf_eq_bot _))
      · rename_i i j; have hij : i ≠ j := fun h ↦ hrs (congrArg Fin.castSucc h)
        simp only [w, Fin.snoc_castSucc]
        exact le_bot_iff.mp ((inf_le_inf inf_le_left (inf_le_right.trans
          (Finset.inf_le (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)))).trans_eq
          (PaperLib.ComplPseudocomplementedLattice.compl_inf_eq_bot _))
    obtain ⟨r, hr⟩ := exists_eq_bot_of_pairwise_disjoint_leeAlgebra hmn w hw
    change @Term.realize pAlgLanguage (LeeAlgebra m) (pAlgStructure (LeeAlgebra m)) (Fin (k + 1))
      v' (leeEquationSucc k) = ⊤
    rw [realizes_leeEquation_succ]; change uLastᶜ ⊔ Finset.univ.sup (fun i ↦ (u i)ᶜ) = ⊤
    induction r using Fin.lastCases with
    | last => simp only [w, Fin.snoc_last] at hr; rw [hr, LeeAlgebra.compl_bot, top_sup_eq]
    | cast i =>
      simp only [w, Fin.snoc_castSucc] at hr
      have hle : (u i)ᶜ ≤ Finset.univ.sup (fun j ↦ (u j)ᶜ) :=
        Finset.le_sup (f := fun j ↦ (u j)ᶜ) (Finset.mem_univ i)
      rw [hr, LeeAlgebra.compl_bot, top_le_iff] at hle; rw [hle, sup_top_eq]

/-- Every Lee algebra `LeeAlgebra n` models `leeVariety n`. -/
theorem leeAlgebra_models_leeVariety (n : ℕ) : (leeVariety n).Models (LeeAlgebra n) :=
  (models_leeVariety_iff n (LeeAlgebra n)).mpr
    ⟨models_pAlgVariety_of_complPseudocomplementedLattice (LeeAlgebra n),
     leeAlgebra_satisfies_leeEquation_of_le le_rfl⟩

private lemma leeAlgebra_sup_eq_top {n : ℕ} {a b : LeeAlgebra n} :
    a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
  · simp
  · simp
  · simp
  · rw [← LeeAlgebra.ofFinset_sup]
    exact ⟨fun h ↦ absurd h (LeeAlgebra.ofFinset_ne_top _),
      fun h ↦ h.elim (fun h1 ↦ absurd h1 (LeeAlgebra.ofFinset_ne_top _))
        (fun h2 ↦ absurd h2 (LeeAlgebra.ofFinset_ne_top _))⟩

private lemma leeAlgebra_finsetSup_eq_top {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → LeeAlgebra n) : S.sup f = ⊤ ↔ ∃ i ∈ S, f i = ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a t ha ih => rw [Finset.sup_insert, leeAlgebra_sup_eq_top, ih]; simp

/-- `LeeAlgebra n` fails `leeEquation m` whenever `m < n`. -/
theorem not_leeAlgebra_satisfies_leeEquation_of_lt {m n : ℕ} (hmn : m < n) :
    ¬ SatisfiesEquation (LeeAlgebra n) (leeEquation m).2.1 (leeEquation m).2.2 := by
  intro hsat; cases m with
  | zero =>
    let v : Fin 1 → LeeAlgebra n := fun _ ↦ LeeAlgebra.ofFinset {⟨0, hmn⟩}
    have hv := satisfiesEquation_iff.mp hsat v
    change LeeAlgebra.ofFinset {⟨0, hmn⟩} ⊔ (LeeAlgebra.ofFinset ({⟨0, hmn⟩} : Finset (Fin n)))ᶜ =
      ⊤ at hv
    rw [LeeAlgebra.compl_singleton, ← LeeAlgebra.ofFinset_sup] at hv
    exact LeeAlgebra.ofFinset_ne_top _ hv
  | succ k =>
    let emb : Fin (k + 1) → Fin n := fun i ↦ ⟨i.val, Nat.lt_trans i.isLt hmn⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
    let extra : Fin n := ⟨k + 1, hmn⟩
    have hextra_ne : ∀ j : Fin (k + 1), extra ≠ emb j := fun j h ↦ by
      have hv := Fin.mk.inj h; omega
    let v : Fin (k + 1) → LeeAlgebra n := fun i ↦ LeeAlgebra.ofFinset ({emb i}ᶜ)
    have hv_ne : ∀ i : Fin (k + 1), ({emb i}ᶜ : Finset (Fin n)) ≠ ∅ := fun i h ↦ by
      have hmem : extra ∈ ({emb i}ᶜ : Finset (Fin n)) :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hextra_ne i))
      rw [h] at hmem; exact Finset.notMem_empty _ hmem
    have hv_compl : ∀ i : Fin (k + 1), (v i)ᶜ = LeeAlgebra.ofFinset {emb i} := fun i ↦ by
      simp only [v, LeeAlgebra.compl_ofFinset_of_ne_empty (hv_ne i), compl_compl]
    have hall_ne_top : (Finset.univ.inf v)ᶜ ≠ ⊤ := by
      have hinf : ∀ S : Finset (Fin (k + 1)), S.Nonempty →
          ∃ s : Finset (Fin n), S.inf v = LeeAlgebra.ofFinset s ∧ extra ∈ s := by
        intro S hS; induction S using Finset.induction_on with
        | empty => exact absurd hS Finset.not_nonempty_empty
        | insert a t ha ih =>
          by_cases ht : t = ∅
          · subst ht; exact ⟨{emb a}ᶜ, by simp [v],
              Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hextra_ne a))⟩
          · obtain ⟨st, hst, hexT⟩ := ih (Finset.ne_empty_iff_nonempty.mp ht)
            rw [Finset.inf_insert, hst, ← LeeAlgebra.ofFinset_inf]
            exact ⟨{emb a}ᶜ ∩ st, rfl, Finset.mem_inter.mpr
              ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hextra_ne a)), hexT⟩⟩
      obtain ⟨s, hs, hexS⟩ := hinf Finset.univ ⟨0, Finset.mem_univ 0⟩
      rw [hs, LeeAlgebra.compl_ofFinset_of_ne_empty (Finset.Nonempty.ne_empty ⟨extra, hexS⟩)]
      exact LeeAlgebra.ofFinset_ne_top _
    have hterm_ne_top : ∀ i : Fin (k + 1),
        ((v i)ᶜ ⊓ (Finset.univ.erase i).inf v)ᶜ ≠ ⊤ := fun i ↦ by
      have hle : LeeAlgebra.ofFinset {emb i} ≤ (v i)ᶜ ⊓ (Finset.univ.erase i).inf v := by
        refine le_inf (hv_compl i).ge (Finset.le_inf fun j hj ↦ ?_)
        have hij : emb i ≠ emb j := fun h ↦ (Finset.mem_erase.mp hj).1 (hemb_inj h).symm
        exact LeeAlgebra.ofFinset_le_ofFinset.mpr
          (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hij)))
      have hne_bot : (v i)ᶜ ⊓ (Finset.univ.erase i).inf v ≠ ⊥ := fun hbot ↦ by
        rw [hbot, le_bot_iff, ← LeeAlgebra.ofFinset_empty, LeeAlgebra.ofFinset_inj] at hle
        exact (Finset.singleton_nonempty _).ne_empty hle
      exact fun htop ↦ hne_bot (PaperLib.ComplPseudocomplementedLattice.compl_eq_top_iff.mp htop)
    have hsatv := satisfiesEquation_iff.mp hsat v
    change @Term.realize pAlgLanguage (LeeAlgebra n) (pAlgStructure (LeeAlgebra n)) (Fin (k + 1))
      v (leeEquationSucc k) = ⊤ at hsatv
    rw [realizes_leeEquation_succ] at hsatv
    rcases leeAlgebra_sup_eq_top.mp hsatv with h1 | h2
    · exact hall_ne_top h1
    · rw [leeAlgebra_finsetSup_eq_top] at h2; obtain ⟨i, _, hi⟩ := h2; exact hterm_ne_top i hi

/-! #### Prime-Filter Separation and Lee's Theorem -/

section LeeRepresentation

private def IsMaxProperFilter {B : Type*} [PartialOrder B] [OrderBot B]
    (M : Order.PFilter B) : Prop :=
  ⊥ ∉ M ∧ ∀ G : Order.PFilter B, M ≤ G → ⊥ ∉ G → M = G

private def adjoinFilter {B : Type*} [Lattice B] (M : Order.PFilter B) (x : B) :
    Order.PFilter B where
  dual :=
    { carrier := OrderDual.ofDual ⁻¹' {y : B | ∃ m ∈ M, m ⊓ x ≤ y}
      lower' := fun {_ _} hyx ⟨m, hm, hmy⟩ ↦ ⟨m, hm, hmy.trans hyx⟩
      nonempty' := ⟨OrderDual.toDual x, M.nonempty.some, M.nonempty.some_mem, inf_le_right⟩
      directed' := fun _ ⟨(m₁ : B), hm₁, hy₁⟩ _ ⟨(m₂ : B), hm₂, hy₂⟩ ↦
        ⟨OrderDual.toDual ((m₁ ⊓ m₂) ⊓ x), ⟨m₁ ⊓ m₂, M.inf_mem hm₁ hm₂, le_rfl⟩,
          ⟨(@inf_le_inf_right B _ _ _ x inf_le_left).trans hy₁,
           (@inf_le_inf_right B _ _ _ x inf_le_right).trans hy₂⟩⟩ }

private lemma mem_adjoinFilter_iff {B : Type*} [Lattice B] (M : Order.PFilter B) (x y : B) :
    y ∈ adjoinFilter M x ↔ ∃ m ∈ M, m ⊓ x ≤ y := Iff.rfl

private lemma pfilter_sup_mem_iff {B : Type*} [Lattice B] {P : Order.PFilter B}
    (hP : P.IsPrime) {a b : B} : a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P :=
  ⟨fun hab ↦ by
    by_contra h; rw [not_or] at h
    exact (Order.IsIdeal.toIdeal hP.compl_ideal).sup_mem h.1 h.2 hab,
   fun h ↦ h.elim (P.mem_of_le le_sup_left) (P.mem_of_le le_sup_right)⟩

private lemma exists_le_isMaxProperFilter {B : Type*} [Lattice B] [OrderBot B]
    (F : Order.PFilter B) (hF : ⊥ ∉ F) :
    ∃ M : Order.PFilter B, F ≤ M ∧ IsMaxProperFilter M := by
  let S : Set (Order.PFilter B) := {G : Order.PFilter B | F ≤ G ∧ ⊥ ∉ G}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ G ∈ c, G ≤ ub := by
    intro c hcS hcC
    by_cases hcNe : c.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hcNe
      let ub : Order.PFilter B :=
        ⟨(Order.isIdeal_sUnion_of_isChain
          (C := (fun G : Order.PFilter B ↦ (G.dual : Set Bᵒᵈ)) '' c)
          (by rintro _ ⟨G, _, rfl⟩; exact G.dual.isIdeal)
          (hcC.image_of_map_rel (· ≤ ·) (· ⊆ ·)
            (fun G : Order.PFilter B ↦ (G.dual : Set Bᵒᵈ)) fun _ _ h ↦ h)
          ⟨_, G₀, hG₀, rfl⟩).toIdeal⟩
      have hmem_ub : ∀ x : B, x ∈ ub ↔ ∃ G ∈ c, x ∈ G := fun x ↦ by
        change OrderDual.toDual x ∈
          ⋃₀ ((fun G : Order.PFilter B ↦ (G.dual : Set Bᵒᵈ)) '' c) ↔ _
        simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, SetLike.mem_coe]; rfl
      refine ⟨ub, ⟨fun x hx ↦ (hmem_ub x).mpr ⟨G₀, hG₀, (hcS hG₀).1 hx⟩, fun hbot ↦ ?_⟩,
        fun G hGc x hx ↦ (hmem_ub x).mpr ⟨G, hGc, hx⟩⟩
      obtain ⟨G, hGc, hbotG⟩ := (hmem_ub ⊥).mp hbot; exact (hcS hGc).2 hbotG
    · rw [Set.not_nonempty_iff_eq_empty] at hcNe; subst hcNe
      exact ⟨F, ⟨le_rfl, hF⟩, fun G hG ↦ False.elim (Set.notMem_empty G hG)⟩
  obtain ⟨M, hMS, hM⟩ := zorn_le₀ S hchain
  exact ⟨M, hMS.1, hMS.2, fun G hMG hbotG ↦ le_antisymm hMG (hM ⟨hMS.1.trans hMG, hbotG⟩ hMG)⟩

private lemma IsMaxProperFilter.compl_mem_iff_notMem {B : Type*} [ComplPseudocomplementedLattice B]
    {M : Order.PFilter B} (hM : IsMaxProperFilter M) (x : B) : xᶜ ∈ M ↔ x ∉ M := by
  refine ⟨fun hxc hx ↦ hM.1 ?_, fun hx ↦ ?_⟩
  · have hbot := M.inf_mem hx hxc
    rwa [PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot] at hbot
  · have hlt : M < adjoinFilter M x := lt_of_le_of_ne
      (fun m hm ↦ (mem_adjoinFilter_iff M x m).mpr ⟨m, hm, inf_le_left⟩)
      fun hEq ↦ hx (hEq ▸ (mem_adjoinFilter_iff M x x).mpr
        ⟨M.nonempty.some, M.nonempty.some_mem, inf_le_right⟩)
    have hbot : ⊥ ∈ adjoinFilter M x := by
      by_contra hnot; exact hlt.ne (hM.2 (adjoinFilter M x) hlt.le hnot)
    obtain ⟨m, hm, hmx⟩ := (mem_adjoinFilter_iff M x ⊥).mp hbot; rw [inf_comm] at hmx
    exact M.mem_of_le
      (PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp (le_bot_iff.mp hmx)) hm

private lemma IsMaxProperFilter.isPrime {B : Type*} [ComplPseudocomplementedLattice B]
    [IsDistribLattice B] {M : Order.PFilter B} (hM : IsMaxProperFilter M) : M.IsPrime := by
  have hId : Order.IsIdeal (M : Set B)ᶜ :=
    { IsLowerSet := fun {_ _} hyx hx hmem ↦ hx (M.mem_of_le hyx hmem)
      Nonempty := ⟨⊥, hM.1⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ by
        have hinf : (a ⊔ b) ⊓ aᶜ ∈ M := M.inf_mem hab ((hM.compl_mem_iff_notMem a).mpr ha)
        rw [IsDistribLattice.inf_sup_right,
          PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot, bot_sup_eq] at hinf
        exact hb (M.mem_of_le inf_le_left hinf), le_sup_left, le_sup_right⟩ }
  exact ⟨hId⟩

private lemma finset_inf_mem_pfilter {B ι : Type*} [Lattice B] [OrderTop B]
    (F : Order.PFilter B) (S : Finset ι) (f : ι → B) (hf : ∀ i ∈ S, f i ∈ F) :
    S.inf f ∈ F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [F.top_mem]
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    exact F.inf_mem (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sup_mem_prime_pfilter_iff {B ι : Type*} [Lattice B] [OrderBot B]
    (Q : Order.PFilter B) (hQ : Q.IsPrime) (hQbot : ⊥ ∉ Q) (S : Finset ι) (f : ι → B) :
    S.sup f ∈ Q ↔ ∃ i ∈ S, f i ∈ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hQbot]
  | insert a t _ ih => rw [Finset.sup_insert, pfilter_sup_mem_iff hQ, ih]; simp

private lemma exists_fin_maxProperFilters_of_leeEquation {B : Type w}
    [ComplPseudocomplementedLattice B] [OrderTop B] [IsDistribLattice B] {k : ℕ}
    (hsat : @SatisfiesEquation pAlgLanguage B (pAlgStructure B) (Fin (k + 1))
      (leeEquationSucc k) pAlgTop)
    (Q : Order.PFilter B) (hQ : Q.IsPrime) (hQbot : ⊥ ∉ Q) :
    ∃ P : Fin (k + 1) → Order.PFilter B,
      (∀ i, IsMaxProperFilter (P i) ∧ Q ≤ P i) ∧ (∀ x : B, (∀ i, x ∉ P i) → xᶜ ∈ Q) := by
  let _ := pAlgStructure B
  let U : Type w := {M : Order.PFilter B // IsMaxProperFilter M ∧ Q ≤ M}
  have hU_ne : Nonempty U := by
    obtain ⟨M, hQM, hM⟩ := exists_le_isMaxProperFilter Q hQbot; exact ⟨⟨M, hM, hQM⟩⟩
  have hno_inj : ¬ Nonempty (Fin (k + 2) ↪ U) := by
    rintro ⟨emb⟩
    let M : Fin (k + 2) → Order.PFilter B := fun r ↦ (emb r).val
    have hMmax : ∀ r, IsMaxProperFilter (M r) := fun r ↦ (emb r).property.1
    have hQM : ∀ r, Q ≤ M r := fun r ↦ (emb r).property.2
    have hMinj : Function.Injective M := fun r₁ r₂ h ↦ emb.injective (Subtype.ext h)
    have hsep : ∀ r s : Fin (k + 2), ∃ y : B, y ∈ M r ∧ (r ≠ s → y ∉ M s) := fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; exact ⟨⊤, (M r).top_mem, fun h ↦ absurd rfl h⟩
      · obtain ⟨y, hyr, hys⟩ := Set.not_subset.mp
          fun hle ↦ hrs (hMinj ((hMmax r).2 (M s) hle (hMmax s).1))
        exact ⟨y, hyr, fun _ ↦ hys⟩
    choose y hy_mem hy_notMem using hsep
    let z : Fin (k + 2) → B := fun r ↦ Finset.univ.inf (y r)
    have hz_mem : ∀ r, z r ∈ M r := fun r ↦
      finset_inf_mem_pfilter (M r) Finset.univ (y r) fun s _ ↦ hy_mem r s
    have hz_notMem : ∀ {r s : Fin (k + 2)}, r ≠ s → z r ∉ M s := fun {r s} hrs hzMs ↦
      hy_notMem r s hrs ((M s).mem_of_le (Finset.inf_le (Finset.mem_univ s)) hzMs)
    let x : Fin (k + 1) → B := fun i ↦ (Finset.univ.erase i.castSucc).sup z
    have hall_inf_notMem : (Finset.univ.inf x)ᶜ ∉ Q := fun hmem ↦ by
      have h1 : Finset.univ.inf x ∈ M (Fin.last (k + 1)) :=
        finset_inf_mem_pfilter (M (Fin.last (k + 1))) Finset.univ x fun i _ ↦
          (M (Fin.last (k + 1))).mem_of_le (Finset.le_sup (f := z)
            (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩))
            (hz_mem (Fin.last (k + 1)))
      exact ((hMmax (Fin.last (k + 1))).compl_mem_iff_notMem _).mp
        (hQM (Fin.last (k + 1)) hmem) h1
    have hterm_notMem : ∀ i : Fin (k + 1),
        ((x i)ᶜ ⊓ (Finset.univ.erase i).inf x)ᶜ ∉ Q := fun i hmem ↦ by
      have hxi_notMem : x i ∉ M i.castSucc := by
        rw [finset_sup_mem_prime_pfilter_iff (M i.castSucc) (hMmax i.castSucc).isPrime
          (hMmax i.castSucc).1]
        rintro ⟨r, hr, hzr⟩; exact hz_notMem (Finset.mem_erase.mp hr).1 hzr
      have hprod_mem : (x i)ᶜ ⊓ (Finset.univ.erase i).inf x ∈ M i.castSucc :=
        (M i.castSucc).inf_mem (((hMmax i.castSucc).compl_mem_iff_notMem (x i)).mpr hxi_notMem)
          (finset_inf_mem_pfilter (M i.castSucc) (Finset.univ.erase i) x fun j hj ↦
            (M i.castSucc).mem_of_le (Finset.le_sup (f := z) (Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castSucc_injective (k + 1) h.symm),
               Finset.mem_univ _⟩)) (hz_mem i.castSucc))
      exact ((hMmax i.castSucc).compl_mem_iff_notMem _).mp (hQM i.castSucc hmem) hprod_mem
    have htop_mem : (Finset.univ.inf x)ᶜ ⊔
        Finset.univ.sup (fun i : Fin (k + 1) ↦ ((x i)ᶜ ⊓ (Finset.univ.erase i).inf x)ᶜ) ∈ Q := by
      have hsatx := satisfiesEquation_iff.mp hsat x; rw [realizes_leeEquation_succ] at hsatx
      change (Finset.univ.inf x)ᶜ ⊔
        Finset.univ.sup (fun i : Fin (k + 1) ↦ ((x i)ᶜ ⊓ (Finset.univ.erase i).inf x)ᶜ) = ⊤ at hsatx
      rw [hsatx]; exact Q.top_mem
    rcases (pfilter_sup_mem_iff hQ).mp htop_mem with h1 | h2
    · exact hall_inf_notMem h1
    · rw [finset_sup_mem_prime_pfilter_iff Q hQ hQbot] at h2
      obtain ⟨i, _, hi⟩ := h2; exact hterm_notMem i hi
  have hfinU : Finite U := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    exact hno_inj ⟨({ toFun := Fin.val, inj' := Fin.val_injective } : Fin (k + 2) ↪ ℕ).trans
      (Infinite.natEmbedding U)⟩
  let _ : Fintype U := Fintype.ofFinite U
  have hcard_pos : 0 < Fintype.card U := Fintype.card_pos
  have hcard_le : Fintype.card U ≤ k + 1 := by
    by_contra hgt; have hle : k + 2 ≤ Fintype.card U := by omega
    exact hno_inj ⟨(Fin.castLEEmb hle).trans (Fintype.equivFin U).symm.toEmbedding⟩
  let eU : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let g : Fin (k + 1) → U := fun i ↦
    if hi : i.val < Fintype.card U then eU ⟨i.val, hi⟩ else Classical.arbitrary U
  refine ⟨fun i ↦ (g i).val, fun i ↦ (g i).property, fun x hx ↦ ?_⟩
  by_contra hxc
  have hnotbot : ⊥ ∉ adjoinFilter Q x := fun hbot ↦ by
    obtain ⟨q, hq, hqx⟩ := (mem_adjoinFilter_iff Q x ⊥).mp hbot; rw [inf_comm] at hqx
    exact hxc (Q.mem_of_le
      (PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp (le_bot_iff.mp hqx)) hq)
  obtain ⟨M, hQM, hMmax⟩ := exists_le_isMaxProperFilter (adjoinFilter Q x) hnotbot
  let uM : U := ({ val := M, property := ⟨hMmax, fun m hm ↦
    hQM ((mem_adjoinFilter_iff Q x m).mpr ⟨m, hm, inf_le_left⟩)⟩ } : U)
  let idx : Fin (Fintype.card U) := Fintype.equivFin U uM
  have hidx_lt : idx.val < k + 1 := idx.isLt.trans_le hcard_le
  have hg_eq : g ⟨idx.val, hidx_lt⟩ = uM := by
    dsimp only [g]; rw [dite_eq_left idx.isLt]; exact eU.apply_symm_apply uM
  have hmem : x ∈ uM.val := hQM ((mem_adjoinFilter_iff Q x x).mpr ⟨⊤, Q.top_mem, inf_le_right⟩)
  rw [← hg_eq] at hmem; exact hx ⟨idx.val, hidx_lt⟩ hmem

private noncomputable def pAlgHomOfPrimeFilters {B : Type*} [ComplPseudocomplementedLattice B]
    [IsDistribLattice B] {n : ℕ} (Q : Order.PFilter B) (hQ : Q.IsPrime)
    (hQbot : ⊥ ∉ Q) (P : Fin n → Order.PFilter B) (hP : ∀ i, IsMaxProperFilter (P i) ∧ Q ≤ P i)
    (hcov : ∀ x : B, x ∉ Q → (∀ i, x ∉ P i) → xᶜ ∈ Q) :
    PAlgHom B (LeeAlgebra n) := by
  classical
  let A : B → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ P i
  have hA_inf : ∀ x y : B, A (x ⊓ y) = A x ∩ A y := fun x y ↦ by
    ext i; simp [A, Order.PFilter.inf_mem_iff]
  have hA_sup : ∀ x y : B, A (x ⊔ y) = A x ∪ A y := fun x y ↦ by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ (pfilter_sup_mem_iff (hP i).1.isPrime).mp h,
      fun h ↦ h.elim ((P i).mem_of_le le_sup_left) ((P i).mem_of_le le_sup_right)⟩
  have hA_compl : ∀ x : B, A xᶜ = (A x)ᶜ := fun x ↦ by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact (hP i).1.compl_mem_iff_notMem x
  let toFun : B → LeeAlgebra n := fun x ↦ if x ∈ Q then ⊤ else LeeAlgebra.ofFinset (A x)
  refine
    { toFun := toFun
      map_sup' := fun x y ↦ by
        dsimp only [toFun]
        by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
        · simp [hx, hy, Q.mem_of_le le_sup_left hx]
        · simp [hx, hy, Q.mem_of_le le_sup_left hx]
        · simp [hx, hy, Q.mem_of_le le_sup_right hy]
        · have hxy : x ⊔ y ∉ Q := fun h ↦ ((pfilter_sup_mem_iff hQ).mp h).elim hx hy
          simp [hx, hy, hxy, hA_sup]
      map_inf' := fun x y ↦ by
        dsimp only [toFun]
        by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
        · simp [hx, hy, Q.inf_mem hx hy]
        · have hxy : x ⊓ y ∉ Q := fun h ↦ hy (Q.mem_of_le inf_le_right h)
          have hsub : A y ⊆ A x := fun i hi ↦ by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hP i).2 hx
          simp [hx, hy, hxy, hA_inf, Finset.inter_eq_right.mpr hsub]
        · have hxy : x ⊓ y ∉ Q := fun h ↦ hx (Q.mem_of_le inf_le_left h)
          have hsub : A x ⊆ A y := fun i hi ↦ by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hP i).2 hy
          simp [hx, hy, hxy, hA_inf, Finset.inter_eq_left.mpr hsub]
        · have hxy : x ⊓ y ∉ Q := fun h ↦ hx (Q.mem_of_le inf_le_left h)
          simp [hx, hy, hxy, hA_inf]
      map_bot' := by
        have hAb : A ⊥ = ∅ := by ext i; simp [A, (hP i).1.1]
        simp [toFun, hQbot, hAb]
      map_compl' := fun x ↦ by
        dsimp only [toFun]
        by_cases hx : x ∈ Q
        · have hxc : xᶜ ∉ Q := fun h ↦ by
            have hbot := Q.inf_mem hx h
            rw [PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot] at hbot
            exact hQbot hbot
          have hAx : A x = Finset.univ := by ext i; simp [A, (hP i).2 hx]
          simp only [hx, ↓reduceIte, hxc, hA_compl, hAx, Finset.compl_univ,
            LeeAlgebra.ofFinset_empty]
          exact (LeeAlgebra.compl_top n).symm
        · by_cases hAx : A x = ∅
          · have hxc : xᶜ ∈ Q := hcov x hx fun i ↦ by
              have hi : i ∉ A x := hAx ▸ Finset.notMem_empty i; simpa [A] using hi
            simp only [hx, ↓reduceIte, hAx, LeeAlgebra.ofFinset_empty, hxc]
            exact (LeeAlgebra.compl_bot n).symm
          · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hAx
            have hxc : xᶜ ∉ Q := fun hmem ↦
              ((hP i).1.compl_mem_iff_notMem x).mp ((hP i).2 hmem) (Finset.mem_filter.mp hi).2
            simp [hx, hxc, LeeAlgebra.compl_ofFinset_of_ne_empty hAx, hA_compl] }

private lemma exists_pi_embedding_leeAlgebra_of_models {B : Type w}
    [ComplPseudocomplementedLattice B] [OrderTop B] [IsDistribLattice B] (n : ℕ)
    (hsat : @SatisfiesEquation pAlgLanguage B (pAlgStructure B) (Fin (leeEquation n).1)
      (leeEquation n).2.1 (leeEquation n).2.2) :
    Nonempty (@Embedding pAlgLanguage B (∀ _ : {p : B × B // p.1 ≠ p.2}, LeeAlgebra n)
      (pAlgStructure B) (@piStructure pAlgLanguage {p : B × B // p.1 ≠ p.2} (fun _ ↦ LeeAlgebra n)
        (fun _ ↦ LeeAlgebra.instPAlgStructure n))) := by
  classical
  let _ := pAlgStructure B; let _ := IsDistribLattice.toDistribLattice (α := B)
  let _ : pAlgLanguage.Structure (∀ _ : {p : B × B // p.1 ≠ p.2}, LeeAlgebra n) :=
    @piStructure pAlgLanguage {p : B × B // p.1 ≠ p.2} (fun _ ↦ LeeAlgebra n)
      (fun _ ↦ LeeAlgebra.instPAlgStructure n)
  let I : Type w := {p : B × B // p.1 ≠ p.2}
  have hhom : ∀ u v : B, ¬ u ≤ v → ∃ φ : PAlgHom B (LeeAlgebra n), φ u ≠ φ v := fun u v huv ↦ by
    let Fu : Order.PFilter B := Order.PFilter.principal u
    let Iv : Order.Ideal B := Order.Ideal.principal v
    have hdisj : Disjoint (Fu : Set B) (Iv : Set B) := Set.disjoint_left.mpr fun z hzu hzv ↦
      huv ((Order.PFilter.mem_principal.mp hzu).trans (Order.Ideal.mem_principal.mp hzv))
    obtain ⟨J, hJprime, hIvJ, hFuJ⟩ :=
      @DistribLattice.prime_ideal_of_disjoint_filter_ideal B _ Fu Iv hdisj
    let pair := hJprime.toPrimePair; let Q : Order.PFilter B := pair.F
    have huQ : u ∈ Q := by
      rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
      exact Set.disjoint_left.mp hFuJ (Order.PFilter.mem_principal.mpr le_rfl)
    have hvQ : v ∉ Q := by
      rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff, not_not]
      exact hIvJ (Order.Ideal.mem_principal.mpr le_rfl)
    have hQbot : ⊥ ∉ Q := fun hbot ↦ hvQ (Q.mem_of_le bot_le hbot)
    have hexHom : ∃ φ : PAlgHom B (LeeAlgebra n), φ u = ⊤ ∧ φ v ≠ ⊤ := by
      cases n with
      | zero =>
        let φ := pAlgHomOfPrimeFilters Q pair.F_isPrime hQbot
          (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
          fun x hx _ ↦ by
            have hsatx : x ⊔ xᶜ = ⊤ := satisfiesEquation_iff.mp hsat (fun _ ↦ x)
            exact ((pfilter_sup_mem_iff pair.F_isPrime).mp (hsatx ▸ Q.top_mem)).resolve_left hx
        refine ⟨φ, ?_, ?_⟩
        · change (if u ∈ Q then (⊤ : LeeAlgebra 0) else _) = ⊤; split_ifs; rfl
        · change (if v ∈ Q then (⊤ : LeeAlgebra 0) else _) ≠ ⊤
          split_ifs; exact LeeAlgebra.ofFinset_ne_top _
      | succ k =>
        obtain ⟨P, hP, hcov⟩ :=
          exists_fin_maxProperFilters_of_leeEquation hsat Q pair.F_isPrime hQbot
        let φ := pAlgHomOfPrimeFilters Q pair.F_isPrime hQbot P hP (fun x _ ↦ hcov x)
        refine ⟨φ, ?_, ?_⟩
        · change (if u ∈ Q then (⊤ : LeeAlgebra (k + 1)) else _) = ⊤; split_ifs; rfl
        · change (if v ∈ Q then (⊤ : LeeAlgebra (k + 1)) else _) ≠ ⊤
          split_ifs; exact LeeAlgebra.ofFinset_ne_top _
    obtain ⟨φ, h1, h2⟩ := hexHom; exact ⟨φ, fun hEq ↦ h2 (hEq.symm.trans h1)⟩
  have hsep : ∀ idx : I, ∃ φ : PAlgHom B (LeeAlgebra n), φ idx.val.1 ≠ φ idx.val.2 :=
    fun ⟨⟨a, b⟩, hab⟩ ↦ by
      by_cases hle : a ≤ b
      · obtain ⟨φ, hφ⟩ := hhom b a (fun hba ↦ hab (le_antisymm hle hba)); exact ⟨φ, hφ.symm⟩
      · exact hhom a b hle
  choose φ hφ using hsep
  let π := Hom.pi fun idx ↦ (φ idx).toLanguageHom
  refine ⟨⟨⟨π, fun a b hab ↦ ?_⟩, π.map_fun', @fun _ r ↦ Empty.elim r⟩⟩
  by_contra hne; exact hφ ⟨(a, b), hne⟩ (congr_fun hab ⟨(a, b), hne⟩)

private lemma exists_pi_embedding_leeAlgebra_of_models_leeVariety {B : Type w}
    [str : pAlgLanguage.Structure B] (n : ℕ) (hB : (leeVariety n).Models B) :
    Nonempty (@Embedding pAlgLanguage B (∀ _ : {p : B × B // p.1 ≠ p.2}, LeeAlgebra n)
      str (@piStructure pAlgLanguage {p : B × B // p.1 ≠ p.2} (fun _ ↦ LeeAlgebra n)
        (fun _ ↦ LeeAlgebra.instPAlgStructure n))) := by
  let _ := str
  obtain ⟨instP, instT, instD, rfl⟩ :=
    (models_pAlgVariety_iff B).mp fun e he ↦ hB e (Set.mem_insert_of_mem _ he)
  exact exists_pi_embedding_leeAlgebra_of_models n (hB (leeEquation n) (Set.mem_insert _ _))

private lemma mem_classS_classP_ulift_of_models_leeVariety (n : ℕ)
    (B : Bundled.{w} pAlgLanguage.Structure) (hB : (leeVariety n).Models B) :
    B ∈ classS (classP ({Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))} :
      Set (Bundled.{w} pAlgLanguage.Structure))) := by
  rcases B with ⟨B, str⟩
  obtain ⟨emb⟩ := exists_pi_embedding_leeAlgebra_of_models_leeVariety n hB
  let I : Type w := {p : B × B // p.1 ≠ p.2}
  let fam : I → Bundled.{w} pAlgLanguage.Structure :=
    fun _ ↦ Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))
  let eUp : LeeAlgebra n ↪[pAlgLanguage] ULift.{w} (LeeAlgebra n) :=
    (Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm.toEmbedding
  exact ⟨Bundled.of (c := pAlgLanguage.Structure) (∀ idx : I, fam idx),
    pi_mem_classP fun _ ↦ Set.mem_singleton _, ⟨(Embedding.piMap fun _ ↦ eUp).comp emb⟩⟩

/-- **Lee's Theorem (ISP form, universe-polymorphic)**: a bundled `pAlgLanguage`-structure `B`
in universe `w` models `leeVariety n` iff `B` embeds into a direct product of copies of
`ULift.{w} (LeeAlgebra n)`. -/
theorem models_leeVariety_iff_mem_classS_classP_ulift (n : ℕ)
    (B : Bundled.{w} pAlgLanguage.Structure) :
    (leeVariety n).Models B ↔
      B ∈ classS (classP ({Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))} :
        Set (Bundled.{w} pAlgLanguage.Structure))) := by
  refine ⟨mem_classS_classP_ulift_of_models_leeVariety n B, fun hB ↦ ?_⟩
  have hLee : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)) ∈
      modelsFinEquations (leeVariety n).equations :=
    (leeAlgebra_models_leeVariety n).of_equiv (Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm
  exact classHSP_subset_modelsFinEquations (Set.singleton_subset_iff.mpr hLee) (subset_classH _ hB)

/-- **Lee's Theorem (HSP form, universe-polymorphic)**: a bundled `pAlgLanguage`-structure `B`
in universe `w` models `leeVariety n` iff `B` belongs to `HSP` generated by
`ULift.{w} (LeeAlgebra n)`. -/
theorem models_leeVariety_iff_mem_classHSP_ulift (n : ℕ)
    (B : Bundled.{w} pAlgLanguage.Structure) :
    (leeVariety n).Models B ↔
      B ∈ classHSP ({Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))} :
        Set (Bundled.{w} pAlgLanguage.Structure)) := by
  refine ⟨fun hB ↦ subset_classH _ (mem_classS_classP_ulift_of_models_leeVariety n B hB),
    fun hB ↦ ?_⟩
  have hLee : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)) ∈
      modelsFinEquations (leeVariety n).equations :=
    (leeAlgebra_models_leeVariety n).of_equiv (Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm
  exact classHSP_subset_modelsFinEquations (Set.singleton_subset_iff.mpr hLee) hB

/-- **Lee's Theorem (ISP form)**: a bundled `pAlgLanguage`-structure `B` models `leeVariety n` iff
`B ∈ classS (classP {Bundled.of (LeeAlgebra n)})`. -/
theorem models_leeVariety_iff_mem_classS_classP (n : ℕ)
    (B : Bundled.{0} pAlgLanguage.Structure) :
    (leeVariety n).Models B ↔
      B ∈ classS (classP ({Bundled.of (c := pAlgLanguage.Structure) (LeeAlgebra n)} :
        Set (Bundled.{0} pAlgLanguage.Structure))) := by
  refine ⟨fun hB ↦ ?_, fun hB ↦ classHSP_subset_modelsFinEquations
    (Set.singleton_subset_iff.mpr (leeAlgebra_models_leeVariety n)) (subset_classH _ hB)⟩
  rcases B with ⟨B, str⟩
  obtain ⟨emb⟩ := exists_pi_embedding_leeAlgebra_of_models_leeVariety n hB
  exact ⟨Bundled.of (c := pAlgLanguage.Structure) (∀ _ : {p : B × B // p.1 ≠ p.2}, LeeAlgebra n),
    pi_mem_classP fun _ ↦ Set.mem_singleton _, ⟨emb⟩⟩

/-- **Lee's Theorem (HSP form)**: a bundled `pAlgLanguage`-structure `B` models `leeVariety n` iff
`B ∈ classHSP {Bundled.of (LeeAlgebra n)}`. -/
theorem models_leeVariety_iff_mem_classHSP (n : ℕ)
    (B : Bundled.{0} pAlgLanguage.Structure) :
    (leeVariety n).Models B ↔
      B ∈ classHSP ({Bundled.of (c := pAlgLanguage.Structure) (LeeAlgebra n)} :
        Set (Bundled.{0} pAlgLanguage.Structure)) :=
  ⟨fun hB ↦ subset_classH _ ((models_leeVariety_iff_mem_classS_classP n B).mp hB),
   fun hB ↦ classHSP_subset_modelsFinEquations
     (Set.singleton_subset_iff.mpr (leeAlgebra_models_leeVariety n)) hB⟩

end LeeRepresentation


end FirstOrder.Language

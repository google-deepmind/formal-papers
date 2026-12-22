module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.ExistentialQE
public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Existential QF-MA Domination and Definitional Invariance for Mutual Algebraicity

This module establishes the existential quantifier-free mutually algebraic domination theorem
(every mutually algebraic `L[[M]]`-formula over a mutually algebraic structure is implied by an
existential formula whose matrix is quantifier-free and mutually algebraic) and proves that
structural mutual algebraicity is invariant under model translation across definitionally
equivalent theories.

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.exists_exQF_isMutuallyAlgebraic_of_imp`:
  if `M` is mutually algebraic and `φ : L[[M]].Formula (Fin n)` is mutually algebraic over `M`,
  then there exist `m : ℕ` and a quantifier-free `θ : L[[M]].Formula (Fin n ⊕ Fin m)` such that
  `θ.iExs (Fin m)` is mutually algebraic over `M` and `φ` implies `θ.iExs (Fin m)` in `M`.
- `PaperLib.FirstOrder.Language.Theory.translateFormulaWithParams`: parameter-preserving
  translation of
  `L₂[[M]]`-formulas to `L₁[[M]]`-formulas along a common definitional extension.
- `PaperLib.FirstOrder.Language.Theory.realize_translateFormulaWithParams_iff`,
  `PaperLib.FirstOrder.Language.Theory.isMutuallyAlgebraic_translateFormulaWithParams_iff`,
  `PaperLib.FirstOrder.Language.Theory.exists_isBC_translateFormulaWithParams`: satisfaction and
  mutual algebraicity preservation for `translateFormulaWithParams`.
- `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_translatedStructure_iff`: invariance
  of
  `Structure.IsMutuallyAlgebraic` under `Theory.translatedStructure` across definitionally
  equivalent theories.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Existential QF-MA Domination (Lutz--Walsh Theorem 2.10) -/

namespace Formula

section Domination

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma exists_exQF_of_pos_exqf_list {n : ℕ}
    (pos : List (Σ (m k : ℕ), L[[M]].Formula (Fin m ⊕ Fin k) × (Fin m ↪ Fin n)))
    (hqf : ∀ e ∈ pos, e.2.2.1.IsQF) :
    ∃ (N : ℕ) (θ : L[[M]].Formula (Fin n ⊕ Fin N)),
      θ.IsQF ∧
      ∀ a : Fin n → M,
        (θ.iExs (Fin N)).Realize a ↔
          Formula.Realize
            (BoundedFormula.listInf (pos.map fun e ↦ (e.2.2.1.iExs (Fin e.2.1)).relabel ⇑e.2.2.2))
            a := by
  classical
  let Aux := Σ idx : Fin pos.length, Fin (pos.get idx).2.1
  let eAux : Aux ≃ Fin (Fintype.card Aux) := Fintype.equivFin Aux
  let conjMatrices : L[[M]].Formula (Fin n ⊕ Fin (Fintype.card Aux)) :=
    BoundedFormula.listInf ((List.finRange pos.length).map fun idx ↦
      let e := pos.get idx
      e.2.2.1.relabel (Sum.elim (fun i ↦ Sum.inl (e.2.2.2 i))
        (fun z ↦ Sum.inr (eAux ⟨idx, z⟩))))
  have hconjQF : conjMatrices.IsQF := BoundedFormula.IsQF.listInf fun _ hf ↦ by
    rw [List.mem_map] at hf; obtain ⟨idx, _, rfl⟩ := hf
    exact IsBCQFMA.isQF_formula_relabel _ (hqf _ (List.get_mem _ _))
  refine ⟨Fintype.card Aux, conjMatrices, hconjQF, fun a ↦ ?_⟩
  rw [Formula.realize_iExs]
  simp only [conjMatrices, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨zs, hzs⟩ _ ⟨e, he, rfl⟩
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp he
    rw [← Formula.Realize, Formula.realize_relabel, Formula.realize_iExs]
    refine ⟨fun z ↦ zs (eAux ⟨idx, z⟩), ?_⟩
    have h1 := hzs _ ⟨idx, rfl⟩
    rw [← Formula.Realize, Formula.realize_relabel] at h1
    have hcomp : Sum.elim a zs ∘ Sum.elim (fun i ↦ Sum.inl ((pos.get idx).2.2.2 i))
        (fun z ↦ Sum.inr (eAux ⟨idx, z⟩)) =
        Sum.elim (a ∘ ⇑(pos.get idx).2.2.2) fun z ↦ zs (eAux ⟨idx, z⟩) := by
      ext u; rcases u with i | z <;> rfl
    rwa [hcomp] at h1
  · intro hall
    have hex : ∀ idx : Fin pos.length, ∃ zvec : Fin (pos.get idx).2.1 → M,
        (pos.get idx).2.2.1.Realize (Sum.elim (a ∘ ⇑(pos.get idx).2.2.2) zvec) := by
      intro idx
      have h1 := hall _ ⟨pos.get idx, List.get_mem _ _, rfl⟩
      rw [← Formula.Realize, Formula.realize_relabel, Formula.realize_iExs] at h1
      exact h1
    choose zChoice hzChoice using hex
    let zs : Fin (Fintype.card Aux) → M := fun j ↦ zChoice (eAux.symm j).1 (eAux.symm j).2
    refine ⟨zs, ?_⟩
    rintro _ ⟨idx, rfl⟩
    rw [← Formula.Realize, Formula.realize_relabel]
    have hcomp : Sum.elim a zs ∘ Sum.elim (fun i ↦ Sum.inl ((pos.get idx).2.2.2 i))
        (fun z ↦ Sum.inr (eAux ⟨idx, z⟩)) =
        Sum.elim (a ∘ ⇑(pos.get idx).2.2.2) (zChoice idx) := by
      ext u; rcases u with i | z
      · rfl
      · dsimp only [Function.comp_apply, Sum.elim_inr, zs]; rw [eAux.symm_apply_apply]
    rw [hcomp]; exact hzChoice idx

private lemma exists_exQF_sup_list [Nonempty M] {n : ℕ}
    (disj : List (Σ (N : ℕ), L[[M]].Formula (Fin n ⊕ Fin N)))
    (hqf : ∀ d ∈ disj, d.2.IsQF) :
    ∃ (N : ℕ) (θ : L[[M]].Formula (Fin n ⊕ Fin N)),
      θ.IsQF ∧
      ∀ a : Fin n → M,
        (θ.iExs (Fin N)).Realize a ↔
          Formula.Realize (BoundedFormula.listSup (disj.map fun d ↦ d.2.iExs (Fin d.1))) a := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  induction disj with
  | nil =>
    refine ⟨0, ⊥, BoundedFormula.IsQF.falsum, fun a ↦ ?_⟩
    rw [Formula.realize_iExs]; simp [Formula.Realize]
  | cons d rest ih =>
    obtain ⟨N₂, θ₂, hqf₂, heq₂⟩ := ih fun d' hd' ↦ hqf d' (List.mem_cons_of_mem _ hd')
    have hqf₁ : d.2.IsQF := hqf d List.mem_cons_self
    let eWit : (Fin d.1 ⊕ Fin N₂) ≃ Fin (d.1 + N₂) := finSumFinEquiv
    let θ₁' : L[[M]].Formula (Fin n ⊕ Fin (d.1 + N₂)) :=
      d.2.relabel (Sum.elim Sum.inl fun z₁ ↦ Sum.inr (eWit (Sum.inl z₁)))
    let θ₂' : L[[M]].Formula (Fin n ⊕ Fin (d.1 + N₂)) :=
      θ₂.relabel (Sum.elim Sum.inl fun z₂ ↦ Sum.inr (eWit (Sum.inr z₂)))
    refine ⟨d.1 + N₂, θ₁' ⊔ θ₂',
      (IsBCQFMA.isQF_formula_relabel _ hqf₁).sup (IsBCQFMA.isQF_formula_relabel _ hqf₂),
      fun a ↦ ?_⟩
    rw [Formula.realize_iExs]
    have hcons : Formula.Realize
        (BoundedFormula.listSup ((d :: rest).map fun d' ↦ d'.2.iExs (Fin d'.1))) a ↔
        (d.2.iExs (Fin d.1)).Realize a ∨
          Formula.Realize (BoundedFormula.listSup (rest.map fun d' ↦ d'.2.iExs (Fin d'.1))) a := by
      simp [Formula.Realize, BoundedFormula.realize_listSup]
    rw [hcons, Formula.realize_iExs, ← heq₂ a, Formula.realize_iExs]
    constructor
    · rintro ⟨zs, hzs⟩
      rcases _root_.FirstOrder.Language.Formula.realize_sup.mp hzs with h1 | h2
      · dsimp only [θ₁'] at h1; rw [Formula.realize_relabel] at h1
        refine Or.inl ⟨fun z₁ ↦ zs (eWit (Sum.inl z₁)), ?_⟩
        have hcomp : Sum.elim a zs ∘ Sum.elim Sum.inl (fun z₁ ↦ Sum.inr (eWit (Sum.inl z₁))) =
            Sum.elim a fun z₁ ↦ zs (eWit (Sum.inl z₁)) := by
          ext u; rcases u with i | z₁ <;> rfl
        rwa [hcomp] at h1
      · dsimp only [θ₂'] at h2; rw [Formula.realize_relabel] at h2
        refine Or.inr ⟨fun z₂ ↦ zs (eWit (Sum.inr z₂)), ?_⟩
        have hcomp : Sum.elim a zs ∘ Sum.elim Sum.inl (fun z₂ ↦ Sum.inr (eWit (Sum.inr z₂))) =
            Sum.elim a fun z₂ ↦ zs (eWit (Sum.inr z₂)) := by
          ext u; rcases u with i | z₂ <;> rfl
        rwa [hcomp] at h2
    · rintro (⟨z₁, hz₁⟩ | ⟨z₂, hz₂⟩)
      · refine ⟨Sum.elim z₁ (fun _ ↦ m₀) ∘ ⇑eWit.symm,
          _root_.FirstOrder.Language.Formula.realize_sup.mpr (Or.inl ?_)⟩
        dsimp only [θ₁']; rw [Formula.realize_relabel]
        have hcomp : Sum.elim a (Sum.elim z₁ (fun _ ↦ m₀) ∘ ⇑eWit.symm) ∘
            Sum.elim Sum.inl (fun z₁' ↦ Sum.inr (eWit (Sum.inl z₁'))) = Sum.elim a z₁ := by
          ext u; rcases u with i | z₁' <;> simp
        rwa [hcomp]
      · refine ⟨Sum.elim (fun _ ↦ m₀) z₂ ∘ ⇑eWit.symm,
          _root_.FirstOrder.Language.Formula.realize_sup.mpr (Or.inr ?_)⟩
        dsimp only [θ₂']; rw [Formula.realize_relabel]
        have hcomp : Sum.elim a (Sum.elim (fun _ ↦ m₀) z₂ ∘ ⇑eWit.symm) ∘
            Sum.elim Sum.inl (fun z₂' ↦ Sum.inr (eWit (Sum.inr z₂'))) = Sum.elim a z₂ := by
          ext u; rcases u with i | z₂' <;> simp
        rwa [hcomp]

private lemma split_exqf_clause_lits {n : ℕ} (cl : List (L[[M]].Formula (Fin n)))
    (hlits : ∀ lit ∈ cl,
      ∃ (m k : ℕ) (θ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin n),
        θ.IsQF ∧ IsMutuallyAlgebraic M θ ∧
          (lit = (θ.iExs (Fin k)).relabel ι ∨ lit = ∼((θ.iExs (Fin k)).relabel ι))) :
    ∃ (pos neg : List (Σ (m k : ℕ), L[[M]].Formula (Fin m ⊕ Fin k) × (Fin m ↪ Fin n))),
      (∀ e ∈ pos, e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1) ∧
      (∀ e ∈ neg, e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1) ∧
      ∀ a : Fin n → M,
        Formula.Realize (BoundedFormula.listInf cl) a ↔
          Formula.Realize
            (BoundedFormula.listInf (pos.map fun e ↦ (e.2.2.1.iExs (Fin e.2.1)).relabel ⇑e.2.2.2) ⊓
              BoundedFormula.listInf (neg.map fun e ↦
                ∼((e.2.2.1.iExs (Fin e.2.1)).relabel ⇑e.2.2.2))) a := by
  induction cl with
  | nil =>
    exact ⟨[], [], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ ↦ by simp [Formula.Realize]⟩
  | cons lit rest ih =>
    obtain ⟨pR, nR, hpR, hnR, hR⟩ := ih fun l hl ↦ hlits l (List.mem_cons_of_mem _ hl)
    obtain ⟨m, k, θ, ι, hqf, hMA, hlit⟩ := hlits lit List.mem_cons_self
    let item : Σ (m k : ℕ), L[[M]].Formula (Fin m ⊕ Fin k) × (Fin m ↪ Fin n) := ⟨m, k, θ, ι⟩
    rcases hlit with rfl | rfl
    · refine ⟨item :: pR, nR,
        fun e he ↦ by rcases List.mem_cons.mp he with rfl | h'; exacts [⟨hqf, hMA⟩, hpR e h'],
        hnR, fun a ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_listInf, BoundedFormula.realize_inf,
        List.map_cons, List.mem_cons, forall_eq_or_imp] at hR ⊢
      constructor
      · rintro ⟨h1, hrest⟩
        obtain ⟨hp, hn⟩ := (hR a).mp hrest
        exact ⟨⟨h1, hp⟩, hn⟩
      · rintro ⟨⟨h1, hp⟩, hn⟩
        exact ⟨h1, (hR a).mpr ⟨hp, hn⟩⟩
    · refine ⟨pR, item :: nR, hpR,
        fun e he ↦ by rcases List.mem_cons.mp he with rfl | h'; exacts [⟨hqf, hMA⟩, hnR e h'],
        fun a ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_listInf, BoundedFormula.realize_inf,
        List.map_cons, List.mem_cons, forall_eq_or_imp] at hR ⊢
      constructor
      · rintro ⟨h1, hrest⟩
        obtain ⟨hp, hn⟩ := (hR a).mp hrest
        exact ⟨hp, ⟨h1, hn⟩⟩
      · rintro ⟨hp, ⟨h1, hn⟩⟩
        exact ⟨h1, (hR a).mpr ⟨hp, hn⟩⟩

/-- **Existential QF-MA Domination (Lutz--Walsh Theorem 2.10)**: if `M` is a mutually algebraic
`L`-structure and `φ : L[[M]].Formula (Fin n)` is mutually algebraic over `M`, then there exist
`m : ℕ` and a quantifier-free `θ : L[[M]].Formula (Fin n ⊕ Fin m)` such that `θ.iExs (Fin m)` is
mutually algebraic over `M` and `φ` implies `θ.iExs (Fin m)` in `M`. -/
theorem exists_exQF_isMutuallyAlgebraic_of_imp
    (hMA : Structure.IsMutuallyAlgebraic L M) {n : ℕ}
    {φ : L[[M]].Formula (Fin n)} (hφ : IsMutuallyAlgebraic M φ) :
    ∃ (m : ℕ) (θ : L[[M]].Formula (Fin n ⊕ Fin m)),
      θ.IsQF ∧
      IsMutuallyAlgebraic M (θ.iExs (Fin m)) ∧
      ∀ a : Fin n → M, φ.Realize a → (θ.iExs (Fin m)).Realize a := by
  classical
  rcases isEmpty_or_nonempty M with hemp | hne
  · refine ⟨0, ⊤, BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum, ?_, fun a ↦ ?_⟩
    · refine ⟨1, fun S hS _ a₀ ↦ ?_⟩
      obtain ⟨j, hj⟩ := hS
      exact False.elim (hemp.false (a₀ ⟨j, hj⟩))
    · intro _; rw [Formula.realize_iExs]
      exact ⟨Fin.elim0, by simp [Formula.Realize]⟩
  · obtain ⟨ψ, hψeq, hψbc⟩ := Structure.exists_isBCExistentialQFMA hMA φ
    obtain ⟨clauses, hdnf, hlits⟩ := hψbc.exists_dnf
    have hbranch : ∀ (cl : List (L[[M]].Formula (Fin n))) (hcl : cl ∈ clauses),
        ∃ (N : ℕ) (θ : L[[M]].Formula (Fin n ⊕ Fin N)),
          θ.IsQF ∧
          IsMutuallyAlgebraic M (θ.iExs (Fin N)) ∧
          ∀ a : Fin n → M, Formula.Realize (BoundedFormula.listInf cl) a →
            (θ.iExs (Fin N)).Realize a := by
      intro cl hcl
      obtain ⟨pos, neg, hposOK, hnegOK, hclEq⟩ := split_exqf_clause_lits cl (hlits cl hcl)
      let posMA : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n)) :=
        pos.map fun e ↦ ⟨e.1, e.2.2.1.iExs (Fin e.2.1), e.2.2.2⟩
      let negMA : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n)) :=
        neg.map fun e ↦ ⟨e.1, e.2.2.1.iExs (Fin e.2.1), e.2.2.2⟩
      let fullMA : L[[M]].Formula (Fin n) :=
        BoundedFormula.listInf (posMA.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
          BoundedFormula.listInf (negMA.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2))
      have hfullEq : ∀ a : Fin n → M,
          Formula.Realize (BoundedFormula.listInf cl) a ↔ fullMA.Realize a := fun a ↦ by
        rw [hclEq a]; dsimp only [fullMA, posMA, negMA]; rw [List.map_map, List.map_map]; rfl
      have hfullMA : IsMutuallyAlgebraic M fullMA :=
        hφ.of_imp fun a ha ↦ (hψeq a).mpr ((hdnf a).mpr (by
          simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map]
          exact ⟨BoundedFormula.listInf cl, ⟨cl, hcl, rfl⟩, (hfullEq a).mpr ha⟩))
      let A_set : Set (Fin n → M) := {a : Fin n → M | fullMA.Realize a}
      rcases A_set.finite_or_infinite with hfin | hinf
      · let ptForm (b : Fin n → M) : L[[M]].Formula (Fin n) :=
          BoundedFormula.listInf ((List.finRange n).map fun i ↦
            (Term.var i).equal (L.con (b i)).term)
        have hpt_real : ∀ (b a : Fin n → M), (ptForm b).Realize a ↔ a = b := fun b a ↦ by
          simp only [ptForm, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
            List.mem_finRange, true_and]
          constructor
          · intro h; ext i
            have h1 := h _ ⟨i, rfl⟩
            rw [Term.equal, BoundedFormula.realize_bdEqual] at h1
            change a i = b i at h1; exact h1
          · rintro rfl _ ⟨i, rfl⟩
            rw [Term.equal, BoundedFormula.realize_bdEqual]
            change a i = a i; rfl
        have hpt_qf : ∀ b : Fin n → M, (ptForm b).IsQF := fun b ↦ by
          refine BoundedFormula.IsQF.listInf fun _ hf ↦ ?_
          rw [List.mem_map] at hf; obtain ⟨i, _, rfl⟩ := hf
          exact (BoundedFormula.IsAtomic.equal _ _).isQF
        let γ : L[[M]].Formula (Fin n) := BoundedFormula.listSup (hfin.toFinset.toList.map ptForm)
        have hγ_qf : γ.IsQF := BoundedFormula.IsQF.listSup fun _ hf ↦ by
          rw [List.mem_map] at hf; obtain ⟨b, _, rfl⟩ := hf; exact hpt_qf b
        have hγ_MA : IsMutuallyAlgebraic M γ := isMutuallyAlgebraic_listSup fun _ hf ↦ by
          rw [List.mem_map] at hf; obtain ⟨b, _, rfl⟩ := hf
          refine ⟨1, fun S hS hSc a₀ ↦ ?_⟩
          refine Set.encard_le_one_iff_subsingleton.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
          have h₁ := (hpt_real b _).mp ha₁
          have h₂ := (hpt_real b _).mp ha₂
          ext ⟨i, hi⟩
          calc a₁ ⟨i, hi⟩ = patchTuple S a₀ a₁ i := (patchTuple_of_notMem _ _ hi).symm
            _ = b i := congrFun h₁ i
            _ = patchTuple S a₀ a₂ i := (congrFun h₂ i).symm
            _ = a₂ ⟨i, hi⟩ := patchTuple_of_notMem _ _ hi
        refine ⟨0, γ.relabel Sum.inl, IsBCQFMA.isQF_formula_relabel Sum.inl hγ_qf,
          ?_, fun a ha ↦ ?_⟩
        · refine (Formula.IsMutuallyAlgebraic.congr fun a ↦ ?_).mpr hγ_MA
          rw [Formula.realize_iExs]
          exact ⟨fun ⟨zs, hzs⟩ ↦ by
              rw [Formula.realize_relabel] at hzs
              have hcomp : Sum.elim a zs ∘ Sum.inl = a := rfl
              rwa [hcomp] at hzs,
            fun hga ↦ ⟨Fin.elim0, by
              rw [Formula.realize_relabel]
              have hcomp : Sum.elim a (Fin.elim0 : Fin 0 → M) ∘ Sum.inl = a := rfl
              rwa [hcomp]⟩⟩
        · rw [Formula.realize_iExs]
          refine ⟨Fin.elim0, ?_⟩
          rw [Formula.realize_relabel]
          have hcomp : Sum.elim a (Fin.elim0 : Fin 0 → M) ∘ Sum.inl = a := rfl
          rw [hcomp]
          simp only [γ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
            Finset.mem_toList, Set.Finite.mem_toFinset]
          exact ⟨ptForm a, ⟨a, (hfullEq a).mp ha, rfl⟩, (hpt_real a a).mpr rfl⟩
      · have hposConjMA :
            Formula.IsMutuallyAlgebraic M
              (BoundedFormula.listInf (posMA.map fun e ↦ e.2.1.relabel ⇑e.2.2)) :=
          isMutuallyAlgebraic_posConj_of_infinite posMA negMA
            (fun e he ↦ by
              rw [List.mem_map] at he; obtain ⟨e₀, he₀, rfl⟩ := he
              exact (hposOK e₀ he₀).2.iExs)
            (fun e he ↦ by
              rw [List.mem_map] at he; obtain ⟨e₀, he₀, rfl⟩ := he
              exact (hnegOK e₀ he₀).2.iExs)
            hfullMA hinf
        obtain ⟨N, θ, hθqf, hθeq⟩ :=
          exists_exQF_of_pos_exqf_list pos (fun e he ↦ (hposOK e he).1)
        refine ⟨N, θ, hθqf, (Formula.IsMutuallyAlgebraic.congr fun a ↦ ?_).mpr hposConjMA,
          fun a ha ↦ ?_⟩
        · rw [hθeq a]; rw [show posMA.map (fun e ↦ e.2.1.relabel ⇑e.2.2) =
              pos.map (fun e ↦ (e.2.2.1.iExs (Fin e.2.1)).relabel ⇑e.2.2.2) from List.map_map]
        · rw [hθeq a]
          have hfull : Formula.Realize
              (BoundedFormula.listInf (posMA.map fun e ↦ e.2.1.relabel ⇑e.2.2)) a :=
            (BoundedFormula.realize_inf.mp ((hfullEq a).mp ha)).1
          rwa [show posMA.map (fun e ↦ e.2.1.relabel ⇑e.2.2) =
              pos.map (fun e ↦ (e.2.2.1.iExs (Fin e.2.1)).relabel ⇑e.2.2.2) from List.map_map]
            at hfull
    choose N_cl θ_cl hqf_cl hMA_cl hImp_cl using fun (cl : List (L[[M]].Formula (Fin n)))
        (hcl : cl ∈ clauses) ↦ hbranch cl hcl
    let disjList : List (Σ (N : ℕ), L[[M]].Formula (Fin n ⊕ Fin N)) :=
      clauses.attach.map fun cl ↦ ⟨N_cl cl.val cl.property, θ_cl cl.val cl.property⟩
    obtain ⟨N_tot, θ_tot, hqf_tot, heq_tot⟩ := exists_exQF_sup_list disjList fun d hd ↦ by
      rw [List.mem_map] at hd; obtain ⟨cl, _, rfl⟩ := hd; exact hqf_cl cl.val cl.property
    have htotMA : IsMutuallyAlgebraic M (θ_tot.iExs (Fin N_tot)) := by
      refine (Formula.IsMutuallyAlgebraic.congr fun a ↦ heq_tot a).mpr
        (isMutuallyAlgebraic_listSup fun ψ hψ ↦ ?_)
      rw [List.mem_map] at hψ; obtain ⟨d, hd, rfl⟩ := hψ
      rw [List.mem_map] at hd; obtain ⟨cl, _, rfl⟩ := hd
      exact hMA_cl cl.val cl.property
    refine ⟨N_tot, θ_tot, hqf_tot, htotMA, fun a ha ↦ ?_⟩
    rw [heq_tot a]
    have h1 := (hdnf a).mp ((hψeq a).mp ha)
    simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map] at h1
    obtain ⟨_, ⟨cl, hcl, rfl⟩, hsatCl⟩ := h1
    simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, disjList,
      List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, ⟨⟨N_cl cl hcl, θ_cl cl hcl⟩, ⟨cl, hcl, rfl⟩, rfl⟩, hImp_cl cl hcl a hsatCl⟩

end Domination

end Formula

/-! ### 2. Definitional Equivalence Invariance of Mutual Algebraicity -/

namespace Theory

section DefinitionalInvariance

open PaperLib.FirstOrder.Language.Theory

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L'' : Language.{u₃, v₃}}
variable {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''} {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}

/-- Translating an `L₂[[M]]`-formula `φ` on `Fin n` to an `L₁[[M]]`-formula on `Fin n` by
abstracting the finitely many parameter constants from `M`, translating along `definitionalInterp
h₁ h₂`, and re-substituting the same parameters from `M`. -/
noncomputable def translateFormulaWithParams
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) {n : ℕ} (φ : L₂[[M]].Formula (Fin n)) : L₁[[M]].Formula (Fin n) :=
  let φ₀ : L₂.Formula (M ⊕ Fin n) := BoundedFormula.constantsVarsEquiv φ
  let ψ₀ : L₁.Formula (M ⊕ Fin n) := translatedFormula h₂ h₁ φ₀
  ((L₁.lhomWithConstants M).onBoundedFormula ψ₀).subst
    (Sum.elim (fun m ↦ (L₁.con m).term) (fun i ↦ Term.var i))

/-- Realization of `translateFormulaWithParams h₁ h₂ M φ` in `translatedStructure h₁ h₂ M`
coincides with realization of `φ` in `M`. -/
theorem realize_translateFormulaWithParams_iff
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {n : ℕ} (φ : L₂[[M]].Formula (Fin n)) (a : Fin n → M) :
    @Formula.Realize L₁[[M]] M
      (@Language.withConstantsSelfStructure L₁ M (translatedStructure h₁ h₂ M)) _
      (translateFormulaWithParams h₁ h₂ M φ) a ↔ φ.Realize a := by
  let S₁ : L₁.Structure M := translatedStructure h₁ h₂ M
  let S₁M : L₁[[M]].Structure M := @Language.withConstantsSelfStructure L₁ M S₁
  have hexp₁ : @LHom.IsExpansionOn L₁ L₁[[M]] (L₁.lhomWithConstants M) M S₁ S₁M :=
    @LHom.sumInl_isExpansionOn L₁ (Language.constantsOn M) M S₁ inferInstance
  change @Formula.Realize L₁[[M]] M S₁M _ (translateFormulaWithParams h₁ h₂ M φ) a ↔ φ.Realize a
  dsimp only [translateFormulaWithParams]
  rw [Formula.Realize, @BoundedFormula.realize_subst L₁[[M]] M S₁M]
  have hsub : (fun u : M ⊕ Fin n ↦
        @Term.realize L₁[[M]] M S₁M _ a
          (Sum.elim (fun m ↦ (L₁.con m).term) (fun i ↦ Term.var i) u)) =
      Sum.elim id a := by
    ext u; rcases u with m | i <;> rfl
  rw [hsub,
    @LHom.realize_onBoundedFormula L₁ L₁[[M]] M S₁ (M ⊕ Fin n) S₁M (L₁.lhomWithConstants M) hexp₁]
  change @BoundedFormula.Realize L₁ M S₁ _ _
    (translatedFormula h₂ h₁ (BoundedFormula.constantsVarsEquiv φ)) (Sum.elim id a) default ↔ _
  let S₂ : L₂.Structure M := inferInstance
  have hMT₁ : @Theory.Model L₁ M S₁ T₁ := translatedStructure_models h₁ h₂ M
  have hrt : @translatedStructure L₂ L₁ L'' ι₂ ι₁ T₂ T₁ T'' h₂ h₁ M S₁ hMT₁ _ = S₂ :=
    translatedStructure_roundTrip h₁ h₂ M
  have htr := @realize_translatedFormula_iff L₂ L₁ L'' ι₂ ι₁ T₂ T₁ T'' h₂ h₁ M S₁ hMT₁ _
    (M ⊕ Fin n) 0 (BoundedFormula.constantsVarsEquiv φ) (Sum.elim id a) default
  rw [hrt] at htr
  rw [htr]
  have hcv : (BoundedFormula.constantsVarsEquiv φ).Realize
      (Sum.elim (fun x : M ↦ (↑(L₂.con x) : M)) a) default ↔ φ.Realize a :=
    BoundedFormula.realize_constantsVarsEquiv
  exact hcv

/-- Mutual algebraicity of a formula is preserved by `translateFormulaWithParams`. -/
theorem isMutuallyAlgebraic_translateFormulaWithParams_iff
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {n : ℕ} (φ : L₂[[M]].Formula (Fin n)) :
    @Formula.IsMutuallyAlgebraic L₁ M (translatedStructure h₁ h₂ M) _
      (translateFormulaWithParams h₁ h₂ M φ) ↔ Formula.IsMutuallyAlgebraic M φ := by
  let S₁ : L₁.Structure M := translatedStructure h₁ h₂ M
  let S₁M : L₁[[M]].Structure M := @Language.withConstantsSelfStructure L₁ M S₁
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun S hS hSc a₀ ↦ ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun S hS hSc a₀ ↦ ?_⟩⟩
  · have hsub : {a₁ : ↥(Sᶜ : Set (Fin n)) → M | φ.Realize (Formula.patchTuple S a₀ a₁)} =
        {a₁ : ↥(Sᶜ : Set (Fin n)) → M |
          @Formula.Realize L₁[[M]] M S₁M _
            (translateFormulaWithParams h₁ h₂ M φ) (Formula.patchTuple S a₀ a₁)} :=
      Set.ext fun a₁ ↦ (realize_translateFormulaWithParams_iff h₁ h₂ M φ _).symm
    rw [hsub]; exact hk S hS hSc a₀
  · have hsub : {a₁ : ↥(Sᶜ : Set (Fin n)) → M |
        @Formula.Realize L₁[[M]] M S₁M _
          (translateFormulaWithParams h₁ h₂ M φ) (Formula.patchTuple S a₀ a₁)} =
        {a₁ : ↥(Sᶜ : Set (Fin n)) → M | φ.Realize (Formula.patchTuple S a₀ a₁)} :=
      Set.ext fun a₁ ↦ realize_translateFormulaWithParams_iff h₁ h₂ M φ _
    change {a₁ : ↥(Sᶜ : Set (Fin n)) → M |
      @Formula.Realize L₁[[M]] M S₁M _
        (translateFormulaWithParams h₁ h₂ M φ) (Formula.patchTuple S a₀ a₁)}.encard ≤ k
    rw [hsub]; exact hk S hS hSc a₀

/-- Every Boolean combination of mutually algebraic `L₂[[M]]`-formulas is equivalent in
`translatedStructure h₁ h₂ M` to a Boolean combination of mutually algebraic `L₁[[M]]`-formulas. -/
theorem exists_isBC_translateFormulaWithParams
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {n : ℕ} {φ : L₂[[M]].Formula (Fin n)}
    (hφ : Formula.IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    ∃ χ : L₁[[M]].Formula (Fin n),
      (∀ a : Fin n → M,
        @Formula.Realize L₁[[M]] M
          (@Language.withConstantsSelfStructure L₁ M (translatedStructure h₁ h₂ M))
          _ χ a ↔ φ.Realize a) ∧
      @Formula.IsBooleanCombinationOfMutuallyAlgebraic L₁ M (translatedStructure h₁ h₂ M) _ χ := by
  let S₁ : L₁.Structure M := translatedStructure h₁ h₂ M
  let S₁M : L₁[[M]].Structure M := @Language.withConstantsSelfStructure L₁ M S₁
  induction hφ with
  | @of_relabel m' ψ hψ ι =>
    let ψ' : L₁[[M]].Formula (Fin m') := translateFormulaWithParams h₁ h₂ M ψ
    have hψ' : @Formula.IsMutuallyAlgebraic L₁ M S₁ _ ψ' :=
      (isMutuallyAlgebraic_translateFormulaWithParams_iff h₁ h₂ M ψ).mpr hψ
    refine ⟨ψ'.relabel ι, fun a ↦ ?_,
      @Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel L₁ M S₁ _ _ ψ' hψ' ι⟩
    rw [@Formula.realize_relabel L₁[[M]] M S₁M, Formula.realize_relabel]
    exact realize_translateFormulaWithParams_iff h₁ h₂ M ψ (a ∘ ι)
  | bot =>
    refine ⟨⊥, fun a ↦ ?_, @Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot L₁ M S₁ _⟩
    simp [Formula.Realize]
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨χ₁, hχ₁eq, hχ₁bc⟩ := ih₁
    obtain ⟨χ₂, hχ₂eq, hχ₂bc⟩ := ih₂
    refine ⟨χ₁.imp χ₂, fun a ↦ ?_,
      @Formula.IsBooleanCombinationOfMutuallyAlgebraic.imp L₁ M S₁ _ χ₁ χ₂ hχ₁bc hχ₂bc⟩
    simp only [Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr (hχ₁eq a) (hχ₂eq a)

end DefinitionalInvariance

end Theory

namespace Structure

open PaperLib.FirstOrder.Language.Theory

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L'' : Language.{u₃, v₃}}
variable {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''} {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}

/-- **Invariance of structural mutual algebraicity under definitional equivalence**: for any
nonempty model `M ⊨ T₂`, the translated `L₁`-structure `translatedStructure h₁ h₂ M` is
mutually algebraic if and only if `M` is mutually algebraic as an `L₂`-structure. -/
theorem isMutuallyAlgebraic_translatedStructure_iff
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [instM : L₂.Structure M] [M ⊨ T₂] [Nonempty M] :
    @Structure.IsMutuallyAlgebraic L₁ M (translatedStructure h₁ h₂ M) ↔
      Structure.IsMutuallyAlgebraic L₂ M := by
  let S₁ : L₁.Structure M := translatedStructure h₁ h₂ M
  have hMT₁ : @Theory.Model L₁ M S₁ T₁ := translatedStructure_models h₁ h₂ M
  have hrt : @translatedStructure L₂ L₁ L'' ι₂ ι₁ T₂ T₁ T'' h₂ h₁ M S₁ hMT₁ _ = instM :=
    translatedStructure_roundTrip h₁ h₂ M
  constructor
  · intro hMA₁ n φ
    let φ₁ : L₁[[M]].Formula (Fin n) := Theory.translateFormulaWithParams h₁ h₂ M φ
    obtain ⟨ψ₁, hψ₁eq, hψ₁bc⟩ := @hMA₁ n φ₁
    have hex := @Theory.exists_isBC_translateFormulaWithParams
      L₂ L₁ L'' ι₂ ι₁ T₂ T₁ T'' h₂ h₁ M S₁ hMT₁ _ n ψ₁ hψ₁bc
    rw [hrt] at hex
    obtain ⟨χ₂, hχ₂eq, hχ₂bc⟩ := hex
    refine ⟨χ₂, fun a ↦ ?_, hχ₂bc⟩
    have htr := Theory.realize_translateFormulaWithParams_iff h₁ h₂ M φ a
    exact (htr.symm.trans (hψ₁eq a)).trans (hχ₂eq a).symm
  · intro hMA₂ n φ₁
    let φ₂ : L₂[[M]].Formula (Fin n) := Theory.translateFormulaWithParams h₂ h₁ M φ₁
    obtain ⟨ψ₂, hψ₂eq, hψ₂bc⟩ := hMA₂ n φ₂
    obtain ⟨χ₁, hχ₁eq, hχ₁bc⟩ := Theory.exists_isBC_translateFormulaWithParams h₁ h₂ M hψ₂bc
    refine ⟨χ₁, fun a ↦ ?_, hχ₁bc⟩
    have htr := @Theory.realize_translateFormulaWithParams_iff
      L₂ L₁ L'' ι₂ ι₁ T₂ T₁ T'' h₂ h₁ M S₁ hMT₁ _ n φ₁ a
    rw [hrt] at htr
    exact (htr.symm.trans (hψ₂eq a)).trans (hχ₁eq a).symm

end Structure

end PaperLib.FirstOrder.Language

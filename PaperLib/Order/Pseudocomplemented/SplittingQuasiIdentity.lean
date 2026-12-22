module

public import PaperLib.Order.Pseudocomplemented.LeeVarieties

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# Splitting Quasi-Identities $\mathbf{qb}_n$ and Quasivariety Closure

Splitting quasi-identities `splittingQuasiIdentity n`, subquasivarieties `paMinus n`, Jankov-style
splitting equivalence (`not_holds_splittingQuasiIdentity_iff_exists_embedding`), semantic
quasivariety closure (`quasivarietyClosure`, `quasivarietyOf`), Mal'cev's finite-algebra
$\mathbf{ISP}_{\mathrm{fin}}$ lemma (`exists_finite_pi_embedding_of_models_quasivarietyOf`), and
strict monotonicity of the Lee variety chain (`strictMono_leeVarietyClass`).

## Main declarations

- `FirstOrder.Language.splittingQuasiIdentity`, `FirstOrder.Language.qbQuasivariety`,
  `FirstOrder.Language.paMinus`, `FirstOrder.Language.holds_splittingQuasiIdentity_iff`,
  `FirstOrder.Language.not_holds_splittingQuasiIdentity_iff_exists_embedding`
- `FirstOrder.Language.quasivarietyClosure`, `FirstOrder.Language.quasivarietyOf`,
  `FirstOrder.Language.holds_of_mem_classISP`,
  `FirstOrder.Language.exists_finite_pi_embedding_of_models_quasivarietyOf`,
  `FirstOrder.Language.leeAlgebra_holds_splittingQuasiIdentity_of_lt`,
  `FirstOrder.Language.not_leeAlgebra_holds_splittingQuasiIdentity`,
  `FirstOrder.Language.leeAlgebra_models_qb3_of_lt`,
  `FirstOrder.Language.strictMono_leeVarietyClass`, `FirstOrder.Language.leeVariety_strictMono`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory PaperLib

universe u v w w'

namespace FirstOrder.Language

open _root_.ComplPseudocomplementedLattice (LeeAlgebra PAlgHom)
open scoped _root_.ComplPseudocomplementedLattice

/-! ### Splitting Quasi-Identities $\mathbf{q}_n$ and Quasivarieties $\mathcal{P}_n^-$ -/

section SplittingQuasiIdentity

private lemma toFinset_finRange (n : ℕ) :
    (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp

private lemma toFinset_filter_ne {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter fun j ↦ decide (j ≠ i)).toFinset = Finset.univ.erase i := by
  ext j; simp [Finset.mem_erase]

/-- The $n$-th splitting quasi-identity $\mathbf{q}_n$ over `pAlgLanguage`:
`(⋀_{i < j} xᵢ ⊓ xⱼ ≈ ⊥) ∧ (⋀_i xᵢᶜ ≈ ⨆_{j ≠ i} xⱼ) → (⨆_i xᵢ ≈ ⊤)`. -/
@[reducible]
def splittingQuasiIdentity (n : ℕ) : pAlgLanguage.QuasiIdentity where
  arity := n
  premises :=
    ((((List.finRange n).product (List.finRange n)).filter fun p ↦ decide (p.1 < p.2)).map
      fun p ↦ (pAlgInf (Term.var p.1) (Term.var p.2), pAlgBot)) ++
    ((List.finRange n).map fun i ↦
      (pAlgCompl (Term.var i),
        finSupTerm (((List.finRange n).filter fun j ↦ decide (j ≠ i)).map Term.var)))
  lhs := finSupTerm ((List.finRange n).map Term.var)
  rhs := pAlgTop

/-- The quasivariety $\mathrm{Mod}(\mathbf{q}_n)$ cut out by `splittingQuasiIdentity n`. -/
def qbQuasivariety (n : ℕ) : pAlgLanguage.Quasivariety := ⟨{splittingQuasiIdentity n}⟩

theorem qbQuasivariety_def (n : ℕ) : qbQuasivariety n = ⟨{splittingQuasiIdentity n}⟩ := rfl

@[simp, grind =] theorem models_qbQuasivariety_iff (n : ℕ) (M : Type w) [pAlgLanguage.Structure M] :
    (qbQuasivariety n).Models M ↔ (splittingQuasiIdentity n).Holds M := by
  simp [qbQuasivariety_def, Quasivariety.models_iff]

/-- The quasivariety $\mathcal{P}_n^- = \mathcal{P}_n \cap \mathrm{Mod}(\mathbf{q}_n)$. -/
def paMinus (n : ℕ) : pAlgLanguage.Quasivariety :=
  ⟨insert (splittingQuasiIdentity n) (leeVariety n).toQuasivariety.axioms⟩

theorem paMinus_def (n : ℕ) :
    paMinus n = ⟨insert (splittingQuasiIdentity n) (leeVariety n).toQuasivariety.axioms⟩ := rfl

@[simp, grind =] theorem models_paMinus_iff (n : ℕ) (M : Type w) [pAlgLanguage.Structure M] :
    (paMinus n).Models M ↔ (leeVariety n).Models M ∧ (splittingQuasiIdentity n).Holds M := by
  rw [paMinus_def, Quasivariety.models_iff, Set.forall_mem_insert, ← Quasivariety.models_iff,
    Variety.toQuasivariety_models_iff, and_comm]

/-- Semantic characterization of `(splittingQuasiIdentity n).Holds A` in any pseudocomplemented
lattice with `[OrderTop]`. -/
theorem holds_splittingQuasiIdentity_iff (n : ℕ) (A : Type*)
    [ComplPseudocomplementedLattice A] [OrderTop A] :
    @QuasiIdentity.Holds pAlgLanguage (splittingQuasiIdentity n) A (pAlgStructure A) ↔
      ∀ x : Fin n → A,
        (∀ i j : Fin n, i < j → x i ⊓ x j = ⊥) →
        (∀ i : Fin n, (x i)ᶜ = (Finset.univ.erase i).sup x) →
        Finset.univ.sup x = ⊤ := by
  let _ := pAlgStructure A
  refine ⟨fun h x hdisj hcompl ↦ ?_, fun h x hprem ↦ ?_⟩
  · have hcon := h x fun p hp ↦ ?_
    · change Term.realize x (finSupTerm ((List.finRange n).map Term.var)) = ⊤ at hcon
      rwa [realize_finSupTerm_map, toFinset_finRange] at hcon
    · rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨⟨i, j⟩, hij, rfl⟩ | ⟨i, _, rfl⟩
      · rw [List.mem_filter, decide_eq_true_eq] at hij; exact hdisj i j hij.2
      · change (x i)ᶜ = Term.realize x
          (finSupTerm (((List.finRange n).filter fun j ↦ decide (j ≠ i)).map Term.var))
        rw [realize_finSupTerm_map, toFinset_filter_ne, hcompl i]; rfl
  · have hcon := h x
      (fun i j hij ↦ hprem (pAlgInf (Term.var i) (Term.var j), pAlgBot) <|
        List.mem_append_left _ <| List.mem_map.mpr
          ⟨(i, j), List.mem_filter.mpr ⟨List.mem_product.mpr
            ⟨List.mem_finRange i, List.mem_finRange j⟩, decide_eq_true hij⟩, rfl⟩)
      (fun i ↦ by
        have hi := hprem (pAlgCompl (Term.var i),
          finSupTerm (((List.finRange n).filter fun j ↦ decide (j ≠ i)).map Term.var))
          (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        change (x i)ᶜ = Term.realize x
          (finSupTerm (((List.finRange n).filter fun j ↦ decide (j ≠ i)).map Term.var)) at hi
        rwa [realize_finSupTerm_map, toFinset_filter_ne] at hi)
    change Term.realize x (finSupTerm ((List.finRange n).map Term.var)) = ⊤
    rwa [realize_finSupTerm_map, toFinset_finRange]

private lemma inf_finset_sup_distrib {A ι : Type*} [Lattice A] [OrderBot A] [IsDistribLattice A]
    (y : A) (S : Finset ι) (f : ι → A) : y ⊓ S.sup f = S.sup fun i ↦ y ⊓ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a t _ ih => simp [IsDistribLattice.inf_sup_left, ih]

private lemma finset_sup_inf_distrib {A ι : Type*} [Lattice A] [OrderBot A] [IsDistribLattice A]
    (S : Finset ι) (f : ι → A) (y : A) : S.sup f ⊓ y = S.sup fun i ↦ f i ⊓ y := by
  rw [inf_comm, inf_finset_sup_distrib]; exact Finset.sup_congr rfl fun i _ ↦ inf_comm _ _

/-- Jankov-style splitting equivalence: for `n ≥ 1` and any distributive $p$-algebra `A`,
`splittingQuasiIdentity n` fails in `A` if and only if `LeeAlgebra n` embeds into `A`. -/
theorem not_holds_splittingQuasiIdentity_iff_exists_embedding {n : ℕ} (hn : 1 ≤ n)
    (A : Type*) [ComplPseudocomplementedLattice A] [OrderTop A] [IsDistribLattice A] :
    let _ := pAlgStructure A
    ¬ (splittingQuasiIdentity n).Holds A ↔ Nonempty (LeeAlgebra n ↪[pAlgLanguage] A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let _ := pAlgStructure A
  change ¬ @QuasiIdentity.Holds pAlgLanguage (splittingQuasiIdentity (k + 1)) A
    (pAlgStructure A) ↔ _
  rw [holds_splittingQuasiIdentity_iff]; push Not
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hdisj, hcompl, hneTop⟩
    have hdisj_ne : ∀ {i j : Fin (k + 1)}, i ≠ j → x i ⊓ x j = ⊥ := fun {i j} hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hdisj i j hlt
      · exact absurd rfl hij
      · rw [inf_comm]; exact hdisj j i hgt
    have hx_ne_bot : ∀ i : Fin (k + 1), x i ≠ ⊥ := fun i hbot ↦ by
      have htop : (Finset.univ : Finset (Fin (k + 1))).sup x = ⊤ := top_unique <| by
        calc (⊤ : A) = (⊥ : A)ᶜ := PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top.symm
          _ = (x i)ᶜ := by rw [hbot]
          _ = (Finset.univ.erase i).sup x := hcompl i
          _ ≤ Finset.univ.sup x := Finset.sup_mono (Finset.erase_subset i Finset.univ)
      exact hneTop htop
    let φ : PAlgHom (LeeAlgebra (k + 1)) A :=
      { toFun := LeeAlgebra.recTopCoe ⊤ fun S ↦ S.sup x
        map_sup' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
          · exact (top_sup_eq _).symm
          · exact (top_sup_eq _).symm
          · exact (sup_top_eq _).symm
          · rw [← LeeAlgebra.ofFinset_sup, LeeAlgebra.recTopCoe_ofFinset,
              LeeAlgebra.recTopCoe_ofFinset, LeeAlgebra.recTopCoe_ofFinset]
            exact Finset.sup_union
        map_inf' := fun a b ↦ by
          induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
          · exact (top_inf_eq _).symm
          · exact (top_inf_eq _).symm
          · exact (inf_top_eq _).symm
          · simp only [LeeAlgebra.recTopCoe_ofFinset, ← LeeAlgebra.ofFinset_inf]
            refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
              (Finset.sup_mono Finset.inter_subset_right)) ?_
            rw [inf_finset_sup_distrib]; refine Finset.sup_le fun i hi ↦ ?_
            rw [finset_sup_inf_distrib]; refine Finset.sup_le fun j hj ↦ ?_
            by_cases hij : j = i
            · subst hij; exact (inf_idem (x j)).le.trans
                (Finset.le_sup (f := x) (Finset.mem_inter.mpr ⟨hj, hi⟩))
            · rw [hdisj_ne hij]; exact bot_le
        map_bot' := by
          rw [← LeeAlgebra.ofFinset_empty, LeeAlgebra.recTopCoe_ofFinset, Finset.sup_empty]
        map_compl' := fun a ↦ by
          induction a using LeeAlgebra.recTopCoe with
          | top => exact PaperLib.ComplPseudocomplementedLattice.compl_top_eq_bot.symm
          | coe S =>
            by_cases hS : S = ∅
            · subst hS
              change LeeAlgebra.recTopCoe ⊤ (fun T ↦ T.sup x) ⊤ =
                ((∅ : Finset (Fin (k + 1))).sup x)ᶜ
              simp [PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top]
            · rw [LeeAlgebra.compl_ofFinset_of_ne_empty hS, LeeAlgebra.recTopCoe_ofFinset,
                LeeAlgebra.recTopCoe_ofFinset]
              refine le_antisymm ?_ ?_
              · rw [← PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff,
                inf_finset_sup_distrib,
                  ← le_bot_iff]
                refine Finset.sup_le fun i hi ↦ ?_
                rw [finset_sup_inf_distrib]; refine Finset.sup_le fun j hj ↦ ?_
                have hne : j ≠ i := fun h ↦ (Finset.mem_compl.mp hi) (h ▸ hj)
                rw [hdisj_ne hne]
              · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
                have hle_univ : (S.sup x)ᶜ ≤ (Finset.univ : Finset (Fin (k + 1))).sup x :=
                  (PaperLib.ComplPseudocomplementedLattice.compl_anti (Finset.le_sup hi₀)).trans
                    ((hcompl i₀).le.trans (Finset.sup_mono (Finset.erase_subset i₀ Finset.univ)))
                have huniv_eq : (Finset.univ : Finset (Fin (k + 1))).sup x = S.sup x ⊔ Sᶜ.sup x :=
                  by rw [← Finset.sup_union, Finset.union_compl]
                calc (S.sup x)ᶜ = (S.sup x)ᶜ ⊓ Finset.univ.sup x := (inf_of_le_left hle_univ).symm
                  _ = (S.sup x)ᶜ ⊓ (S.sup x ⊔ Sᶜ.sup x) := by rw [huniv_eq]
                  _ = ((S.sup x)ᶜ ⊓ S.sup x) ⊔ ((S.sup x)ᶜ ⊓ Sᶜ.sup x) :=
                    IsDistribLattice.inf_sup_left _ _ _
                  _ = (S.sup x)ᶜ ⊓ Sᶜ.sup x := by
                    rw [PaperLib.ComplPseudocomplementedLattice.compl_inf_eq_bot, bot_sup_eq]
                  _ ≤ Sᶜ.sup x := inf_le_right }
    have hsub : ∀ U V : Finset (Fin (k + 1)), U.sup x ≤ V.sup x → U ⊆ V :=
      fun U V hUV i hiU ↦ by
        by_contra hiV
        have hle2 : V.sup x ≤ (x i)ᶜ := Finset.sup_le fun j hjV ↦
          PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp
            (hdisj_ne fun h ↦ hiV (h ▸ hjV))
        exact hx_ne_bot i (le_bot_iff.mp ((le_inf le_rfl ((Finset.le_sup hiU).trans
          (hUV.trans hle2))).trans_eq
            (PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot (x i))))
    refine ⟨φ.toLanguageEmbedding fun a b hab ↦ ?_⟩
    induction a using LeeAlgebra.recTopCoe <;> induction b using LeeAlgebra.recTopCoe
    · rfl
    · exfalso; exact hneTop (top_unique <| calc (⊤ : A) = φ ⊤ := rfl
        _ = φ (LeeAlgebra.ofFinset _) := hab
        _ ≤ Finset.univ.sup x := Finset.sup_mono (Finset.subset_univ _))
    · exfalso; exact hneTop (top_unique <| calc (⊤ : A) = φ ⊤ := rfl
        _ = φ (LeeAlgebra.ofFinset _) := hab.symm
        _ ≤ Finset.univ.sup x := Finset.sup_mono (Finset.subset_univ _))
    · exact congrArg LeeAlgebra.ofFinset
        (Finset.Subset.antisymm (hsub _ _ hab.le) (hsub _ _ hab.symm.le))
  · rintro ⟨emb⟩
    let atom : Fin (k + 1) → LeeAlgebra (k + 1) := fun i ↦ LeeAlgebra.ofFinset {i}
    have hatom_disj : ∀ i j : Fin (k + 1), i < j → atom i ⊓ atom j = ⊥ := fun i j hij ↦ by
      rw [← LeeAlgebra.ofFinset_inf, ← LeeAlgebra.ofFinset_empty, LeeAlgebra.ofFinset_inj]
      exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hij.ne)
    have hatom_compl : ∀ i : Fin (k + 1), (atom i)ᶜ = (Finset.univ.erase i).sup atom := fun i ↦ by
      rw [LeeAlgebra.compl_singleton, ← LeeAlgebra.ofFinset_finsetSup]
      congr 1; ext j; simp [Finset.mem_erase]
    have hatom_sup_ne_top : (Finset.univ : Finset (Fin (k + 1))).sup atom ≠ ⊤ := by
      rw [← LeeAlgebra.ofFinset_finsetSup]; exact LeeAlgebra.ofFinset_ne_top _
    refine ⟨fun i ↦ emb (atom i), fun i j hij ↦ ?_, fun i ↦ ?_, fun htop ↦ ?_⟩
    · have hinf := emb.map_fun PAlgFunc.inf ![atom i, atom j]
      change emb (atom i ⊓ atom j) = emb (atom i) ⊓ emb (atom j) at hinf
      rw [← hinf, hatom_disj i j hij]; exact emb.map_fun PAlgFunc.bot Fin.elim0
    · have hcompl := emb.map_fun PAlgFunc.compl ![atom i]
      change emb (atom i)ᶜ = (emb (atom i))ᶜ at hcompl
      rw [← hcompl, hatom_compl i]; clear hcompl
      induction (Finset.univ.erase i) using Finset.induction_on with
      | empty => exact emb.map_fun PAlgFunc.bot Fin.elim0
      | insert a t _ ih =>
        rw [Finset.sup_insert, Finset.sup_insert, ← ih]
        exact emb.map_fun PAlgFunc.sup ![atom a, t.sup atom]
    · have hsup : emb ((Finset.univ : Finset (Fin (k + 1))).sup atom) = emb ⊤ := by
        have htopA : emb ⊤ = ⊤ := emb.map_fun PAlgFunc.top Fin.elim0; rw [htopA, ← htop]
        induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
        | empty => exact emb.map_fun PAlgFunc.bot Fin.elim0
        | insert a t _ ih =>
          rw [Finset.sup_insert, Finset.sup_insert, ← ih]
          exact emb.map_fun PAlgFunc.sup ![atom a, t.sup atom]
      exact hatom_sup_ne_top (emb.injective hsup)

end SplittingQuasiIdentity

/-! ### Finite-Algebra Quasivariety Closure (`quasivarietyClosure`) and Witnesses -/

section QuasivarietyClosure

/-- Semantic quasivariety closure `quasivarietyClosure K` of a class `K` of bundled
`L`-structures: the set of all finitary quasi-identities holding in every `M ∈ K`. -/
def quasivarietyClosure {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    L.Quasivariety :=
  ⟨{q : L.QuasiIdentity | ∀ M ∈ K, q.Holds M}⟩

theorem quasivarietyClosure_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    quasivarietyClosure K = ⟨{q : L.QuasiIdentity | ∀ M ∈ K, q.Holds M}⟩ := rfl

@[simp, grind =] theorem mem_quasivarietyClosure_axioms {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) (q : L.QuasiIdentity) :
    q ∈ (quasivarietyClosure K).axioms ↔ ∀ M ∈ K, q.Holds M := Iff.rfl

/-- Cross-universe quasivariety generated by a class `K : Set (Bundled.{w} L.Structure)`. -/
def quasivarietyOf {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : L.Quasivariety :=
  quasivarietyClosure K

theorem quasivarietyOf_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    quasivarietyOf K = quasivarietyClosure K := rfl

@[simp, grind =] theorem mem_quasivarietyOf_axioms {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) (q : L.QuasiIdentity) :
    q ∈ (quasivarietyOf K).axioms ↔ ∀ M ∈ K, q.Holds M := Iff.rfl

/-- Soundness of `quasivarietyOf K` on `ISP(K)`. -/
theorem holds_of_mem_classISP {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    {B : Type w'} [L.Structure B] {ι : Type*} (A : ι → Bundled.{w} L.Structure)
    (hA : ∀ i, A i ∈ K) (e : B ↪[L] ∀ i, A i) :
    (quasivarietyOf K).Models B :=
  (Quasivariety.Models.pi fun i q hq ↦
    (mem_quasivarietyOf_axioms K q).mp hq (A i) (hA i)).of_embedding e

/-- **Kowalski–Słomczyńska Lemma 1.6**: over a finite algebraic language `L`, every finite
`L`-structure `B` modeling `quasivarietyOf K` embeds into a finite direct product `∀ i : I, A i`
of members `A i ∈ K`. -/
theorem exists_finite_pi_embedding_of_models_quasivarietyOf {L : Language.{u, v}}
    [L.IsAlgebraic] [Finite L.Symbols] {K : Set (Bundled.{w} L.Structure)}
    {B : Type w'} [L.Structure B] [Finite B] (hB : (quasivarietyOf K).Models B) :
    ∃ (I : Type w') (_ : Fintype I) (A : I → Bundled.{w} L.Structure),
      (∀ i, A i ∈ K) ∧ Nonempty (B ↪[L] ∀ i, A i) := by
  let _ : Fintype B := Fintype.ofFinite B; let _ : DecidableEq B := Classical.decEq B
  have hfinFunc : Finite (Σ k : ℕ, L.Functions k) :=
    @Finite.of_injective (Σ k : ℕ, L.Functions k) L.Symbols _ Sum.inl Sum.inl_injective
  let _ : Fintype (Σ k : ℕ, L.Functions k) := Fintype.ofFinite (Σ k : ℕ, L.Functions k)
  let n : ℕ := Fintype.card B; let b : Fin n ≃ B := (Fintype.equivFin B).symm
  let OpAtom := Σ kf : (Σ k : ℕ, L.Functions k), Fin kf.1 → Fin n
  let atomEq : OpAtom → L.Term (Fin n) × L.Term (Fin n) := fun ⟨⟨_, f⟩, a⟩ ↦
    (Term.func f (Term.var ∘ a), Term.var (b.symm (Structure.funMap f (b ∘ a))))
  let diagPremises : List (L.Term (Fin n) × L.Term (Fin n)) :=
    (Finset.univ : Finset OpAtom).toList.map atomEq
  have hb_sat : ∀ p ∈ diagPremises, p.1.realize b = p.2.realize b := by
    intro p hp; rw [List.mem_map] at hp; obtain ⟨⟨⟨k, f⟩, a⟩, _, rfl⟩ := hp
    simp only [atomEq, Term.realize_func, Term.realize_var]; rw [b.apply_symm_apply]; rfl
  let I : Type w' := {p : B × B // p.1 ≠ p.2}; let _ : Fintype I := Fintype.ofFinite I
  have hsep : ∀ idx : I, ∃ A : Bundled.{w} L.Structure, A ∈ K ∧
      ∃ φ : B →[L] A, φ idx.val.1 ≠ φ idx.val.2 := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    let q : L.QuasiIdentity := ⟨n, diagPremises, Term.var (b.symm u), Term.var (b.symm v)⟩
    have hq_not_mem : q ∉ (quasivarietyOf K).axioms := fun hqK ↦
      huv (by simpa [q, b] using hB q hqK b hb_sat)
    rw [mem_quasivarietyOf_axioms] at hq_not_mem; push Not at hq_not_mem
    obtain ⟨A, hAK, hnotA⟩ := hq_not_mem
    rw [QuasiIdentity.holds_iff] at hnotA; push Not at hnotA
    obtain ⟨val, hval_prem, hval_ne⟩ := hnotA
    let φ : B →[L] A :=
      { toFun := fun x ↦ val (b.symm x)
        map_fun' := @fun k f xs ↦ by
          have ha : atomEq ⟨⟨k, f⟩, b.symm ∘ xs⟩ ∈ diagPremises :=
            List.mem_map.mpr ⟨⟨⟨k, f⟩, b.symm ∘ xs⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
          have hba : b ∘ (b.symm ∘ xs) = xs := funext fun i ↦ b.apply_symm_apply (xs i)
          simpa [atomEq, hba, Function.comp_def] using (hval_prem _ ha).symm
        map_rel' := @fun _ r ↦ isEmptyElim r }
    exact ⟨A, hAK, φ, hval_ne⟩
  choose A hAK φ hφ using hsep
  let π := Hom.pi φ
  refine ⟨I, inferInstance, A, hAK, ⟨⟨⟨π, fun x y hxy ↦ ?_⟩, π.map_fun', @fun _ r ↦ isEmptyElim r⟩⟩⟩
  by_contra hne; exact hφ ⟨(x, y), hne⟩ (congr_fun hxy ⟨(x, y), hne⟩)

/-- For any `m < n`, `LeeAlgebra m` satisfies `splittingQuasiIdentity n`. -/
theorem leeAlgebra_holds_splittingQuasiIdentity_of_lt {m n : ℕ} (hmn : m < n) :
    (splittingQuasiIdentity n).Holds (LeeAlgebra m) := by
  by_contra hnot
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le m) hmn
  obtain ⟨emb⟩ := (not_holds_splittingQuasiIdentity_iff_exists_embedding hn (LeeAlgebra m)).mp hnot
  have hcard := Fintype.card_le_of_injective emb emb.injective
  rw [LeeAlgebra.card_leeAlgebra, LeeAlgebra.card_leeAlgebra] at hcard
  have hpow : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hmn; omega

/-- For any `n ≥ 1`, `LeeAlgebra n` refutes `splittingQuasiIdentity n`. -/
theorem not_leeAlgebra_holds_splittingQuasiIdentity {n : ℕ} (hn : 1 ≤ n) :
    ¬ (splittingQuasiIdentity n).Holds (LeeAlgebra n) :=
  (not_holds_splittingQuasiIdentity_iff_exists_embedding hn (LeeAlgebra n)).mpr
    ⟨Embedding.refl pAlgLanguage (LeeAlgebra n)⟩

/-- Separation witness: `LeeAlgebra 2` models `qbQuasivariety 3`, whereas `LeeAlgebra 3` refutes
`splittingQuasiIdentity 3`. -/
theorem leeAlgebra_models_qb3_of_lt :
    (qbQuasivariety 3).Models (LeeAlgebra 2) ∧
      ¬ (splittingQuasiIdentity 3).Holds (LeeAlgebra 3) :=
  ⟨(models_qbQuasivariety_iff 3 (LeeAlgebra 2)).mpr
      (leeAlgebra_holds_splittingQuasiIdentity_of_lt (by decide : 2 < 3)),
   not_leeAlgebra_holds_splittingQuasiIdentity (by decide : 1 ≤ 3)⟩

/-- Strict monotonicity of the Lee variety chain `leeVarietyClass.{w}` for all `m < n`. -/
theorem strictMono_leeVarietyClass : StrictMono (leeVarietyClass.{w}) := by
  intro m n hmn; rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun B hB ↦ ?_, fun hEq ↦ ?_⟩
  · rw [mem_leeVarietyClass_iff, models_leeVariety_iff_mem_classHSP_ulift] at hB ⊢
    let eUp : ULift.{w} (LeeAlgebra m) ↪[pAlgLanguage] ULift.{w} (LeeAlgebra n) :=
      (Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm.toEmbedding.comp
        ((LeeAlgebra.embedOfLE hmn.le).comp
          (Equiv.ulift pAlgLanguage (LeeAlgebra m)).toEmbedding)
    let ePi : ULift.{w} (LeeAlgebra m) ↪[pAlgLanguage]
        (PUnit.{w + 1} → ULift.{w} (LeeAlgebra n)) :=
      (Embedding.piDiag pAlgLanguage PUnit.{w + 1} (ULift.{w} (LeeAlgebra n))).comp eUp
    have hmem : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra m)) ∈
        classHSP ({Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))} :
          Set (Bundled.{w} pAlgLanguage.Structure)) :=
      subset_classH _
        ⟨Bundled.of (c := pAlgLanguage.Structure) (PUnit.{w + 1} → ULift.{w} (LeeAlgebra n)),
          pi_mem_classP fun _ : PUnit.{w + 1} ↦ Set.mem_singleton _, ⟨ePi⟩⟩
    exact (classHSP_idem _).subset (classHSP_mono (Set.singleton_subset_iff.mpr hmem) hB)
  · have hn_mem : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)) ∈
        leeVarietyClass.{w} n :=
      (leeAlgebra_models_leeVariety n).of_equiv (Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm
    have hm_mem : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)) ∈
        leeVarietyClass.{w} m := hEq ▸ hn_mem
    have hm_lee : (leeVariety m).Models (LeeAlgebra n) :=
      hm_mem.of_equiv (Equiv.ulift pAlgLanguage (LeeAlgebra n))
    exact not_leeAlgebra_satisfies_leeEquation_of_lt hmn
      (hm_lee (leeEquation m) (Set.mem_insert _ _))

/-- Separation witness: the Lee varieties form a strictly increasing chain
$\mathcal{P}_1 \subsetneq \mathcal{P}_2 \subsetneq \mathcal{P}_3$. -/
theorem leeVariety_strictMono :
    leeVarietyClass.{w} 1 ⊂ leeVarietyClass.{w} 2 ∧
      leeVarietyClass.{w} 2 ⊂ leeVarietyClass.{w} 3 :=
  ⟨strictMono_leeVarietyClass (by decide : 1 < 2),
   strictMono_leeVarietyClass (by decide : 2 < 3)⟩

end QuasivarietyClosure

end FirstOrder.Language

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.WreathProduct.MurnaghanNakayama.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Recursive and Abelian–Cyclic Murnaghan–Nakayama Rules for Wreath Products

Under standard Lean axioms, this module deduces from Stembridge's closed ribbon-tableau rule
(`RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize`) the single-cycle rim-hook
recursion, the evaluation on unsigned permutations, and the explicit specializations to finite
abelian base groups and cyclic wreath reflection groups `G(r, 1, n) = C_r ≀ S_n`.

## Main definitions

* `TauCeti.WreathProduct.linearCharFDRep`: one-dimensional complex representation in `FDRep ℂ G`
  induced by a multiplicative character `ψ : G →* ℂˣ`.
* `TauCeti.WreathProduct.primitiveRootOfUnity`: standard primitive `r`-th root of unity
  `exp (2 * π * I / r) : ℂ`.
* `TauCeti.WreathProduct.cyclicLinearChar`: irreducible linear characters
  `Multiplicative (ZMod r) →* ℂˣ`.
* `TauCeti.WreathProduct.cyclicSimpleFamily`: complete irredundant family of simple representations
  of `Multiplicative (ZMod r)`.

## Main results

* `TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_rec`,
  `TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_inr`:
  single-cycle rim-hook recursion and unsigned-permutation evaluation for Specht–Kerber characters.
* `TauCeti.WreathProduct.cycleWord_eq_prod_of_mem_isCycleOrdering`,
  `TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_commGroup`,
  `TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_commGroup_inr`:
  abelian Murnaghan–Nakayama formulas over finite commutative base groups.
* `TauCeti.WreathProduct.cyclicSimpleFamily_pairwise_isEmpty`,
  `TauCeti.WreathProduct.card_conjClasses_multiplicative_zmod`,
  `TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_cyclic`:
  irreducibility, pairwise distinctness, and Murnaghan–Nakayama character rule for
  `Multiplicative (ZMod r) ≀ S_n`.

## References

* J. R. Stembridge, *On the eigenvalues of representations of reflection groups and wreath
  products*, Pacific J. Math. **140** (1989), 353–396, `doi:10.2140/pjm.1989.140.353`.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia Math.
  Appl. **16**, Cambridge Univ. Press (1984), `doi:10.1017/cbo9781107340732`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Grad. Texts in Math. **203**, Springer (2001),
  `doi:10.1007/978-1-4757-6804-6`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press (1995),
  `doi:10.1093/oso/9780198534891.001.0001`.
* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Representation Theory and Harmonic
  Analysis of Wreath Products of Finite Groups*, LMS Lecture Note Ser. **410**, Cambridge Univ.
  Press (2014), `doi:10.1017/cbo9781107279087`.
* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).

## Tags

wreath product, Murnaghan-Nakayama rule, ribbon tableau, cyclic group, character
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace TauCeti.WreathProduct

/-! ### 1. Single-Cycle Rim-Hook Recursion and Unsigned Permutations -/

section Stembridge

private def appendRibbonTableauStep {r t' : ℕ} (lam : MultiPartition r) (j : Fin r)
    (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') :
    MultiPartition.RibbonTableau lam (t' + 1) where
  chain := Fin.lastCases lam T'.chain
  chain_zero := by
    have h0 : (0 : Fin (t' + 2)) = (0 : Fin (t' + 1)).castSucc := rfl
    rw [h0, Fin.lastCases_castSucc, T'.chain_zero]
  chain_last := Fin.lastCases_last
  exists_isRimHook_step := Fin.lastCases
    ⟨j, by
        rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, T'.chain_last,
          Function.update_self]
        exact hrim,
     fun k hk ↦ by
        rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, T'.chain_last,
          Function.update_of_ne hk]⟩
    (fun q ↦ by
      rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact T'.exists_isRimHook_step q)

private lemma appendRibbonTableauStep_chain {r t' : ℕ} (lam : MultiPartition r) (j : Fin r)
    (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') :
    (appendRibbonTableauStep lam j nu hrim T').chain = Fin.lastCases lam T'.chain := rfl

private lemma stepIndex_appendRibbonTableauStep_last {r t' : ℕ} (lam : MultiPartition r)
    (j : Fin r) (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') :
    (appendRibbonTableauStep lam j nu hrim T').stepIndex (Fin.last t') = j := by
  rw [MultiPartition.RibbonTableau.stepIndex_eq_iff, appendRibbonTableauStep_chain]
  dsimp only
  rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, T'.chain_last,
    Function.update_self]
  exact hrim

private lemma stepIndex_appendRibbonTableauStep_castSucc {r t' : ℕ} (lam : MultiPartition r)
    (j : Fin r) (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') (q : Fin t') :
    (appendRibbonTableauStep lam j nu hrim T').stepIndex q.castSucc = T'.stepIndex q := by
  rw [MultiPartition.RibbonTableau.stepIndex_eq_iff, appendRibbonTableauStep_chain]
  dsimp only
  rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact T'.isRimHook_stepIndex q

private lemma stepHeight_appendRibbonTableauStep_last {r t' : ℕ} (lam : MultiPartition r)
    (j : Fin r) (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') :
    (appendRibbonTableauStep lam j nu hrim T').stepHeight (Fin.last t') =
      (lam j).rimHookHeight nu := by
  rw [MultiPartition.RibbonTableau.stepHeight_def, stepIndex_appendRibbonTableauStep_last,
    appendRibbonTableauStep_chain]
  dsimp only
  rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc,
    T'.chain_last, Function.update_self]

private lemma stepHeight_appendRibbonTableauStep_castSucc {r t' : ℕ} (lam : MultiPartition r)
    (j : Fin r) (nu : YoungDiagram) (hrim : (lam j).IsRimHook nu)
    (T' : MultiPartition.RibbonTableau (Function.update lam j nu) t') (q : Fin t') :
    (appendRibbonTableauStep lam j nu hrim T').stepHeight q.castSucc = T'.stepHeight q := by
  rw [MultiPartition.RibbonTableau.stepHeight_def, stepIndex_appendRibbonTableauStep_castSucc,
    appendRibbonTableauStep_chain]
  dsimp only
  rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact (MultiPartition.RibbonTableau.stepHeight_def T' q).symm

attribute [local irreducible] appendRibbonTableauStep

private def ribbonTableauOuterPeelToFun {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (T : {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'}) :
    Σ (j : Fin r) (nu : {nu ∈ (lam j).rimHookSubdiagrams | nu.card + m = (lam j).card}),
      {T' : MultiPartition.RibbonTableau (Function.update lam j nu.val) t' // T'.stepLen = α'} :=
  let j := T.val.stepIndex (Fin.last t')
  let nu := T.val.chain (Fin.last t').castSucc j
  have hrim : (lam j).IsRimHook nu := by
    have h := T.val.isRimHook_stepIndex (Fin.last t')
    rwa [Fin.succ_last, T.val.chain_last] at h
  have hlen_last : T.val.stepLen (Fin.last t') = m :=
    (congrFun T.property (Fin.last t')).trans Fin.lastCases_last
  have hcard : nu.card + m = (lam j).card := by
    rw [MultiPartition.RibbonTableau.stepLen_def, Fin.succ_last, T.val.chain_last] at hlen_last
    have hlt := hrim.card_lt
    dsimp only [j, nu] at hlt ⊢
    omega
  have hchain_penult : T.val.chain (Fin.last t').castSucc = Function.update lam j nu := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [nu]
    · rw [Function.update_of_ne hkj]
      have h := T.val.chain_succ_eq_of_ne_stepIndex (Fin.last t') hkj
      rw [Fin.succ_last, T.val.chain_last] at h
      exact h.symm
  let T' : MultiPartition.RibbonTableau (Function.update lam j nu) t' :=
    { chain := fun q ↦ T.val.chain q.castSucc
      chain_zero := T.val.chain_zero
      chain_last := hchain_penult
      exists_isRimHook_step := fun q ↦ T.val.exists_isRimHook_step q.castSucc }
  have hidx (q : Fin t') : T.val.stepIndex q.castSucc = T'.stepIndex q :=
    ((MultiPartition.RibbonTableau.stepIndex_eq_iff T' q (T.val.stepIndex q.castSucc)).mpr
      (T.val.isRimHook_stepIndex q.castSucc)).symm
  ⟨j, ⟨nu, Finset.mem_filter.mpr ⟨YoungDiagram.mem_rimHookSubdiagrams.mpr hrim, hcard⟩⟩,
    ⟨T', funext fun q ↦ by
      have hlen_q : T'.stepLen q = T.val.stepLen q.castSucc := by
        rw [MultiPartition.RibbonTableau.stepLen_def, MultiPartition.RibbonTableau.stepLen_def,
          ← hidx q]
        rfl
      rw [hlen_q]
      exact (congrFun T.property q.castSucc).trans (Fin.lastCases_castSucc q)⟩⟩

private def ribbonTableauOuterPeelInvFun {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (p : Σ (j : Fin r) (nu : {nu ∈ (lam j).rimHookSubdiagrams | nu.card + m = (lam j).card}),
      {T' : MultiPartition.RibbonTableau (Function.update lam j nu.val) t' // T'.stepLen = α'}) :
    {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'} :=
  have hrim : (lam p.1).IsRimHook p.2.1.val :=
    YoungDiagram.mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp p.2.1.property).1
  let T := appendRibbonTableauStep lam p.1 p.2.1.val hrim p.2.2.val
  ⟨T, funext fun i ↦ Fin.lastCases
    (by
      have hcard : p.2.1.val.card + m = (lam p.1).card := (Finset.mem_filter.mp p.2.1.property).2
      rw [MultiPartition.RibbonTableau.stepLen_def,
        stepIndex_appendRibbonTableauStep_last, appendRibbonTableauStep_chain]
      dsimp only
      rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.lastCases_last,
        p.2.2.val.chain_last, Function.update_self]
      omega)
    (fun q ↦ by
      rw [MultiPartition.RibbonTableau.stepLen_def,
        stepIndex_appendRibbonTableauStep_castSucc, appendRibbonTableauStep_chain]
      dsimp only
      rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc, ← MultiPartition.RibbonTableau.stepLen_def]
      exact congrFun p.2.2.property q) i⟩

private lemma ribbonTableauOuterPeelToFun_fst {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (T : {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'}) :
    (ribbonTableauOuterPeelToFun lam α' T).1 = T.val.stepIndex (Fin.last t') := rfl

private lemma ribbonTableauOuterPeelToFun_snd_fst_val {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (T : {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'}) :
    (ribbonTableauOuterPeelToFun lam α' T).2.1.val =
      T.val.chain (Fin.last t').castSucc (T.val.stepIndex (Fin.last t')) := rfl

private lemma ribbonTableauOuterPeelToFun_snd_snd_chain {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (T : {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'}) :
    (ribbonTableauOuterPeelToFun lam α' T).2.2.val.chain = fun q ↦ T.val.chain q.castSucc := rfl

private lemma ribbonTableauOuterPeelInvFun_val {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ)
    (p : Σ (j : Fin r) (nu : {nu ∈ (lam j).rimHookSubdiagrams | nu.card + m = (lam j).card}),
      {T' : MultiPartition.RibbonTableau (Function.update lam j nu.val) t' // T'.stepLen = α'}) :
    (ribbonTableauOuterPeelInvFun lam α' p).val =
      appendRibbonTableauStep lam p.1 p.2.1.val
        (YoungDiagram.mem_rimHookSubdiagrams.mp
            (Finset.mem_filter.mp p.2.1.property).1) p.2.2.val := rfl

attribute [local irreducible] ribbonTableauOuterPeelToFun ribbonTableauOuterPeelInvFun

private def ribbonTableauOuterPeelEquiv {r t' m : ℕ} (lam : MultiPartition r)
    (α' : Fin t' → ℕ) :
    {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'} ≃
      Σ (j : Fin r) (nu : {nu ∈ (lam j).rimHookSubdiagrams | nu.card + m = (lam j).card}),
        {T' : MultiPartition.RibbonTableau (Function.update lam j nu.val) t' // T'.stepLen =
            α'} where
  toFun := ribbonTableauOuterPeelToFun lam α'
  invFun := ribbonTableauOuterPeelInvFun lam α'
  left_inv T := Subtype.ext <| MultiPartition.RibbonTableau.ext <| funext fun k ↦ by
    rw [ribbonTableauOuterPeelInvFun_val, appendRibbonTableauStep_chain,
      ribbonTableauOuterPeelToFun_snd_snd_chain]
    exact Fin.lastCases (by simp) (fun q ↦ by simp) k
  right_inv p := by
    rcases p with ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩
    have hrim : (lam j).IsRimHook nu :=
      YoungDiagram.mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp hnu).1
    have hinv : (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩).val =
        appendRibbonTableauStep lam j nu hrim T' := ribbonTableauOuterPeelInvFun_val lam α' _
    have hlast_idx :
        (ribbonTableauOuterPeelToFun lam α'
          (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩)).1 = j := by
      rw [ribbonTableauOuterPeelToFun_fst, hinv, stepIndex_appendRibbonTableauStep_last]
    have hval :
        (ribbonTableauOuterPeelToFun lam α'
          (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩)).2.1.val = nu := by
      rw [ribbonTableauOuterPeelToFun_snd_fst_val,
        ← ribbonTableauOuterPeelToFun_fst lam α'
          (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩),
        hlast_idx, hinv, appendRibbonTableauStep_chain]
      dsimp only
      rw [Fin.lastCases_castSucc, T'.chain_last, Function.update_self]
    have hch :
        (ribbonTableauOuterPeelToFun lam α'
          (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩)).2.2.val.chain =
        T'.chain := by
      rw [ribbonTableauOuterPeelToFun_snd_snd_chain, hinv, appendRibbonTableauStep_chain]
      funext q
      simp
    generalize hq1 : ribbonTableauOuterPeelToFun lam α'
      (ribbonTableauOuterPeelInvFun lam α' ⟨j, ⟨nu, hnu⟩, ⟨T', hT'⟩⟩) = q₁ at hlast_idx hval hch ⊢
    rcases q₁ with ⟨j₁, ⟨nu₁, hnu₁⟩, ⟨T₁, hT₁⟩⟩
    dsimp only at hlast_idx hval hch
    subst hlast_idx
    subst hval
    obtain rfl : T₁ = T' := MultiPartition.RibbonTableau.ext hch
    rfl

private lemma cyclePartsMultiset_eq_of_isCycleOrdering {G : Type*} [Group G] {n t : ℕ}
    (π : WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π c)
    (δ : ConjClasses G)
    [DecidablePred fun i : Fin t ↦
      RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ] :
    RepresentationTheory.WreathProduct.cyclePartsMultiset π δ =
      ((Finset.univ.filter
          (fun i : Fin t ↦ RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ)).val.map
        fun i ↦ (c i).card) := by
  classical
  let eOrd := RepresentationTheory.WreathProduct.cycleOrderingEquiv π ⟨c, hc⟩
  let instSub : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      RepresentationTheory.WreathProduct.cycleClass π O = δ} := Fintype.ofFinite _
  have hparts_inst : RepresentationTheory.WreathProduct.cyclePartsMultiset π δ =
      (@Finset.univ _ instSub).val.map fun O ↦ Nat.card O.val.orbit := by
    have h := RepresentationTheory.WreathProduct.coe_rowLens_cycleType π δ (inst := instSub)
    rwa [RepresentationTheory.WreathProduct.cycleType_def,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq,
      RepresentationTheory.WreathProduct.parts_cycleClassPartition] at h
  let eSub : {i : Fin t // RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ} ≃
      {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
        RepresentationTheory.WreathProduct.cycleClass π O = δ} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨eOrd i, by
        rw [← RepresentationTheory.WreathProduct.orderedCycleClass_def]; exact hi⟩
      invFun := fun ⟨O, hO⟩ ↦ ⟨eOrd.symm O, by
        rw [RepresentationTheory.WreathProduct.orderedCycleClass_def, eOrd.apply_symm_apply, hO]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eOrd.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eOrd.apply_symm_apply _) }
  have hcard_i (i : Fin t) : Nat.card (eOrd i).orbit = (c i).card := by
    have hsymm : (RepresentationTheory.WreathProduct.cycleOrderingEquiv π).symm eOrd = ⟨c, hc⟩ :=
      (RepresentationTheory.WreathProduct.cycleOrderingEquiv π).symm_apply_apply _
    have hc_eq := RepresentationTheory.WreathProduct.card_cycleOrderingEquiv_symm π eOrd i
    rw [hsymm] at hc_eq
    exact hc_eq.symm
  let emb : {i : Fin t // RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ} ↪
      Fin t :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have himg : ((Finset.univ :
        Finset {i : Fin t //
          RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ}).map emb) =
      Finset.univ.filter
        (fun i ↦ RepresentationTheory.WreathProduct.orderedCycleClass π hc i = δ) := by
    ext i; simp [emb]
  rw [hparts_inst, ← Finset.map_univ_equiv eSub, Finset.map_val, Multiset.map_map,
    ← himg, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ ↦ hcard_i x.val

private noncomputable def appendSumEquiv {n m : ℕ} (hmn : m ≤ n) : Fin (n - m) ⊕ Fin m ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))

private noncomputable def appendEmbL {n m : ℕ} (hmn : m ≤ n) : Fin (n - m) ↪ Fin n :=
  ⟨fun x ↦ appendSumEquiv hmn (Sum.inl x),
    fun _ _ h ↦ Sum.inl.inj ((appendSumEquiv hmn).injective h)⟩

private noncomputable def appendEmbR {n m : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun k ↦ appendSumEquiv hmn (Sum.inr k),
    fun _ _ h ↦ Sum.inr.inj ((appendSumEquiv hmn).injective h)⟩

private noncomputable def appendCycleWreath {G : Type*} [Group G] {n m : ℕ} (hmn : m ≤ n)
    (g₀ : G) (π' : WreathProduct G (Fin (n - m))) : WreathProduct G (Fin n) :=
  congr (appendSumEquiv hmn)
    ⟨Sum.elim π'.left (fun k : Fin m ↦ if k.val = 0 then g₀ else 1),
      Equiv.Perm.sumCongr π'.right (finRotate m)⟩

private noncomputable def appendCycleFinsets {n m t' : ℕ} (hmn : m ≤ n)
    (c' : Fin t' → Finset (Fin (n - m))) : Fin (t' + 1) → Finset (Fin n) :=
  Fin.lastCases (Finset.univ.map (appendEmbR hmn)) (fun i ↦ (c' i).map (appendEmbL hmn))

private lemma finRotate_pow_zero {m : ℕ} (hm1 : 1 ≤ m) :
    ∀ (r : ℕ) (hr : r < m), (finRotate m ^ r) ⟨0, hm1⟩ = ⟨r, hr⟩ := by
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp hm1).ne'
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    have hne0 : (⟨r, by omega⟩ : Fin (k₀ + 1)) ≠ Fin.last k₀ := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
    have hstep : finRotate (k₀ + 1) ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
      ext; rw [coe_finRotate_of_ne_last hne0]
    subst hk₀; exact hstep

private lemma zpow_inv_cancel_nat {α : Type*} (σ : Equiv.Perm α) (m : ℕ) (x : α) :
    (σ ^ (m + 1)) ((σ ^ Int.negSucc m) x) = x := by
  rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
    show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero, Equiv.Perm.coe_one, id_eq]

private lemma sumCongr_zpow {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) (w : ℤ)
    (u : α ⊕ β) : (Equiv.Perm.sumCongr σ τ ^ w) u = Sum.map (σ ^ w) (τ ^ w) u := by
  have hnat (s : ℕ) (u : α ⊕ β) :
      (Equiv.Perm.sumCongr σ τ ^ s) u = Sum.map (σ ^ s) (τ ^ s) u := by
    induction s with
    | zero => cases u <;> rfl
    | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', pow_succ']; cases u <;> rfl
  cases w with
  | ofNat s => exact hnat s u
  | negSucc s =>
    apply (Equiv.Perm.sumCongr σ τ ^ (s + 1)).injective
    conv_lhs => rw [zpow_inv_cancel_nat]
    rw [hnat (s + 1)]
    cases u <;> (dsimp only [Sum.map_inl, Sum.map_inr]; rw [zpow_inv_cancel_nat])

private lemma appendCycleWreath_right_zpow {G : Type*} [Group G] {n m : ℕ} (hmn : m ≤ n)
    (g₀ : G) (π' : WreathProduct G (Fin (n - m))) (w : ℤ) (u : Fin (n - m) ⊕ Fin m) :
    ((appendCycleWreath hmn g₀ π').right ^ w) (appendSumEquiv hmn u) =
      appendSumEquiv hmn ((Equiv.Perm.sumCongr π'.right (finRotate m) ^ w) u) := by
  have hr : (appendCycleWreath hmn g₀ π').right =
      (appendSumEquiv hmn).permCongr (Equiv.Perm.sumCongr π'.right (finRotate m)) :=
    congr_right (appendSumEquiv hmn) _
  have hnat (s : ℕ) (u : Fin (n - m) ⊕ Fin m) :
      ((appendCycleWreath hmn g₀ π').right ^ s) (appendSumEquiv hmn u) =
        appendSumEquiv hmn ((Equiv.Perm.sumCongr π'.right (finRotate m) ^ s) u) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; simp [hr]
  cases w with
  | ofNat s => exact hnat s u
  | negSucc s =>
    apply ((appendCycleWreath hmn g₀ π').right ^ (s + 1)).injective
    conv_lhs => rw [zpow_inv_cancel_nat]
    rw [hnat (s + 1), zpow_inv_cancel_nat]

private lemma isCycleOrdering_appendCycleWreath {G : Type*} [Group G] {n m t' : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (g₀ : G) (π' : WreathProduct G (Fin (n - m)))
    {c' : Fin t' → Finset (Fin (n - m))}
    (hc' : RepresentationTheory.WreathProduct.IsCycleOrdering π' c') :
    RepresentationTheory.WreathProduct.IsCycleOrdering
      (appendCycleWreath hmn g₀ π') (appendCycleFinsets hmn c') := by
  have hdisj_lr (q : Fin t') :
      Disjoint (Finset.univ.map (appendEmbR hmn)) ((c' q).map (appendEmbL hmn)) := by
    simp only [Finset.disjoint_left, Finset.mem_map, appendEmbL, appendEmbR]
    rintro _ ⟨k, _, rfl⟩ ⟨x, _, hEq⟩
    exact absurd ((appendSumEquiv hmn).injective hEq) (by simp)
  rw [RepresentationTheory.WreathProduct.isCycleOrdering_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun q ↦ ?_) i
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
      simp [appendCycleFinsets]
    · simp [appendCycleFinsets, hc'.nonempty q]
  · intro i j
    refine Fin.lastCases ?_ (fun q ↦ ?_) i <;> refine Fin.lastCases ?_ (fun p ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _
      dsimp only [Function.onFun, appendCycleFinsets]
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact hdisj_lr p
    · intro _
      dsimp only [Function.onFun, appendCycleFinsets]
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact (hdisj_lr q).symm
    · intro hij
      have hqp : q ≠ p := fun h ↦ hij (congrArg Fin.castSucc h)
      simp only [appendCycleFinsets, Fin.lastCases_castSucc, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      obtain rfl : y = x := (appendEmbL hmn).injective hEq
      exact Finset.disjoint_left.mp (hc'.pairwise_disjoint hqp) hx hy
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases hsu : (appendSumEquiv hmn).symm y with x | k
    · obtain ⟨q, -, hxq⟩ := Finset.mem_biUnion.mp
        (hc'.biUnion_eq_univ.symm ▸ Finset.mem_univ x : x ∈ Finset.univ.biUnion c')
      have hy_inl : appendEmbL hmn x = y := by
        change appendSumEquiv hmn (Sum.inl x) = y
        rw [← hsu, (appendSumEquiv hmn).apply_symm_apply]
      refine ⟨q.castSucc, ?_⟩
      dsimp only [appendCycleFinsets]
      rw [Fin.lastCases_castSucc, Finset.mem_map]
      exact ⟨x, hxq, hy_inl⟩
    · have hy_inr : appendEmbR hmn k = y := by
        change appendSumEquiv hmn (Sum.inr k) = y
        rw [← hsu, (appendSumEquiv hmn).apply_symm_apply]
      refine ⟨Fin.last t', ?_⟩
      dsimp only [appendCycleFinsets]
      rw [Fin.lastCases_last, Finset.mem_map]
      exact ⟨k, Finset.mem_univ k, hy_inr⟩
  · intro i
    refine Fin.lastCases ?_ (fun q ↦ ?_) i <;> intro y hy
    · simp only [appendCycleFinsets, Fin.lastCases_last, Finset.mem_map] at hy
      obtain ⟨k, -, rfl⟩ := hy
      have horb_all (a : Fin m) :
          appendEmbR hmn a ∈ MulAction.orbit (Subgroup.zpowers (appendCycleWreath hmn g₀ π').right)
            (appendEmbR hmn ⟨0, hm1⟩) := by
        refine ⟨⟨(appendCycleWreath hmn g₀ π').right ^ a.val,
          Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩, ?_⟩
        simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
        change ((appendCycleWreath hmn g₀ π').right ^ (a.val : ℤ))
          (appendSumEquiv hmn (Sum.inr ⟨0, hm1⟩)) = appendSumEquiv hmn (Sum.inr a)
        rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inr, zpow_natCast,
          finRotate_pow_zero hm1]
      rw [MulAction.orbit_eq_iff.mpr (horb_all k)]
      ext z
      simp only [appendCycleFinsets, Fin.lastCases_last, Finset.coe_map, Set.mem_image]
      refine ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ horb_all a, ?_⟩
      rintro ⟨⟨_, w, rfl⟩, rfl⟩
      simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
      refine ⟨(finRotate m ^ w) ⟨0, hm1⟩, Finset.mem_univ _, ?_⟩
      change appendSumEquiv hmn (Sum.inr ((finRotate m ^ w) ⟨0, hm1⟩)) =
        ((appendCycleWreath hmn g₀ π').right ^ w) (appendSumEquiv hmn (Sum.inr ⟨0, hm1⟩))
      rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inr]
    · simp only [appendCycleFinsets, Fin.lastCases_castSucc, Finset.mem_map] at hy
      obtain ⟨x, hxq, rfl⟩ := hy
      ext z
      simp only [appendCycleFinsets, Fin.lastCases_castSucc, Finset.coe_map, Set.mem_image]
      rw [hc'.coe_eq_orbit hxq]
      constructor
      · rintro ⟨y, ⟨⟨_, w, rfl⟩, rfl⟩, rfl⟩
        refine ⟨⟨(appendCycleWreath hmn g₀ π').right ^ w,
          Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) w⟩, ?_⟩
        simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
        change ((appendCycleWreath hmn g₀ π').right ^ w) (appendSumEquiv hmn (Sum.inl x)) =
          appendSumEquiv hmn (Sum.inl ((π'.right ^ w) x))
        rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inl]
      · rintro ⟨⟨_, w, rfl⟩, rfl⟩
        simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
        refine ⟨(π'.right ^ w) x, ⟨⟨π'.right ^ w, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) w⟩,
          rfl⟩, ?_⟩
        change appendSumEquiv hmn (Sum.inl ((π'.right ^ w) x)) =
          ((appendCycleWreath hmn g₀ π').right ^ w) (appendSumEquiv hmn (Sum.inl x))
        rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inl]

private lemma exists_append_cycle_of_cyclePartsMultiset {G : Type*} [Group G]
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (γ : ConjClasses G)
    (π : WreathProduct G (Fin n)) (π' : WreathProduct G (Fin (n - m)))
    (hγ : RepresentationTheory.WreathProduct.cyclePartsMultiset π γ =
      m ::ₘ RepresentationTheory.WreathProduct.cyclePartsMultiset π' γ)
    (hne : ∀ δ : ConjClasses G, δ ≠ γ →
      RepresentationTheory.WreathProduct.cyclePartsMultiset π δ =
        RepresentationTheory.WreathProduct.cyclePartsMultiset π' δ) :
    ∃ (t' : ℕ) (c' : Fin t' → Finset (Fin (n - m)))
      (hc' : RepresentationTheory.WreathProduct.IsCycleOrdering π' c')
      (π_tilde : WreathProduct G (Fin n)) (c_tilde : Fin (t' + 1) → Finset (Fin n))
      (hc_tilde : RepresentationTheory.WreathProduct.IsCycleOrdering π_tilde c_tilde),
      IsConj π π_tilde ∧
      (∀ i : Fin t', (c_tilde i.castSucc).card = (c' i).card) ∧
      (c_tilde (Fin.last t')).card = m ∧
      (∀ i : Fin t',
        RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i.castSucc =
          RepresentationTheory.WreathProduct.orderedCycleClass π' hc' i) ∧
      RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde (Fin.last t') = γ := by
  classical
  -- Step 1: Choose an ordered cycle decomposition of `π'` and extend it by an `m`-cycle
  -- of class `γ`.
  obtain ⟨t', c', hc'⟩ := RepresentationTheory.WreathProduct.exists_isCycleOrdering π'
  let g₀ : G := (ConjClasses.exists_rep γ).choose
  have hg₀ : ConjClasses.mk g₀ = γ := (ConjClasses.exists_rep γ).choose_spec
  let π_tilde := appendCycleWreath hmn g₀ π'
  let c_tilde := appendCycleFinsets hmn c'
  have hc_tilde : RepresentationTheory.WreathProduct.IsCycleOrdering π_tilde c_tilde :=
    isCycleOrdering_appendCycleWreath hm1 hmn g₀ π' hc'
  have hcard_cast (i : Fin t') : (c_tilde i.castSucc).card = (c' i).card := by
    simp [c_tilde, appendCycleFinsets]
  have hcard_last : (c_tilde (Fin.last t')).card = m := by simp [c_tilde, appendCycleFinsets]
  -- Step 2: Match ordered cycle classes of `π_tilde` with those of `π'` and `γ`.
  have hcls_cast (i : Fin t') :
      RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i.castSucc =
        RepresentationTheory.WreathProduct.orderedCycleClass π' hc' i := by
    let x := (hc'.nonempty i).choose
    have hx : x ∈ c' i := (hc'.nonempty i).choose_spec
    have hx_tilde : appendEmbL hmn x ∈ c_tilde i.castSucc := by
      simp only [c_tilde, appendCycleFinsets, Fin.lastCases_castSucc, Finset.mem_map]
      exact ⟨x, hx, rfl⟩
    rw [RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord
        π_tilde hc_tilde hx_tilde,
      RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord π' hc' hx]
    congr 1
    rw [cycleWord_def, cycleWord_def,
      show Nat.card (MulAction.orbit (Subgroup.zpowers π_tilde.right) (appendEmbL hmn x)) =
          Nat.card (MulAction.orbit (Subgroup.zpowers π'.right) x) by
        rw [← hc_tilde.coe_eq_orbit hx_tilde, ← hc'.coe_eq_orbit hx, Nat.card_coe_set_eq,
          Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, hcard_cast]]
    congr 2; ext s
    change π_tilde.left ((π_tilde.right ^ (s : ℤ)) (appendSumEquiv hmn (Sum.inl x))) =
      π'.left ((π'.right ^ s) x)
    rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inl, zpow_natCast]
    simp [π_tilde, appendCycleWreath, congr_left]
  have hcls_last :
      RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde (Fin.last t') = γ := by
    let x₀ := appendEmbR hmn ⟨0, hm1⟩
    have hx₀ : x₀ ∈ c_tilde (Fin.last t') := by
      simp only [c_tilde, appendCycleFinsets, Fin.lastCases_last, Finset.mem_map]
      exact ⟨⟨0, hm1⟩, Finset.mem_univ _, rfl⟩
    rw [RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord π_tilde hc_tilde hx₀,
      ← hg₀]
    congr 1
    obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp hm1).ne'
    rw [cycleWord_def, show Nat.card (MulAction.orbit (Subgroup.zpowers π_tilde.right) x₀) = m by
        rw [← hc_tilde.coe_eq_orbit hx₀, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard_last],
      hk₀, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    have hrest : (((List.map Nat.succ (List.range k₀)).reverse.map
        fun r ↦ π_tilde.left ((π_tilde.right ^ r) x₀)).prod) = 1 := by
      apply List.prod_eq_one
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_reverse, List.mem_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      change π_tilde.left ((π_tilde.right ^ ((q + 1 : ℕ) : ℤ))
        (appendSumEquiv hmn (Sum.inr ⟨0, hm1⟩))) = 1
      rw [appendCycleWreath_right_zpow, sumCongr_zpow, Sum.map_inr, zpow_natCast,
        finRotate_pow_zero hm1 (q + 1) (by rw [List.mem_range] at hq; omega)]
      simp [π_tilde, appendCycleWreath, congr_left]
    rw [hrest, one_mul]
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, π_tilde, appendCycleWreath, congr_left]
    change Sum.elim π'.left (fun k : Fin m ↦ if k.val = 0 then g₀ else 1)
      ((appendSumEquiv hmn).symm (appendSumEquiv hmn (Sum.inr ⟨0, hm1⟩))) = g₀
    rw [(appendSumEquiv hmn).symm_apply_apply]
    rfl
  -- Step 3: Compare cycle-part multisets to prove `IsConj π π_tilde`.
  have hmult_tilde (δ : ConjClasses G) :
      RepresentationTheory.WreathProduct.cyclePartsMultiset π_tilde δ =
        (if δ = γ then {m} else 0) +
          RepresentationTheory.WreathProduct.cyclePartsMultiset π' δ := by
    rw [cyclePartsMultiset_eq_of_isCycleOrdering π_tilde hc_tilde δ,
      cyclePartsMultiset_eq_of_isCycleOrdering π' hc' δ,
      show (Finset.univ : Finset (Fin (t' + 1))) =
        insert (Fin.last t') (Finset.univ.map Fin.castSuccEmb) by
        ext i; refine Fin.lastCases ?_ (fun q ↦ ?_) i <;> simp, Finset.filter_insert]
    have hflt_map (P : ConjClasses G) :
        ((Finset.univ.map Fin.castSuccEmb).filter
          (fun i ↦
            RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i = P)).val.map
            (fun i ↦ (c_tilde i).card) =
        (Finset.univ.filter
          (fun i : Fin t' ↦
            RepresentationTheory.WreathProduct.orderedCycleClass π' hc' i = P)).val.map
          (fun i ↦ (c' i).card) := by
      rw [show (Finset.univ.map Fin.castSuccEmb).filter
            (fun i ↦
              RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i = P) =
          (Finset.univ.filter
            (fun i : Fin t' ↦
              RepresentationTheory.WreathProduct.orderedCycleClass π' hc' i = P)).map
            Fin.castSuccEmb by
          ext i; refine Fin.lastCases ?_ (fun q ↦ ?_) i <;> simp [hcls_cast],
        Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ ↦ hcard_cast q
    by_cases hδ : δ = γ
    · rw [ite_eq_left hδ, ite_eq_left (hcls_last.trans hδ.symm),
        Finset.insert_val_of_notMem (by simp), Multiset.map_cons, hcard_last,
        Multiset.singleton_add, hflt_map]
    · rw [ite_eq_right hδ, ite_eq_right (fun h ↦ hδ (h.symm.trans hcls_last)), zero_add, hflt_map]
  refine ⟨t', c', hc', π_tilde, c_tilde, hc_tilde, ?_, hcard_cast, hcard_last, hcls_cast, hcls_last⟩
  rw [RepresentationTheory.WreathProduct.isConj_iff_cycleType_eq]
  funext δ
  have hparts_eq :
      RepresentationTheory.WreathProduct.cyclePartsMultiset π δ =
        RepresentationTheory.WreathProduct.cyclePartsMultiset π_tilde δ := by
    rw [hmult_tilde]
    by_cases hδ : δ = γ
    · subst hδ; rw [ite_eq_left rfl, hγ, Multiset.singleton_add]
    · rw [ite_eq_right hδ, zero_add, hne δ hδ]
  apply YoungDiagram.equivListRowLens.injective
  ext1
  simp only [RepresentationTheory.WreathProduct.cycleType_def,
    YoungDiagram.equivListRowLens_apply_coe,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    RepresentationTheory.WreathProduct.parts_cycleClassPartition, hparts_eq]

/-- **Single-cycle recursive Murnaghan–Nakayama rule**: if `1 ≤ m`, `m ≤ n`, `γ : ConjClasses G`,
`π : WreathProduct G (Fin n)`, and `π' : WreathProduct G (Fin (n - m))` satisfy
`cyclePartsMultiset π γ = m ::ₘ cyclePartsMultiset π' γ` and
`cyclePartsMultiset π δ = cyclePartsMultiset π' δ` for all `δ ≠ γ`, then
`(spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).character π` expands recursively by removing a single
rim hook of size `m` from each component `lam j`. -/
theorem character_spechtKerberFDRepOfSize_rec {G : Type*} [Group G] [Finite G] {r n m : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) (hlam : MultiPartition.size lam = n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (γ : ConjClasses G)
    (π : WreathProduct G (Fin n)) (π' : WreathProduct G (Fin (n - m)))
    (hγ : RepresentationTheory.WreathProduct.cyclePartsMultiset π γ =
      m ::ₘ RepresentationTheory.WreathProduct.cyclePartsMultiset π' γ)
    (hne : ∀ δ : ConjClasses G, δ ≠ γ →
      RepresentationTheory.WreathProduct.cyclePartsMultiset π δ =
        RepresentationTheory.WreathProduct.cyclePartsMultiset π' δ) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).character π =
      ∑ j : Fin r,
        RepresentationTheory.WreathProduct.classCharacter (E j) γ *
          ∑ nu : {nu ∈ (lam j).rimHookSubdiagrams | nu.card + m = (lam j).card},
            (-1 : ℂ) ^ (lam j).rimHookHeight nu.val *
              (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E (n - m)
                ⟨Function.update lam j nu.val,
                  RepresentationTheory.WreathProduct.size_update_of_card_add hlam
                    (Finset.mem_filter.mp nu.property).2⟩).character π' := by
  classical
  -- Step 1: Replace `π` by its conjugate `π_tilde` appending a cycle of length `m` and class `γ`.
  obtain ⟨t', c', hc', π_tilde, c_tilde, hc_tilde, hconj, hcard_cast, hcard_last,
    hcls_cast, hcls_last⟩ := exists_append_cycle_of_cyclePartsMultiset hm1 hmn γ π π' hγ hne
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj.symm
  rw [← hg,
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).char_conj
      π_tilde g,
    RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize
      E lam hlam π_tilde hc_tilde]
  -- Step 2: Reindex `RibbonTableau lam (t' + 1)` via the outer rim-hook peel equivalence.
  let α' : Fin t' → ℕ := fun i ↦ (c' i).card
  let eLen : {T : MultiPartition.RibbonTableau lam (t' + 1) //
      T.stepLen = fun i ↦ (c_tilde i).card} ≃
      {T : MultiPartition.RibbonTableau lam (t' + 1) // T.stepLen = Fin.lastCases m α'} :=
    Equiv.subtypeEquivRight fun T ↦ by
      rw [show (fun i : Fin (t' + 1) ↦ (c_tilde i).card) = Fin.lastCases m α' from
        funext fun i ↦ Fin.lastCases (by simp [hcard_last]) (fun q ↦ by simp [hcard_cast, α']) i]
  let fSum (T : MultiPartition.RibbonTableau lam (t' + 1)) : ℂ :=
    (∏ i : Fin (t' + 1), (-1 : ℂ) ^ T.stepHeight i) *
      ∏ i : Fin (t' + 1),
        RepresentationTheory.WreathProduct.classCharacter (E (T.stepIndex i))
          (RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i)
  have heLen_val (T : {T : MultiPartition.RibbonTableau lam (t' + 1) //
      T.stepLen = Fin.lastCases m α'}) : (eLen.symm T).val = T.val := rfl
  change ∑ T : {T : MultiPartition.RibbonTableau lam (t' + 1) //
      T.stepLen = fun i ↦ (c_tilde i).card}, fSum T.val = _
  rw [← Equiv.sum_comp eLen.symm]
  simp_rw [heLen_val]
  rw [← Equiv.sum_comp (ribbonTableauOuterPeelEquiv lam α').symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize E
      (Function.update lam j nu.val)
      (RepresentationTheory.WreathProduct.size_update_of_card_add hlam
        (Finset.mem_filter.mp nu.property).2) π' hc',
    Finset.mul_sum, Finset.mul_sum]
  -- Step 3: Factor the last step's sign and base character out of each peeled tableau `T'`.
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  let T := ((ribbonTableauOuterPeelEquiv lam α').symm ⟨j, nu, T'⟩).val
  have hhrim : (lam j).IsRimHook nu.val :=
    YoungDiagram.mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp nu.property).1
  have hT_eq : T = appendRibbonTableauStep lam j nu.val hhrim T'.val :=
    ribbonTableauOuterPeelInvFun_val lam α' _
  have hidx_last : T.stepIndex (Fin.last t') = j := by
    rw [hT_eq, stepIndex_appendRibbonTableauStep_last]
  have hidx_cast (q : Fin t') : T.stepIndex q.castSucc = T'.val.stepIndex q := by
    rw [hT_eq, stepIndex_appendRibbonTableauStep_castSucc]
  have hht_last : T.stepHeight (Fin.last t') = (lam j).rimHookHeight nu.val := by
    rw [hT_eq, stepHeight_appendRibbonTableauStep_last]
  have hht_cast (q : Fin t') : T.stepHeight q.castSucc = T'.val.stepHeight q := by
    rw [hT_eq, stepHeight_appendRibbonTableauStep_castSucc]
  have hprod1 : (∏ q : Fin t', (-1 : ℂ) ^ T.stepHeight q.castSucc) =
      ∏ q : Fin t', (-1 : ℂ) ^ T'.val.stepHeight q :=
    Finset.prod_congr rfl fun q _ ↦ by rw [hht_cast]
  have hprod2 : (∏ q : Fin t',
        RepresentationTheory.WreathProduct.classCharacter (E (T.stepIndex q.castSucc))
          (RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde q.castSucc)) =
      ∏ q : Fin t',
        RepresentationTheory.WreathProduct.classCharacter (E (T'.val.stepIndex q))
          (RepresentationTheory.WreathProduct.orderedCycleClass π' hc' q) :=
    Finset.prod_congr rfl fun q _ ↦ by rw [hidx_cast, hcls_cast]
  dsimp only [fSum]
  change (∏ i : Fin (t' + 1), (-1 : ℂ) ^ T.stepHeight i) *
      (∏ i : Fin (t' + 1),
        RepresentationTheory.WreathProduct.classCharacter (E (T.stepIndex i))
          (RepresentationTheory.WreathProduct.orderedCycleClass π_tilde hc_tilde i)) =
    RepresentationTheory.WreathProduct.classCharacter (E j) γ *
      ((-1 : ℂ) ^ (lam j).rimHookHeight nu.val *
        ((∏ q : Fin t', (-1 : ℂ) ^ T'.val.stepHeight q) *
          ∏ q : Fin t',
            RepresentationTheory.WreathProduct.classCharacter (E (T'.val.stepIndex q))
              (RepresentationTheory.WreathProduct.orderedCycleClass π' hc' q)))
  rw [Fin.prod_univ_castSucc (n := t'), Fin.prod_univ_castSucc (n := t'),
    hht_last, hidx_last, hcls_last, hprod1, hprod2]
  ring

/-- **Trivial-color evaluation of Stembridge's Murnaghan–Nakayama rule**: on an unsigned
permutation `SemidirectProduct.inr σ : WreathProduct G (Fin n)` with ordered cycle decomposition
`hc : IsCycleOrdering (SemidirectProduct.inr σ) c`, each cycle class is `ConjClasses.mk 1` and
each base character factor evaluates to `Module.finrank ℂ (E (T.1.stepIndex i))`. -/
theorem character_spechtKerberFDRepOfSize_inr {G : Type*} [Group G] [Finite G] {r n t : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) (hlam : MultiPartition.size lam = n)
    (σ : Equiv.Perm (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering
      (SemidirectProduct.inr σ : WreathProduct G (Fin n)) c) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).character
        (SemidirectProduct.inr σ : WreathProduct G (Fin n)) =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i) *
          ∏ i : Fin t, (Module.finrank ℂ (E (T.val.stepIndex i)) : ℂ) := by
  rw [RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize E lam hlam _ hc]
  exact Finset.sum_congr rfl fun T _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
    rw [RepresentationTheory.WreathProduct.orderedCycleClass_def,
      RepresentationTheory.WreathProduct.cycleClass_inr,
      RepresentationTheory.WreathProduct.classCharacter_mk_one])

end Stembridge

/-! ### 2. Abelian and Cyclic Specializations -/

section AbelianAndCyclic

/-- One-dimensional complex representation in `FDRep ℂ G` induced by a multiplicative character
`ψ : G →* ℂˣ`. -/
noncomputable def linearCharFDRep {G : Type*} [Group G] (ψ : G →* ℂˣ) : FDRep ℂ G :=
  FDRep.ofLinearCharacter ψ

/-- Definitional unfolding of `TauCeti.WreathProduct.linearCharFDRep`. -/
theorem linearCharFDRep_def {G : Type*} [Group G] (ψ : G →* ℂˣ) :
    linearCharFDRep ψ = FDRep.ofLinearCharacter ψ := (rfl)

/-- The character of `linearCharFDRep ψ` at `g : G` is `(ψ g : ℂ)`. -/
@[simp, grind =]
theorem character_linearCharFDRep {G : Type*} [Group G] (ψ : G →* ℂˣ) (g : G) :
    (linearCharFDRep ψ).character g = (ψ g : ℂ) := FDRep.char_ofLinearCharacter ψ g

/-- Evaluating `classCharacter (linearCharFDRep ψ)` on `ConjClasses.mk g` returns `(ψ g : ℂ)`. -/
@[grind =]
theorem classCharacter_linearCharFDRep {G : Type*} [Group G] (ψ : G →* ℂˣ) (g : G) :
    RepresentationTheory.WreathProduct.classCharacter (linearCharFDRep ψ) (ConjClasses.mk g) =
      (ψ g : ℂ) := by
  rw [RepresentationTheory.WreathProduct.classCharacter_mk, character_linearCharFDRep]

private lemma list_range_map_prod_eq_fin_prod {M : Type*} [CommMonoid M] :
    ∀ (m : ℕ) (f : ℕ → M), ((List.range m).map f).prod = ∏ j : Fin m, f j
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, list_range_map_prod_eq_fin_prod m f, Fin.prod_univ_castSucc]
    rfl

/-- Over a commutative base group `G`, the ordered cycle word `π.cycleWord x` at any point
`x ∈ c i` of an ordered cycle decomposition `hc : IsCycleOrdering π c` equals the unordered
cycle product `∏ y ∈ c i, π.left y`. -/
theorem cycleWord_eq_prod_of_mem_isCycleOrdering {G : Type*} [CommGroup G] {n t : ℕ}
    (π : WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π c)
    {i : Fin t} {x : Fin n} (hx : x ∈ c i) : π.cycleWord x = ∏ y ∈ c i, π.left y := by
  classical
  have horb : (c i : Set (Fin n)) = MulAction.orbit (Subgroup.zpowers π.right) x :=
    hc.coe_eq_orbit hx
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers π.right) x) = (c i).card := by
    rw [← horb, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hm_per : Function.minimalPeriod π.right x = (c i).card := by
    have h1 : Function.minimalPeriod π.right x = Function.minimalPeriod (π.right • ·) x := rfl
    rw [h1, MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, hcard]
  let fPt : Fin (c i).card → c i := fun j ↦ ⟨(π.right ^ (j : ℕ)) x, by
    rw [← Finset.mem_coe, horb]
    exact ⟨⟨π.right ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩, rfl⟩⟩
  have hinj_lt {a b : Fin (c i).card} (hab : (a : ℕ) < (b : ℕ)) : fPt a ≠ fPt b := fun h ↦ by
    have hper : Function.IsPeriodicPt π.right ((b : ℕ) - (a : ℕ)) x := by
      change (π.right ^ ((b : ℕ) - (a : ℕ))) x = x
      exact (π.right ^ (a : ℕ)).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
        exact (congrArg Subtype.val h).symm)
    have hm_le := hper.minimalPeriod_le (Nat.sub_pos_of_lt hab)
    omega
  have hinj : Function.Injective fPt := fun a b h ↦ by
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hab | hab | hab
    · exact (hinj_lt hab h).elim
    · exact Fin.ext hab
    · exact (hinj_lt hab h.symm).elim
  let ePt : Fin (c i).card ≃ c i := Equiv.ofBijective fPt
    ((Fintype.bijective_iff_injective_and_card fPt).mpr ⟨hinj, by simp⟩)
  rw [cycleWord_def, hcard, List.map_reverse, List.prod_reverse, list_range_map_prod_eq_fin_prod,
    Fintype.prod_equiv ePt (fun j : Fin (c i).card ↦ π.left ((π.right ^ (j : ℕ)) x))
      (fun y : c i ↦ π.left y.val) fun _ ↦ rfl, Finset.prod_coe_sort]

/-- **Abelian Murnaghan–Nakayama rule**: for a finite commutative base group `G`, linear characters
`ψ : Fin r → (G →* ℂˣ)`, and `π : WreathProduct G (Fin n)` with ordered cycle decomposition
`hc : IsCycleOrdering π c`,
`(spechtKerberFDRepOfSize (fun j ↦ linearCharFDRep (ψ j)) n ⟨lam, hlam⟩).character π`
evaluates each cycle factor at the unordered cycle product `∏ y ∈ c i, π.left y`. -/
theorem character_spechtKerberFDRepOfSize_commGroup {G : Type*} [CommGroup G] [Finite G] {r n t : ℕ}
    (ψ : Fin r → (G →* ℂˣ)) (lam : MultiPartition r) (hlam : MultiPartition.size lam = n)
    (π : WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π c) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
        (fun j ↦ linearCharFDRep (ψ j)) n ⟨lam, hlam⟩).character π =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i) *
          ∏ i : Fin t, (ψ (T.val.stepIndex i) (∏ y ∈ c i, π.left y) : ℂ) := by
  rw [RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize _ lam hlam π hc]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  let x := (hc.nonempty i).choose
  have hx : x ∈ c i := (hc.nonempty i).choose_spec
  rw [RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord π hc hx,
    cycleWord_eq_prod_of_mem_isCycleOrdering π hc hx, classCharacter_linearCharFDRep]

/-- **Unsigned permutation evaluation over a finite commutative base group**: for any family of
linear characters `ψ : Fin r → (G →* ℂˣ)` on a finite commutative group `G` and any unsigned
permutation `SemidirectProduct.inr σ`, the character of `spechtKerberFDRepOfSize` is independent
of `G` and `ψ`. -/
theorem character_spechtKerberFDRepOfSize_commGroup_inr {G : Type*} [CommGroup G] [Finite G]
    {r n t : ℕ} (ψ : Fin r → (G →* ℂˣ)) (lam : MultiPartition r)
    (hlam : MultiPartition.size lam = n) (σ : Equiv.Perm (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering
      (SemidirectProduct.inr σ : WreathProduct G (Fin n)) c) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
        (fun j ↦ linearCharFDRep (ψ j)) n ⟨lam, hlam⟩).character
        (SemidirectProduct.inr σ : WreathProduct G (Fin n)) =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        ∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i := by
  rw [character_spechtKerberFDRepOfSize_inr _ lam hlam σ hc]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : (∏ i : Fin t, (Module.finrank ℂ (linearCharFDRep (ψ (T.val.stepIndex i))) : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [linearCharFDRep_def, FDRep.finrank_ofLinearCharacter, Nat.cast_one]
  rw [h1, mul_one]

/-- Standard primitive `r`-th root of unity `Complex.exp (2 * Real.pi * Complex.I / r)`. -/
noncomputable def primitiveRootOfUnity (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))

/-- Definitional unfolding of `TauCeti.WreathProduct.primitiveRootOfUnity`. -/
theorem primitiveRootOfUnity_def (r : ℕ) :
    primitiveRootOfUnity r = Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) := (rfl)

/-- Raising `primitiveRootOfUnity r` to the `r`-th power gives `1` whenever `0 < r`. -/
@[simp]
theorem primitiveRootOfUnity_pow_self {r : ℕ} (hr : 0 < r) : primitiveRootOfUnity r ^ r = 1 :=
  (Complex.isPrimitiveRoot_exp r hr.ne').pow_eq_one

/-- The `k`-th irreducible linear character `ψ_k(ofAdd z) = exp (2 * π * I / r) ^ (k * z.val)`
of the cyclic group `Multiplicative (ZMod r)`. -/
noncomputable def cyclicLinearChar (r : ℕ) (k : Fin r) : Multiplicative (ZMod r) →* ℂˣ where
  toFun g := Units.mk0 (primitiveRootOfUnity r ^ (k.val * (Multiplicative.toAdd g).val))
    (pow_ne_zero _ (Complex.exp_ne_zero _))
  map_one' := by
    have : NeZero r := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
    ext
    simp [ZMod.val_zero]
  map_mul' g₁ g₂ := by
    have hr : 0 < r := Nat.zero_lt_of_lt k.isLt
    have : NeZero r := ⟨hr.ne'⟩
    ext
    dsimp only [Units.val_mk0, Units.val_mul, toAdd_mul]
    rw [ZMod.val_add]
    have hmod : (k.val * ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val)) % r =
        (k.val * (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % r)) % r := by
      simp [Nat.mul_mod]
    have hpow_mod (m : ℕ) : primitiveRootOfUnity r ^ m = primitiveRootOfUnity r ^ (m % r) := by
      conv_lhs => rw [← Nat.div_add_mod m r]
      rw [pow_add, pow_mul, primitiveRootOfUnity_pow_self hr, one_pow, one_mul]
    rw [← pow_add, ← mul_add, hpow_mod (k.val * (((Multiplicative.toAdd g₁).val +
      (Multiplicative.toAdd g₂).val) % r)), ← hmod, ← hpow_mod]

/-- Evaluating `cyclicLinearChar r k g` in `ℂ` yields
`primitiveRootOfUnity r ^ (k.val * (Multiplicative.toAdd g).val)`. -/
@[simp, grind =]
theorem coe_cyclicLinearChar (r : ℕ) (k : Fin r) (g : Multiplicative (ZMod r)) :
    (cyclicLinearChar r k g : ℂ) =
      primitiveRootOfUnity r ^ (k.val * (Multiplicative.toAdd g).val) := (rfl)

/-- Complete irredundant family of `r` one-dimensional simple representations of the cyclic group
`Multiplicative (ZMod r)`. -/
noncomputable def cyclicSimpleFamily (r : ℕ) : Fin r → FDRep ℂ (Multiplicative (ZMod r)) :=
  fun k ↦ linearCharFDRep (cyclicLinearChar r k)

/-- Definitional unfolding of `TauCeti.WreathProduct.cyclicSimpleFamily`. -/
theorem cyclicSimpleFamily_def (r : ℕ) :
    cyclicSimpleFamily r = fun k ↦ linearCharFDRep (cyclicLinearChar r k) := (rfl)

/-- Each member of `cyclicSimpleFamily r` is simple. -/
instance instSimpleCyclicSimpleFamily (r : ℕ) (k : Fin r) : Simple (cyclicSimpleFamily r k) :=
  FDRep.simple_ofLinearCharacter _

/-- Distinct indices in `Fin r` yield non-isomorphic representations in `cyclicSimpleFamily r`. -/
theorem cyclicSimpleFamily_pairwise_isEmpty (r : ℕ) :
    Pairwise fun i j : Fin r ↦ IsEmpty (cyclicSimpleFamily r i ≅ cyclicSimpleFamily r j) := by
  intro i j hij
  rw [← not_nonempty_iff]
  intro hiso
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  have : NeZero r := ⟨hr.ne'⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr1
  · exact hij (Subsingleton.elim i j)
  · have : Fact (1 < r) := ⟨hr1⟩
    have hch : cyclicLinearChar r i = cyclicLinearChar r j :=
      (FDRep.nonempty_iso_ofLinearCharacter_iff (cyclicLinearChar r i)
        (cyclicLinearChar r j)).mp hiso
    have h1 := congrArg (fun ψ : Multiplicative (ZMod r) →* ℂˣ ↦
      (ψ (Multiplicative.ofAdd (1 : ZMod r)) : ℂ)) hch
    simp only [coe_cyclicLinearChar, toAdd_ofAdd, ZMod.val_one, mul_one] at h1
    exact hij (Fin.ext ((Complex.isPrimitiveRoot_exp r hr.ne').pow_inj i.isLt j.isLt h1))

/-- For `0 < r`, `Multiplicative (ZMod r)` has `r` conjugacy classes. -/
theorem card_conjClasses_multiplicative_zmod {r : ℕ} (hr : 0 < r) :
    r = Nat.card (ConjClasses (Multiplicative (ZMod r))) := by
  have : NeZero r := ⟨hr.ne'⟩
  rw [← Nat.card_congr (Equiv.ofBijective ConjClasses.mk ConjClasses.mk_bijective),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- **Cyclic Murnaghan–Nakayama rule**: for `0 < r`, `G = Multiplicative (ZMod r)`, and
`π : WreathProduct (Multiplicative (ZMod r)) (Fin n)` equipped with an ordered cycle
decomposition `hc : IsCycleOrdering π c`, the character of
`spechtKerberFDRepOfSize (cyclicSimpleFamily r) n ⟨lam, hlam⟩` at `π` evaluates via powers of
`primitiveRootOfUnity r`. -/
theorem character_spechtKerberFDRepOfSize_cyclic {r n t : ℕ} (hr : 0 < r)
    (lam : MultiPartition r) (hlam : MultiPartition.size lam = n)
    (π : WreathProduct (Multiplicative (ZMod r)) (Fin n))
    {c : Fin t → Finset (Fin n)} (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π c) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
        (cyclicSimpleFamily r) n ⟨lam, hlam⟩).character π =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i) *
          ∏ i : Fin t, primitiveRootOfUnity r ^
            ((T.val.stepIndex i : ℕ) * (Multiplicative.toAdd (∏ y ∈ c i, π.left y)).val) := by
  have : NeZero r := ⟨hr.ne'⟩
  rw [cyclicSimpleFamily_def,
    character_spechtKerberFDRepOfSize_commGroup (cyclicLinearChar r) lam hlam π hc]
  rfl

end AbelianAndCyclic

/-! ### 3. Domain-Authentic Witness on `Multiplicative (ZMod 2) ≀ S_2` -/

section Witness

/-- **Hyperoctahedral cyclic character witness**: on
`WreathProduct (Multiplicative (ZMod 2)) (Fin 2)`, the single-cycle signed transposition
`π = ((0 ↦ ofAdd 1, 1 ↦ 1), swap 0 1)` has ordered cycle decomposition `c = ![Finset.univ]` of
length `2` and cycle product `ofAdd 1` with `primitiveRootOfUnity 2 = -1`. -/
theorem hyperoctahedralSignCycleWitness :
    let ζ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let π : WreathProduct (Multiplicative (ZMod 2)) (Fin 2) :=
      ⟨fun i ↦ if i = 0 then ζ else 1, Equiv.swap 0 1⟩
    let c : Fin 1 → Finset (Fin 2) := ![Finset.univ]
    RepresentationTheory.WreathProduct.IsCycleOrdering π c ∧
      (∏ y ∈ c 0, π.left y) = ζ ∧ primitiveRootOfUnity 2 = -1 := by
  intro ζ π c
  have horb (x : Fin 2) :
      MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1)) x = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    fin_cases x <;> fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, rfl⟩
    · exact ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, rfl⟩
    · exact ⟨1, rfl⟩
  have hc : RepresentationTheory.WreathProduct.IsCycleOrdering π c := by
    rw [RepresentationTheory.WreathProduct.isCycleOrdering_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i x _ ↦ ?_⟩
    · fin_cases i; exact ⟨0, Finset.mem_univ 0⟩
    · fin_cases i; fin_cases j; exact absurd rfl hij
    · ext x; simp [c]
    · fin_cases i
      change ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) =
        MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1)) x
      rw [Finset.coe_univ]
      exact (horb x).symm
  have hprim : primitiveRootOfUnity 2 = -1 := by
    rw [primitiveRootOfUnity_def]
    have harg : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  exact ⟨hc, by simp [c, π], hprim⟩

end Witness

end TauCeti.WreathProduct

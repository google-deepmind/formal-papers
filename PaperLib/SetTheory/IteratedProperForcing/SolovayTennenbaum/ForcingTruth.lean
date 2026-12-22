module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingRelation

/-!
# Forcing Truth Lemma over Transitive `ZF`-Model Classes

Proof (under standard Lean axioms) of the Forcing Truth Lemma for Kunen's weak forcing relation
(`ZFSet.StFrcsEq`, `ZFSet.StFrcsMem`, `ZFClass.StFrcs`) over any transitive `ZF`-model class
`M : ZFClass.{u}` and any `M`-generic filter `G` for a forcing preorder `(pSet, leSet, one)` in `M`:

1. **Generic filter density helpers**: `ZFClass.IsGenericFilter.exists_le_three`,
   `ZFClass.IsGenericFilter.exists_dense_below`, and
   `ZFClass.IsGenericFilter.exists_dense_below_of_isDef`.
2. **Atomic truth**: `ZFClass.forcesEq_truth_iff` (by well-founded induction on `ZFSet.pairRank`)
   and `ZFClass.forcesMem_truth_iff`.
3. **General truth**: `ZFClass.forces_truth_iff` (by structural induction on
   `FirstOrder.Language.set.BoundedFormula`) and `ZFClass.forces_truth_iff_of_val` for arbitrary
   assignments into `M.genericExtension G`.

## Main declarations

- `ZFClass.IsGenericFilter.exists_le_three`, `ZFClass.IsGenericFilter.exists_dense_below`,
  `ZFClass.IsGenericFilter.exists_dense_below_of_isDef`.
- `ZFClass.forcesEq_truth_iff`, `ZFClass.forcesMem_truth_iff`.
- `ZFClass.forces_truth_iff`, `ZFClass.forces_truth_iff_of_val`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 1. Generic Filter Density Helpers -/

/-- Three elements of an `M`-generic filter admit a common extension in the filter. -/
theorem IsGenericFilter.exists_le_three {pSet leSet one : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hG : M.IsGenericFilter pSet leSet one G)
    {p q r : ZFSet.{u}} (hp : p ∈ G) (hq : q ∈ G) (hr : r ∈ G) :
    ∃ w ∈ G, ZFSet.pair w p ∈ leSet ∧ ZFSet.pair w q ∈ leSet ∧ ZFSet.pair w r ∈ leSet := by
  obtain ⟨u, hu, hup, huq⟩ := hG.2.2.2.1 p hp q hq
  obtain ⟨w, hw, hwu, hwr⟩ := hG.2.2.2.1 u hu r hr
  exact ⟨w, hw,
    hP.2.2.2.1 w (hG.1 w hw) u (hG.1 u hu) p (hG.1 p hp) hwu hup,
    hP.2.2.2.1 w (hG.1 w hw) u (hG.1 u hu) q (hG.1 q hq) hwu huq, hwr⟩

/-- If `D ∈ M` is a subset of `pSet` dense below `p ∈ G`, then `G` meets `D` below `p`. -/
theorem IsGenericFilter.exists_dense_below {pSet leSet one p D : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hDM : D ∈ M) (hDsub : D ⊆ pSet)
    (hG : M.IsGenericFilter pSet leSet one G) (hpG : p ∈ G)
    (hdense : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ∃ d ∈ D, ZFSet.pair d q ∈ leSet) :
    ∃ d ∈ G, d ∈ D ∧ ZFSet.pair d p ∈ leSet := by
  let htr := hZF.isTransitiveClass
  have hpMem : p ∈ M := htr.mem_of_mem hpM (hG.1 p hpG)
  let Q : ZFSet.{u} → Prop := fun r ↦
    (r ∈ D ∧ ZFSet.pair r p ∈ leSet) ∨
      ∀ w ∈ pSet, ZFSet.pair w r ∈ leSet → ZFSet.pair w p ∉ leSet
  let D' : ZFSet.{u} := pSet.sep Q
  have hQDef : M.StDef 1 (fun xs ↦ Q (xs 0).val) := by
    have h1 : M.StDef 5 (fun xs ↦
        ((xs 0).val ∈ (xs 3).val ∧ ZFSet.pair (xs 0).val (xs 4).val ∈ (xs 2).val) ∨
          ∀ w : M, w.val ∈ (xs 1).val → ZFSet.pair w.val (xs 0).val ∈ (xs 2).val →
            ZFSet.pair w.val (xs 4).val ∉ (xs 2).val) :=
      ((StDef.of_mem 0 3).and ((isDef_pairMem htr).relabel ![0, 4, 2])).or <|
        StDef.all ((StDef.of_mem 0 2).imp (((isDef_pairMem htr).relabel ![0, 1, 3]).imp
          ((isDef_pairMem htr).relabel ![0, 5, 3]).not))
    have h2 : M.StDef 1 (fun xs ↦
        ((xs 0).val ∈ D ∧ ZFSet.pair (xs 0).val p ∈ leSet) ∨
          ∀ w : M, w.val ∈ pSet → ZFSet.pair w.val (xs 0).val ∈ leSet →
            ZFSet.pair w.val p ∉ leSet) :=
      ((((h1.relabel ![4, 0, 1, 2, 3]).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix
        ⟨D, hDM⟩).fix ⟨p, hpMem⟩
    exact h2.congr fun xs ↦ or_congr_right
      ⟨fun h (w : M) hw ↦ h w.val hw,
       fun h (w : ZFSet) hw ↦ h ⟨w, htr.mem_of_mem hpM hw⟩ hw⟩
  have hD'M : D' ∈ M := hQDef.sep_mem htr hZF.satisfiesComprehension hpM
  have hD'dense : ∀ q ∈ pSet, ∃ d ∈ D', ZFSet.pair d q ∈ leSet := by
    intro q hq
    by_cases hcomp : ∃ w ∈ pSet, ZFSet.pair w q ∈ leSet ∧ ZFSet.pair w p ∈ leSet
    · obtain ⟨w, hw, hwq, hwp⟩ := hcomp
      obtain ⟨d, hdD, hdw⟩ := hdense w hw hwp
      have hdP := hDsub hdD
      exact ⟨d, ZFSet.mem_sep.mpr ⟨hdP, .inl ⟨hdD,
        hP.2.2.2.1 d hdP w hw p (hG.1 p hpG) hdw hwp⟩⟩,
        hP.2.2.2.1 d hdP w hw q hq hdw hwq⟩
    · refine ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr fun w hw hwq hwp ↦ hcomp ⟨w, hw, hwq, hwp⟩⟩,
        hP.2.2.1 q hq⟩
  obtain ⟨d, hdG, hdD'⟩ := hG.2.2.2.2 D' hD'M ZFSet.sep_subset hD'dense
  obtain ⟨_, hQ⟩ := ZFSet.mem_sep.mp hdD'
  rcases hQ with ⟨hdD, hdp⟩ | hincomp
  · exact ⟨d, hdG, hdD, hdp⟩
  · obtain ⟨w, hwG, hwd, hwp⟩ := hG.2.2.2.1 d hdG p hpG
    exact (hincomp w (hG.1 w hwG) hwd hwp).elim

/-- Definable specialization of `IsGenericFilter.exists_dense_below`. -/
theorem IsGenericFilter.exists_dense_below_of_isDef {pSet leSet one p : ZFSet.{u}}
    {G : Set ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hDef : M.StDef 1 (fun xs ↦ P (xs 0).val))
    (hG : M.IsGenericFilter pSet leSet one G) (hpG : p ∈ G)
    (hdense : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ d ∈ pSet, ZFSet.pair d q ∈ leSet ∧ P d) :
    ∃ d ∈ G, P d ∧ ZFSet.pair d p ∈ leSet := by
  have hDM : pSet.sep P ∈ M := hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension hpM
  obtain ⟨d, hdG, hdD, hdp⟩ := hG.exists_dense_below hZF hP hpM hleM hDM ZFSet.sep_subset hpG
    fun q hq hqp ↦ let ⟨d, hdP, hdq, hPd⟩ := hdense q hq hqp; ⟨d, ZFSet.mem_sep.mpr ⟨hdP, hPd⟩, hdq⟩
  exact ⟨d, hdG, (ZFSet.mem_sep.mp hdD).2, hdp⟩

/-! ### 2. Atomic Truth Lemmas -/

private lemma isDef_eqWitness (hZF : M.IsZFModel) {pSet leSet τ₂ σ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hτM : τ₂ ∈ M) (hσM : σ ∈ M) :
    M.StDef 1 (fun xs ↦
      ∃ σ' s' : ZFSet.{u}, ZFSet.pair σ' s' ∈ τ₂ ∧ s' ∈ pSet ∧
        ZFSet.pair (xs 0).val s' ∈ leSet ∧ ZFSet.StFrcsEq pSet leSet (xs 0).val σ σ') := by
  let htr := hZF.isTransitiveClass
  have h5 : M.StDef 5 (fun xs ↦
      ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ (xs 3).val ∧ s'.val ∈ (xs 1).val ∧
        ZFSet.pair (xs 0).val s'.val ∈ (xs 2).val ∧
        ZFSet.StFrcsEq (xs 1).val (xs 2).val (xs 0).val (xs 4).val σ'.val) :=
    StDef.ex (StDef.ex (((isDef_pairMem htr).relabel ![1, 0, 5]).and
      ((StDef.of_mem 0 3).and (((isDef_pairMem htr).relabel ![2, 0, 4]).and
        ((isDef_forcesEq hZF).relabel ![3, 4, 2, 6, 1])))))
  have h1 : M.StDef 1 (fun xs ↦
      ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂ ∧ s'.val ∈ pSet ∧
        ZFSet.pair (xs 0).val s'.val ∈ leSet ∧
        ZFSet.StFrcsEq pSet leSet (xs 0).val σ σ'.val) :=
    ((((h5.relabel ![4, 0, 1, 2, 3]).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix
      ⟨τ₂, hτM⟩).fix ⟨σ, hσM⟩
  exact h1.congr fun xs ↦
    ⟨fun ⟨σ', s', h1, h2, h3, h4⟩ ↦
      ⟨⟨σ', pair_left_mem htr (htr.mem_of_mem hτM h1)⟩, ⟨s', htr.mem_of_mem hpM h2⟩,
        h1, h2, h3, h4⟩,
     fun ⟨σ', s', h1, h2, h3, h4⟩ ↦ ⟨σ'.val, s'.val, h1, h2, h3, h4⟩⟩

private lemma isDef_eqCounter (hZF : M.IsZFModel) {pSet leSet τ₁ τ₂ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (h1M : τ₁ ∈ M) (h2M : τ₂ ∈ M) :
    M.StDef 1 (fun xs ↦
      ∃ σ s : ZFSet.{u}, ZFSet.pair σ s ∈ τ₁ ∧ s ∈ pSet ∧ ZFSet.pair (xs 0).val s ∈ leSet ∧
        ∀ r ∈ pSet, ZFSet.pair r (xs 0).val ∈ leSet →
          ∀ σ' s' : ZFSet.{u}, ZFSet.pair σ' s' ∈ τ₂ → s' ∈ pSet → ZFSet.pair r s' ∈ leSet →
            ¬ ZFSet.StFrcsEq pSet leSet r σ σ') := by
  let htr := hZF.isTransitiveClass
  have h5 : M.StDef 5 (fun xs ↦
      ∃ σ s : M, ZFSet.pair σ.val s.val ∈ (xs 3).val ∧ s.val ∈ (xs 1).val ∧
        ZFSet.pair (xs 0).val s.val ∈ (xs 2).val ∧
        ∀ r : M, r.val ∈ (xs 1).val → ZFSet.pair r.val (xs 0).val ∈ (xs 2).val →
          ∀ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ (xs 4).val → s'.val ∈ (xs 1).val →
            ZFSet.pair r.val s'.val ∈ (xs 2).val →
            ¬ ZFSet.StFrcsEq (xs 1).val (xs 2).val r.val σ.val σ'.val) :=
    StDef.ex (StDef.ex (((isDef_pairMem htr).relabel ![1, 0, 5]).and
      ((StDef.of_mem 0 3).and (((isDef_pairMem htr).relabel ![2, 0, 4]).and
        (StDef.all ((StDef.of_mem 0 4).imp (((isDef_pairMem htr).relabel ![0, 3, 5]).imp
          (StDef.all (StDef.all (((isDef_pairMem htr).relabel ![1, 0, 9]).imp
            ((StDef.of_mem 0 6).imp (((isDef_pairMem htr).relabel ![2, 0, 7]).imp
              ((isDef_forcesEq hZF).relabel ![6, 7, 2, 4, 1]).not))))))))))))
  have h1 : M.StDef 1 (fun xs ↦
      ∃ σ s : M, ZFSet.pair σ.val s.val ∈ τ₁ ∧ s.val ∈ pSet ∧ ZFSet.pair (xs 0).val s.val ∈ leSet ∧
        ∀ r : M, r.val ∈ pSet → ZFSet.pair r.val (xs 0).val ∈ leSet →
          ∀ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂ → s'.val ∈ pSet →
            ZFSet.pair r.val s'.val ∈ leSet →
            ¬ ZFSet.StFrcsEq pSet leSet r.val σ.val σ'.val) :=
    ((((h5.relabel ![4, 0, 1, 2, 3]).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix
      ⟨τ₁, h1M⟩).fix ⟨τ₂, h2M⟩
  exact h1.congr fun xs ↦
    ⟨fun ⟨σ, s, h1, h2, h3, h4⟩ ↦
      ⟨⟨σ, pair_left_mem htr (htr.mem_of_mem h1M h1)⟩, ⟨s, htr.mem_of_mem hpM h2⟩,
        h1, h2, h3, fun r hr hrp σ' s' hσ's' hs' hrs' ↦ h4 r.val hr hrp σ'.val s'.val hσ's' hs'
            hrs'⟩,
     fun ⟨σ, s, h1, h2, h3, h4⟩ ↦
      ⟨σ.val, s.val, h1, h2, h3, fun r hr hrp σ' s' hσ's' hs' hrs' ↦
        h4 ⟨r, htr.mem_of_mem hpM hr⟩ hr hrp
          ⟨σ', pair_left_mem htr (htr.mem_of_mem h2M hσ's')⟩
          ⟨s', htr.mem_of_mem hpM hs'⟩ hσ's' hs' hrs'⟩⟩

/-- Atomic equality truth lemma: `nameVal G τ₁ = nameVal G τ₂ ↔ ∃ p ∈ G, StFrcsEq p τ₁ τ₂`. -/
theorem forcesEq_truth_iff {pSet leSet one : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hG : M.IsGenericFilter pSet leSet one G)
    {τ₁ τ₂ : ZFSet.{u}} (h1M : τ₁ ∈ M) (h2M : τ₂ ∈ M) :
    ZFSet.nameVal G τ₁ = ZFSet.nameVal G τ₂ ↔
      ∃ p ∈ G, ZFSet.StFrcsEq pSet leSet p τ₁ τ₂ := by
  let htr := hZF.isTransitiveClass
  suffices haux : ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ M → x.2 ∈ M →
      (ZFSet.nameVal G x.1 = ZFSet.nameVal G x.2 ↔
        ∃ p ∈ G, ZFSet.StFrcsEq pSet leSet p x.1 x.2) from
    haux (τ₁, τ₂) h1M h2M
  intro x
  induction x using ZFSet.pairRank_wf.induction with
  | h x ih =>
    rcases x with ⟨τ₁, τ₂⟩
    intro h1M h2M
    constructor
    · intro hEq
      by_contra hno
      let C1 : ZFSet.{u} → Prop := fun p ↦
        ∃ σ s : ZFSet.{u}, ZFSet.pair σ s ∈ τ₁ ∧ s ∈ pSet ∧ ZFSet.pair p s ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ∀ σ' s' : ZFSet.{u}, ZFSet.pair σ' s' ∈ τ₂ → s' ∈ pSet →
              ZFSet.pair r s' ∈ leSet → ¬ ZFSet.StFrcsEq pSet leSet r σ σ'
      let C2 : ZFSet.{u} → Prop := fun p ↦
        ∃ σ' s' : ZFSet.{u}, ZFSet.pair σ' s' ∈ τ₂ ∧ s' ∈ pSet ∧ ZFSet.pair p s' ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ∀ σ s : ZFSet.{u}, ZFSet.pair σ s ∈ τ₁ → s ∈ pSet →
              ZFSet.pair r s ∈ leSet → ¬ ZFSet.StFrcsEq pSet leSet r σ' σ
      let P : ZFSet.{u} → Prop := fun p ↦
        ZFSet.StFrcsEq pSet leSet p τ₁ τ₂ ∨ C1 p ∨ C2 p
      have hFeqDef : M.StDef 1 (fun xs ↦ ZFSet.StFrcsEq pSet leSet (xs 0).val τ₁ τ₂) :=
        (((((isDef_forcesEq hZF).relabel (![0, 1, 4, 2, 3] : Fin 5 → Fin 5)).fix ⟨pSet, hpM⟩).fix
          ⟨leSet, hleM⟩).fix ⟨τ₁, h1M⟩).fix ⟨τ₂, h2M⟩
      have hPDef : M.StDef 1 (fun xs ↦ P (xs 0).val) :=
        hFeqDef.or ((isDef_eqCounter hZF hpM hleM h1M h2M).or
          (isDef_eqCounter hZF hpM hleM h2M h1M))
      have hDM : pSet.sep P ∈ M :=
        hPDef.sep_mem htr hZF.satisfiesComprehension hpM
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ pSet.sep P, ZFSet.pair d q ∈ leSet := by
        intro q hq
        by_cases hfeq : ZFSet.StFrcsEq pSet leSet q τ₁ τ₂
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl hfeq⟩, hP.2.2.1 q hq⟩
        · rw [ZFSet.stFrcsEq_iff] at hfeq
          push Not at hfeq
          by_cases hL : ∀ σ s, ZFSet.pair σ s ∈ τ₁ → s ∈ pSet →
              ∀ q' ∈ pSet, ZFSet.pair q' q ∈ leSet → ZFSet.pair q' s ∈ leSet →
                ∃ r ∈ pSet, ZFSet.pair r q' ∈ leSet ∧
                  ∃ σ' s', ZFSet.pair σ' s' ∈ τ₂ ∧ s' ∈ pSet ∧ ZFSet.pair r s' ∈ leSet ∧
                    ZFSet.StFrcsEq pSet leSet r σ σ'
          · have hR := hfeq hq hL
            obtain ⟨σ', s', hσ's', hs', q', hq', hq'q, hq's', hnone⟩ := hR
            exact ⟨q', ZFSet.mem_sep.mpr ⟨hq', .inr (.inr ⟨σ', s', hσ's', hs', hq's',
              fun r hr hrq' σ s hσs hs hrs hfe ↦
                hnone r hr hrq' σ s hσs hs hrs hfe⟩)⟩, hq'q⟩
          · push Not at hL
            obtain ⟨σ, s, hσs, hs, q', hq', hq'q, hq's, hnone⟩ := hL
            exact ⟨q', ZFSet.mem_sep.mpr ⟨hq', .inr (.inl ⟨σ, s, hσs, hs, hq's,
              fun r hr hrq' σ' s' hσ's' hs' hrs' hfe ↦
                hnone r hr hrq' σ' s' hσ's' hs' hrs' hfe⟩)⟩, hq'q⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 _ hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfeq | hC1 | hC2
      · exact hno ⟨p, hpG, hfeq⟩
      · obtain ⟨σ, s, hσs, hs, hps, hnone⟩ := hC1
        have hsG : s ∈ G := hG.2.2.1 p hpG s hs hps
        have hmem : ZFSet.nameVal G σ ∈ ZFSet.nameVal G τ₂ :=
          hEq ▸ ZFSet.mem_nameVal_iff.mpr ⟨σ, s, hsG, hσs, rfl⟩
        obtain ⟨σ', s', hs'G, hσ's', hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
        have hσM := pair_left_mem htr (htr.mem_of_mem h1M hσs)
        have hσ'M := pair_left_mem htr (htr.mem_of_mem h2M hσ's')
        obtain ⟨u, huG, huEq⟩ :=
          (ih (σ, σ') (ZFSet.pairRank_lt_of_pair_mem hσs hσ's') hσM hσ'M).mp hvalEq.symm
        obtain ⟨r, hrG, hrp, hrs', hru⟩ := hG.exists_le_three hP hpG hs'G huG
        exact hnone r (hG.1 r hrG) hrp σ' s' hσ's' (hG.1 s' hs'G) hrs'
          (huEq.mono hP (hG.1 r hrG) hru)
      · obtain ⟨σ', s', hσ's', hs', hps', hnone⟩ := hC2
        have hs'G : s' ∈ G := hG.2.2.1 p hpG s' hs' hps'
        have hmem : ZFSet.nameVal G σ' ∈ ZFSet.nameVal G τ₁ :=
          hEq.symm ▸ ZFSet.mem_nameVal_iff.mpr ⟨σ', s', hs'G, hσ's', rfl⟩
        obtain ⟨σ, s, hsG, hσs, hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
        have hσM := pair_left_mem htr (htr.mem_of_mem h1M hσs)
        have hσ'M := pair_left_mem htr (htr.mem_of_mem h2M hσ's')
        obtain ⟨u, huG, huEq⟩ :=
          (ih (σ', σ) (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's') hσ'M hσM).mp hvalEq.symm
        obtain ⟨r, hrG, hrp, hrs, hru⟩ := hG.exists_le_three hP hpG hsG huG
        exact hnone r (hG.1 r hrG) hrp σ s hσs (hG.1 s hsG) hrs
          (huEq.mono hP (hG.1 r hrG) hru)
    · rintro ⟨p, hpG, hfeq⟩
      ext y
      rw [ZFSet.mem_nameVal_iff, ZFSet.mem_nameVal_iff]
      constructor
      · rintro ⟨σ, s, hsG, hσs, rfl⟩
        have hσM := pair_left_mem htr (htr.mem_of_mem h1M hσs)
        obtain ⟨q, hqG, hqp, hqs⟩ := hG.2.2.2.1 p hpG s hsG
        obtain ⟨r, hrG, ⟨σ', s', hσ's', hs', hrs', hrEq⟩, _⟩ :=
          hG.exists_dense_below_of_isDef (P := fun r ↦
              ∃ σ' s' : ZFSet.{u}, ZFSet.pair σ' s' ∈ τ₂ ∧ s' ∈ pSet ∧
                ZFSet.pair r s' ∈ leSet ∧ ZFSet.StFrcsEq pSet leSet r σ σ')
            hZF hP hpM hleM (isDef_eqWitness hZF hpM hleM h2M hσM) hqG fun q' hq' hq'q ↦ by
            have hq'p := hP.2.2.2.1 q' hq' q (hG.1 q hqG) p (hG.1 p hpG) hq'q hqp
            have hq's := hP.2.2.2.1 q' hq' q (hG.1 q hqG) s (hG.1 s hsG) hq'q hqs
            obtain ⟨r, hr, hrq', σ', s', hσ's', hs', hrs', he⟩ :=
              (ZFSet.stFrcsEq_iff.mp hfeq).2.1 σ s hσs (hG.1 s hsG) q' hq' hq'p hq's
            exact ⟨r, hr, hrq', σ', s', hσ's', hs', hrs', he⟩
        have hσ'M := pair_left_mem htr (htr.mem_of_mem h2M hσ's')
        have hvalEq :=
          (ih (σ, σ') (ZFSet.pairRank_lt_of_pair_mem hσs hσ's') hσM hσ'M).mpr ⟨r, hrG, hrEq⟩
        exact ⟨σ', s', hG.2.2.1 r hrG s' hs' hrs', hσ's', hvalEq.symm⟩
      · rintro ⟨σ', s', hs'G, hσ's', rfl⟩
        have hσ'M := pair_left_mem htr (htr.mem_of_mem h2M hσ's')
        obtain ⟨q, hqG, hqp, hqs'⟩ := hG.2.2.2.1 p hpG s' hs'G
        obtain ⟨r, hrG, ⟨σ, s, hσs, hs, hrs, hrEq⟩, _⟩ :=
          hG.exists_dense_below_of_isDef (P := fun r ↦
              ∃ σ s : ZFSet.{u}, ZFSet.pair σ s ∈ τ₁ ∧ s ∈ pSet ∧
                ZFSet.pair r s ∈ leSet ∧ ZFSet.StFrcsEq pSet leSet r σ' σ)
            hZF hP hpM hleM (isDef_eqWitness hZF hpM hleM h1M hσ'M) hqG fun q' hq' hq'q ↦ by
            have hq'p := hP.2.2.2.1 q' hq' q (hG.1 q hqG) p (hG.1 p hpG) hq'q hqp
            have hq's' := hP.2.2.2.1 q' hq' q (hG.1 q hqG) s' (hG.1 s' hs'G) hq'q hqs'
            obtain ⟨r, hr, hrq', σ, s, hσs, hs, hrs, he⟩ :=
              (ZFSet.stFrcsEq_iff.mp hfeq).2.2 σ' s' hσ's' (hG.1 s' hs'G) q' hq' hq'p hq's'
            exact ⟨r, hr, hrq', σ, s, hσs, hs, hrs, he⟩
        have hσM := pair_left_mem htr (htr.mem_of_mem h1M hσs)
        have hvalEq :=
          (ih (σ', σ) (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's') hσ'M hσM).mpr ⟨r, hrG, hrEq⟩
        exact ⟨σ, s, hG.2.2.1 r hrG s hs hrs, hσs, hvalEq.symm⟩

/-- Atomic membership truth lemma:
`nameVal G τ₁ ∈ nameVal G τ₂ ↔ ∃ p ∈ G, StFrcsMem p τ₁ τ₂`. -/
theorem forcesMem_truth_iff {pSet leSet one : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hG : M.IsGenericFilter pSet leSet one G)
    {τ₁ τ₂ : ZFSet.{u}} (h1M : τ₁ ∈ M) (h2M : τ₂ ∈ M) :
    ZFSet.nameVal G τ₁ ∈ ZFSet.nameVal G τ₂ ↔
      ∃ p ∈ G, ZFSet.StFrcsMem pSet leSet p τ₁ τ₂ := by
  let htr := hZF.isTransitiveClass
  constructor
  · intro hmem
    obtain ⟨σ, s, hsG, hσs, hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
    have hσM := pair_left_mem htr (htr.mem_of_mem h2M hσs)
    obtain ⟨u, huG, huEq⟩ := (forcesEq_truth_iff hZF hP hpM hleM hG h1M hσM).mp hvalEq.symm
    obtain ⟨p, hpG, hps, hpu⟩ := hG.2.2.2.1 s hsG u huG
    exact ⟨p, hpG, ZFSet.StFrcsMem.of_pair_mem hP (hG.1 p hpG) hσs (hG.1 s hsG) hps
      (huEq.mono hP (hG.1 p hpG) hpu)⟩
  · rintro ⟨p, hpG, hfm⟩
    obtain ⟨r, hrG, ⟨σ, s, hσs, hs, hrs, hrEq⟩, _⟩ :=
      hG.exists_dense_below_of_isDef hZF hP hpM hleM
        (isDef_eqWitness hZF hpM hleM h2M h1M) hpG fun q hq hqp ↦ hfm.2 q hq hqp
    have hσM := pair_left_mem htr (htr.mem_of_mem h2M hσs)
    have hvalEq := (forcesEq_truth_iff hZF hP hpM hleM hG h1M hσM).mpr ⟨r, hrG, hrEq⟩
    exact ZFSet.mem_nameVal_iff.mpr ⟨σ, s, hG.2.2.1 r hrG s hs hrs, hσs, hvalEq.symm⟩

/-! ### 3. General First-Order Truth Lemma -/

private lemma realize_term_nameVal {α : Type v} {n : ℕ} {G : Set ZFSet.{u}}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t.realize (Sum.elim (fun a ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val, (v a).property, rfl⟩⟩ :
        M.genericExtension G))
      (fun i ↦ (⟨ZFSet.nameVal G (xs i).val, ⟨(xs i).val, (xs i).property, rfl⟩⟩ :
        M.genericExtension G)))).val =
      ZFSet.nameVal G (evalNameM t v xs).val := by
  cases t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => rfl
  | func f _ => exact Empty.elim f

/-- Every fixed-parameter forcing predicate `p ↦ M.StFrcs pSet leSet v φ p xs` is first-order
definable over `M`. -/
theorem stDef_forces_fixed {α : Type v} {n : ℕ} {pSet leSet : ZFSet.{u}}
    (hZF : M.IsZFModel) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (v : α → M) (φ : Language.set.BoundedFormula α n) (xs : Fin n → M) :
    M.StDef 1 (fun ys ↦ M.StFrcs pSet leSet v φ (ys 0).val xs) := by
  have h0 : M.StDef (n + 1) (fun zs ↦
      M.StFrcs pSet leSet v φ (zs 0).val (fun i : Fin n ↦ zs ⟨i.val + 1, by omega⟩)) :=
    (((isDef_forces hZF φ v).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun zs ↦ by
      have hfun : (fun i : Fin n ↦
          Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ zs)
            ⟨i.val + 3, by omega⟩) = (fun i : Fin n ↦ zs ⟨i.val + 1, by omega⟩) := by
        funext i; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfun]
  let rec fixTail : ∀ j : ℕ, (hj : j ≤ n) →
      M.StDef (j + 1) (fun zs ↦ M.StFrcs pSet leSet v φ (zs 0).val
        (fun i : Fin n ↦ if h : i.val < j then zs ⟨i.val + 1, by omega⟩ else xs i)) := by
    intro j hj
    by_cases hjn : j = n
    · subst hjn
      exact h0.congr fun zs ↦ iff_of_eq <| congrArg
        (M.StFrcs pSet leSet v φ (zs 0).val)
        (funext fun i ↦ by simp only [i.isLt, ↓reduceDIte])
    · have hlt : j < n := lt_of_le_of_ne hj hjn
      have hnext := fixTail (j + 1) hlt
      let idx : Fin (j + 2) → Fin (j + 2) := fun r ↦
        if h : r.val < j + 1 then ⟨r.val + 1, by omega⟩ else 0
      exact ((hnext.relabel idx).fix (xs ⟨j, hlt⟩)).congr fun zs ↦ by
        have h0' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 0) = zs 0 := by
          have hidx0 : idx 0 = (0 : Fin (j + 1)).succ := Fin.ext (by simp [idx])
          rw [hidx0, Matrix.cons_val_succ]
        have hfun : (fun i : Fin n ↦
            if h : i.val < j + 1 then
              Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx ⟨i.val + 1, by omega⟩)
            else xs i) =
            (fun i : Fin n ↦
              if h : i.val < j then zs ⟨i.val + 1, by omega⟩ else xs i) := by
          funext i
          by_cases hij : i.val < j
          · have hij1 : i.val < j + 1 := by omega
            have hlt1 : i.val + 1 < j + 1 := by omega
            simp only [hij, hij1, ↓reduceDIte, idx, hlt1]
            rfl
          · by_cases heq : i.val = j
            · have hij1 : i.val < j + 1 := by omega
              have hnlt1 : ¬ i.val + 1 < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte, idx, hnlt1, Matrix.cons_val_zero]
              exact congrArg xs (Fin.ext heq.symm)
            · have hij1 : ¬ i.val < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte]
        simp only [Function.comp_apply, h0', hfun]
  exact (fixTail 0 (Nat.zero_le n)).congr fun ys ↦ by
    have hfun : (fun i : Fin n ↦ if h : i.val < 0 then ys ⟨i.val + 1, by omega⟩ else xs i) = xs :=
      funext fun i ↦ dite_eq_right (fun h ↦ (Nat.not_lt_zero i.val h).elim)
    rw [hfun]

/-- Every fixed-prefix forcing predicate `(τ, p) ↦ M.StFrcs pSet leSet v φ p (Fin.snoc xs τ)`
is first-order definable over `M`. -/
theorem isDef_forces_fixed_snoc {α : Type v} {n : ℕ} {pSet leSet : ZFSet.{u}}
    (hZF : M.IsZFModel) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (v : α → M) (φ : Language.set.BoundedFormula α (n + 1)) (xs : Fin n → M) :
    M.StDef 2 (fun ys ↦ M.StFrcs pSet leSet v φ (ys 1).val (Fin.snoc xs (ys 0))) := by
  have h0 : M.StDef (n + 2) (fun zs ↦
      M.StFrcs pSet leSet v φ (zs 0).val
        (fun i : Fin (n + 1) ↦ zs ⟨i.val + 1, by omega⟩)) :=
    (((isDef_forces hZF φ v).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun zs ↦ by
      have hfun : (fun i : Fin (n + 1) ↦
          Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ zs)
            ⟨i.val + 3, by omega⟩) = (fun i : Fin (n + 1) ↦ zs ⟨i.val + 1, by omega⟩) := by
        funext i; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfun]
  let rec fixPrefix : ∀ j : ℕ, (hj : j ≤ n) →
      M.StDef (j + 2) (fun zs ↦
        M.StFrcs pSet leSet v φ (zs 1).val
          (Fin.snoc (fun i : Fin n ↦
            if h : i.val < j then zs ⟨i.val + 2, by omega⟩ else xs i) (zs 0))) := by
    intro j hj
    by_cases hjn : j = n
    · cases hjn.symm
      let idx : Fin (n + 2) → Fin (n + 2) := fun r ↦
        if r.val = 0 then 1
        else if h : r.val < n + 1 then ⟨r.val + 1, by omega⟩
        else 0
      exact (h0.relabel idx).congr fun zs ↦ by
        have h0' : zs (idx 0) = zs 1 := rfl
        have hfun : (fun i : Fin (n + 1) ↦ zs (idx ⟨i.val + 1, by omega⟩)) =
            Fin.snoc (fun i : Fin n ↦
              if h : i.val < n then zs ⟨i.val + 2, by omega⟩ else xs i) (zs 0) := by
          funext i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simp [idx, Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, r.isLt, ↓reduceDIte, idx]
            exact congrArg zs (Fin.ext (by simp))
        simp only [Function.comp_apply, h0', hfun]
    · have hlt : j < n := lt_of_le_of_ne hj hjn
      have hnext := fixPrefix (j + 1) hlt
      let idx : Fin (j + 3) → Fin (j + 3) := fun r ↦
        if h : r.val < j + 2 then ⟨r.val + 1, by omega⟩ else 0
      exact ((hnext.relabel idx).fix (xs ⟨j, hlt⟩)).congr fun zs ↦ by
        have h0' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 0) = zs 0 := by
          have hidx0 : idx 0 = (0 : Fin (j + 2)).succ := Fin.ext (by simp [idx])
          rw [hidx0, Matrix.cons_val_succ]
        have h1' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 1) = zs 1 := by
          have hidx1 : idx 1 = (1 : Fin (j + 2)).succ :=
            Fin.ext (by
              simp [idx, Nat.mod_eq_of_lt (show 1 < j + 3 by omega),
                Nat.mod_eq_of_lt (show 2 < j + 3 by omega)])
          rw [hidx1, Matrix.cons_val_succ]
        have hfun : (fun i : Fin n ↦
            if h : i.val < j + 1 then
              Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx ⟨i.val + 2, by omega⟩)
            else xs i) =
            (fun i : Fin n ↦
              if h : i.val < j then zs ⟨i.val + 2, by omega⟩ else xs i) := by
          funext i
          by_cases hij : i.val < j
          · have hij1 : i.val < j + 1 := by omega
            have hlt2 : i.val + 2 < j + 2 := by omega
            simp only [hij, hij1, ↓reduceDIte, idx, hlt2]
            rfl
          · by_cases heq : i.val = j
            · have hij1 : i.val < j + 1 := by omega
              have hnlt2 : ¬ i.val + 2 < j + 2 := by omega
              simp only [hij, hij1, ↓reduceDIte, idx, hnlt2, Matrix.cons_val_zero]
              exact congrArg xs (Fin.ext heq.symm)
            · have hij1 : ¬ i.val < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte]
        simp only [Function.comp_apply, h0', h1', hfun]
  exact (fixPrefix 0 (Nat.zero_le n)).congr fun zs ↦ by
    have hfun : (fun i : Fin n ↦ if h : i.val < 0 then zs ⟨i.val + 2, by omega⟩ else xs i) = xs :=
      funext fun i ↦ dite_eq_right (fun h ↦ (Nat.not_lt_zero i.val h).elim)
    rw [hfun]

/-- The Forcing Truth Lemma for arbitrary `Language.set.BoundedFormula α n` over any transitive
`ZF`-model class `M` and `M`-generic filter `G`. -/
theorem forces_truth_iff {α : Type v} {n : ℕ} {pSet leSet one : ZFSet.{u}}
    {G : Set ZFSet.{u}}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hG : M.IsGenericFilter pSet leSet one G)
    (v : α → M) (φ : Language.set.BoundedFormula α n) (xs : Fin n → M) :
    φ.Realize
      (fun a ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val,
          (v a).property, rfl⟩⟩ : M.genericExtension G))
      (fun i ↦ (⟨ZFSet.nameVal G (xs i).val, ⟨(xs i).val,
          (xs i).property, rfl⟩⟩ : M.genericExtension G)) ↔
      ∃ p ∈ G, M.StFrcs pSet leSet v φ p xs := by
  let htr := hZF.isTransitiveClass
  let valM : M → M.genericExtension G := fun τ ↦ ⟨ZFSet.nameVal G τ.val, ⟨τ.val, τ.property, rfl⟩⟩
  induction φ with
  | falsum =>
    simp only [BoundedFormula.Realize]
    exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    rw [Subtype.ext_iff, realize_term_nameVal t₁ v xs, realize_term_nameVal t₂ v xs]
    exact forcesEq_truth_iff hZF hP hpM hleM hG (evalNameM t₁ v xs).property
        (evalNameM t₂ v xs).property
  | rel r ts =>
    cases r
    simp only [BoundedFormula.Realize, relMap_memSymb]
    rw [realize_term_nameVal (ts 0) v xs, realize_term_nameVal (ts 1) v xs]
    exact forcesMem_truth_iff hZF hP hpM hleM hG (evalNameM (ts 0) v xs).property
      (evalNameM (ts 1) v xs).property
  | @imp m φ ψ ihφ ihψ =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro himp
      by_contra hno
      let Q : ZFSet.{u} → Prop := fun p ↦
        M.StFrcs pSet leSet v (φ.imp ψ) p xs ∨
          (M.StFrcs pSet leSet v φ p xs ∧ M.StFrcs pSet leSet v (∼ψ) p xs)
      have hQDef : M.StDef 1 (fun ys ↦ Q (ys 0).val) :=
        (stDef_forces_fixed hZF hpM hleM v (φ.imp ψ) xs).or
          ((stDef_forces_fixed hZF hpM hleM v φ xs).and
            (stDef_forces_fixed hZF hpM hleM v (∼ψ) xs))
      have hDM : pSet.sep Q ∈ M := hQDef.sep_mem htr hZF.satisfiesComprehension hpM
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ pSet.sep Q, ZFSet.pair d q ∈ leSet := by
        intro q hq
        by_cases hf : M.StFrcs pSet leSet v (φ.imp ψ) q xs
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl hf⟩, hP.2.2.1 q hq⟩
        · rw [stFrcs_imp] at hf
          push Not at hf
          obtain ⟨r, hr, hrq, hφr, hnotψr⟩ := hf hq
          have hnotd : ¬ ∀ u ∈ pSet, ZFSet.pair u r ∈ leSet →
              ∃ w ∈ pSet, ZFSet.pair w u ∈ leSet ∧ M.StFrcs pSet leSet v ψ w xs :=
            fun hd ↦ hnotψr (StFrcs.dense hP hr hd)
          push Not at hnotd
          obtain ⟨u, hu, hur, hnotψu⟩ := hnotd
          exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inr ⟨hφr.mono hP hu hur,
            stFrcs_not_iff.mpr ⟨hu, hnotψu⟩⟩⟩, hP.2.2.2.1 u hu r hr q hq hur hrq⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 _ hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hf | ⟨hφp, hnotψp⟩
      · exact hno ⟨p, hpG, hf⟩
      · obtain ⟨q, hqG, hψq⟩ := (ihψ xs).mp (himp ((ihφ xs).mpr ⟨p, hpG, hφp⟩))
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (stFrcs_not_iff.mp hnotψp).2 r (hG.1 r hrG) hrp
          (hψq.mono hP (hG.1 r hrG) hrq)
    · rintro ⟨p, hpG, hf⟩ hφR
      obtain ⟨q, hqG, hφq⟩ := (ihφ xs).mp hφR
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      exact (ihψ xs).mpr ⟨r, hrG,
        (stFrcs_imp.mp hf).2 r (hG.1 r hrG) hrp (hφq.mono hP (hG.1 r hrG) hrq)⟩
  | @all m φ ih =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro hall
      by_contra hno
      let Q : ZFSet.{u} → Prop := fun p ↦
        M.StFrcs pSet leSet v φ.all p xs ∨
          ∃ τ : M, M.StFrcs pSet leSet v (∼φ) p (Fin.snoc xs τ)
      have hQDef : M.StDef 1 (fun zs ↦ Q (zs 0).val) :=
        (stDef_forces_fixed hZF hpM hleM v φ.all xs).or
          (StDef.ex (isDef_forces_fixed_snoc hZF hpM hleM v (∼φ) xs))
      have hDM : pSet.sep Q ∈ M := hQDef.sep_mem htr hZF.satisfiesComprehension hpM
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ pSet.sep Q, ZFSet.pair d q ∈ leSet := by
        intro q hq
        by_cases hf : M.StFrcs pSet leSet v φ.all q xs
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl hf⟩, hP.2.2.1 q hq⟩
        · rw [stFrcs_all] at hf
          push Not at hf
          obtain ⟨τ, hnotφ⟩ := hf hq
          have hnotd : ¬ ∀ u ∈ pSet, ZFSet.pair u q ∈ leSet →
              ∃ w ∈ pSet, ZFSet.pair w u ∈ leSet ∧ M.StFrcs pSet leSet v φ w (Fin.snoc xs τ) :=
            fun hd ↦ hnotφ (StFrcs.dense hP hq hd)
          push Not at hnotd
          obtain ⟨u, hu, huq, hnotφu⟩ := hnotd
          exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inr ⟨τ, stFrcs_not_iff.mpr ⟨hu, hnotφu⟩⟩⟩, huq⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 _ hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hf | ⟨τ, hnotφp⟩
      · exact hno ⟨p, hpG, hf⟩
      · have hsnoc : Fin.snoc (fun i ↦ valM (xs i)) (valM τ) =
            fun i ↦ valM ((Fin.snoc xs τ : Fin (m + 1) → M) i) := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        have hφR : φ.Realize (fun a ↦ valM (v a))
            (fun i ↦ valM ((Fin.snoc xs τ : Fin (m + 1) → M) i)) :=
          hsnoc ▸ hall (valM τ)
        obtain ⟨q, hqG, hφq⟩ := (ih (Fin.snoc xs τ)).mp hφR
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (stFrcs_not_iff.mp hnotφp).2 r (hG.1 r hrG) hrp
          (hφq.mono hP (hG.1 r hrG) hrq)
    · rintro ⟨p, hpG, hf⟩ y
      obtain ⟨τ, hτM, hτy⟩ := y.property
      have hyEq : valM ⟨τ, hτM⟩ = y := Subtype.ext hτy
      have hsnoc : Fin.snoc (fun i ↦ valM (xs i)) y =
          fun i ↦ valM ((Fin.snoc xs (⟨τ, hτM⟩ : M) : Fin (m + 1) → M) i) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hyEq]
        · simp
      rw [hsnoc]
      exact (ih (Fin.snoc xs ⟨τ, hτM⟩)).mpr ⟨p, hpG, (stFrcs_all.mp hf).2 ⟨τ, hτM⟩⟩

/-- General Forcing Truth Lemma phrased for arbitrary assignments `vG` and `xsG` into
`M.genericExtension G` together with matching names `v` and `xs` in `M`. -/
theorem forces_truth_iff_of_val {α : Type v} {n : ℕ} {pSet leSet one : ZFSet.{u}}
    {G : Set ZFSet.{u}}
    (hZF : M.IsZFModel) (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hG : M.IsGenericFilter pSet leSet one G)
    (φ : Language.set.BoundedFormula α n)
    {v : α → M} {vG : α → M.genericExtension G}
    (hv : ∀ a, ZFSet.nameVal G (v a).val = (vG a).val)
    {xs : Fin n → M} {xsG : Fin n → M.genericExtension G}
    (hxs : ∀ i, ZFSet.nameVal G (xs i).val = (xsG i).val) :
    φ.Realize vG xsG ↔ ∃ p ∈ G, M.StFrcs pSet leSet v φ p xs := by
  have hvEq : (fun a ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val, (v a).property, rfl⟩⟩ :
      M.genericExtension G)) = vG := funext fun a ↦ Subtype.ext (hv a)
  have hxsEq : (fun i ↦ (⟨ZFSet.nameVal G (xs i).val, ⟨(xs i).val, (xs i).property, rfl⟩⟩ :
      M.genericExtension G)) = xsG := funext fun i ↦ Subtype.ext (hxs i)
  rw [← hvEq, ← hxsEq]
  exact forces_truth_iff hZF hP hpM hleM hG v φ xs

end ZFClass

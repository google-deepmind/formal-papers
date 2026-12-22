module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelCovering
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import PaperLib.SetTheory.FineStructureDeterminacy.UnravelPushOne
import PaperLib.SetTheory.FineStructureDeterminacy.UnravelPushTwo

/-!
# Martin's Borel Determinacy Theorem

Assembly of Martin's 1985 proof of Borel determinacy via $k$-coverings of pruned trees
(Kechris §20.B):
1. **Closed unraveling**: `Descriptive.exists_closedUnraveling` combines the unraveling tree
   (`BorelUnraveling`) with the Player I and Player II strategy pushforwards (`UnravelPushOne`,
   `UnravelPushTwo`) to produce a $k$-covering pulling any closed payoff back to a clopen payoff.
2. **Borel unraveling**: `Descriptive.exists_borelUnraveling` extends closed unraveling to all
   Borel subsets of Baire space `ℕ → ℕ` by Borel induction, using
   `Descriptive.exists_invLimCovering` for countable unions.
3. **Borel determinacy**: `Descriptive.borel_determinacy` deduces determinacy of every Borel subset
   of `ℕ → ℕ` from open determinacy on pruned trees (`Descriptive.isDetermined_of_isOpenIn`) and
   determinacy transfer along coverings (`Descriptive.Covering.determinacy`).

## Main declarations
* `Descriptive.exists_closedUnraveling`
* `Descriptive.exists_borelUnraveling`
* `Descriptive.borel_determinacy`
-/

public section

open Function MeasureTheory Set

namespace Descriptive

section BorelDeterminacy

private noncomputable def unravelCovering (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) :
    Covering (unravelTree T S k) T k where
  proj := unravelProj
  map_mem _ hs := unravelTree_mem_map_proj hs
  inj_le s₁ s₂ h₁ h₂ hl hmap := by
    have hlen₂ : s₂.length ≤ 2 * k := by
      have hlen := congrArg List.length hmap
      simp only [List.length_map] at hlen
      omega
    have h1 := ((unravelNode_le_iff hl).mp h₁).2
    have h2 := ((unravelNode_le_iff hlen₂).mp h₂).2
    rw [h1, h2, hmap]
  surj_le t ht hl :=
    ⟨t.map .base,
      (unravelNode_le_iff (by simpa using hl)).mpr
        ⟨by simpa [List.map_map, Function.comp_def] using ht,
         by simp [List.map_map, Function.comp_def]⟩,
      by simp [List.map_map, Function.comp_def]⟩
  pushOne := unravelPushOne
  pushTwo := unravelPushTwo
  lift_one σ _ hx := unravelPushOne_lift σ hx
  lift_two τ _ hx := unravelPushTwo_lift τ hx
  pushOne_agree_le σ _ hs hl := unravelPushOne_agree_le σ hs hl
  pushTwo_agree_le τ _ hs hl := unravelPushTwo_agree_le τ hs hl
  pushOne_lipschitz _ _ _ h _ ht := unravelPushOne_lipschitz h ht
  pushTwo_lipschitz _ _ _ h _ ht := unravelPushTwo_lipschitz h ht

private lemma isOpenIn_congr {T : PrunedTree} {A B : Set (ℕ → T.Alpha)}
    (h : ∀ x ∈ PaperLib.SetTheory.Descriptive.body T.tree, x ∈ A ↔ x ∈ B)
      (hA : IsOpenIn T A) : IsOpenIn T B := by
  intro x hxT hxB
  obtain ⟨n, hn⟩ := hA x hxT ((h x hxT).mpr hxB)
  exact ⟨n, fun y hyT hpref ↦ (h y hyT).mp (hn y hyT hpref)⟩

private lemma isClopenIn_congr {T : PrunedTree} {A B : Set (ℕ → T.Alpha)}
    (h : ∀ x ∈ PaperLib.SetTheory.Descriptive.body T.tree, x ∈ A ↔ x ∈ B)
      (hA : IsClopenIn T A) : IsClopenIn T B :=
  ⟨isOpenIn_congr h hA.1, isOpenIn_congr (fun x hxT ↦ (h x hxT).not) hA.2⟩

/-- **Martin's Closed Unraveling Lemma** (Martin 1985; Kechris Lemma 20.7): for every pruned tree
`T`, every tree-closed set `A` on `T`, and every `k : ℕ`, there exists a `k`-covering `(T₁, c)` of
`T` pulling `A` back to a clopen set on `T₁`. -/
theorem exists_closedUnraveling (T : PrunedTree) {A : Set (ℕ → T.Alpha)} (hA : IsClosedIn T A)
    (k : ℕ) :
    ∃ (T₁ : PrunedTree) (c : Covering T₁ T k), IsClopenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A) := by
  let S : Descriptive.tree T.Alpha := Tree.prefixTree (PaperLib.SetTheory.Descriptive.body T.tree ∩
    A)
  refine ⟨unravelTree T S k, unravelCovering T S k, ?_⟩
  refine isClopenIn_congr (fun x hx ↦ ?_) (isClopenIn_unravelTree T S k)
  have hproj : unravelProj ∘ x ∈ PaperLib.SetTheory.Descriptive.body T.tree :=
    (unravelCovering T S k).map_body hx
  change unravelProj ∘ x ∈ PaperLib.SetTheory.Descriptive.body S ↔ unravelProj ∘ x ∈ A
  rw [← hA.eq_body_prefixTree]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hproj, h⟩⟩

private structure UnravelStepState (T : PrunedTree) (k : ℕ) : Type 1 where
  tree : PrunedTree
  cov : Covering tree T k

private def HasUnraveling (A : Set (ℕ → ℕ)) : Prop :=
  ∀ (T : PrunedTree) (f : (ℕ → T.Alpha) → (ℕ → ℕ)),
    (∀ U, IsOpen U → IsOpenIn T (f ⁻¹' U)) →
    ∀ k : ℕ, ∃ (T₁ : PrunedTree) (c : Covering T₁ T k),
      IsClopenIn T₁ ((fun x ↦ f (c.proj ∘ x)) ⁻¹' A)

private lemma hasUnraveling_iUnion {F : ℕ → Set (ℕ → ℕ)} (hF : ∀ n, HasUnraveling (F n)) :
    HasUnraveling (⋃ n, F n) := by
  intro T f hf k
  have hstep : ∀ (n : ℕ) (st : UnravelStepState T k),
      ∃ (T' : PrunedTree) (c' : Covering T' st.tree (k + n)),
        IsClopenIn T' ((fun x ↦ f (st.cov.proj ∘ (c'.proj ∘ x))) ⁻¹' F n) := fun n st ↦
    hF n st.tree (fun x ↦ f (st.cov.proj ∘ x))
      (fun U hU ↦ st.cov.preimage_isOpenIn (hf U hU)) (k + n)
  let next (n : ℕ) (st : UnravelStepState T k) : UnravelStepState T k :=
    ⟨(hstep n st).choose,
      ((hstep n st).choose_spec.choose.mono (Nat.le_add_right k n)).comp st.cov⟩
  let seq : ℕ → UnravelStepState T k := fun n ↦ Nat.rec ⟨T, Covering.id T k⟩ next n
  let Tseq : ℕ → PrunedTree := fun n ↦ (seq n).tree
  let C : ∀ n : ℕ, Covering (Tseq (n + 1)) (Tseq n) (k + n) :=
    fun n ↦ (hstep n (seq n)).choose_spec.choose
  have hcl_step (n : ℕ) :
      IsClopenIn (Tseq (n + 1)) ((fun x ↦ f ((seq (n + 1)).cov.proj ∘ x)) ⁻¹' F n) := by
    simpa [seq, next, Tseq, Function.comp_assoc] using (hstep n (seq n)).choose_spec.choose_spec
  have hproj_coh (n : ℕ) (a : InvLimAlpha C) :
      (seq n).cov.proj (invLimProj C n a) = invLimProj C 0 a := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hcomp : (seq (n + 1)).cov.proj (invLimProj C (n + 1) a) =
          (seq n).cov.proj ((C n).proj (invLimProj C (n + 1) a)) := rfl
      rw [hcomp, invLimProj_coh, ih]
  obtain ⟨cInf, hcInf⟩ := exists_invLimCovering C
  have hopen_n (n : ℕ) :
      IsOpenIn (invLimTree C) ((fun x ↦ f (cInf.proj ∘ x)) ⁻¹' F n) := by
    have heq : (fun x : ℕ → InvLimAlpha C ↦ f (cInf.proj ∘ x)) ⁻¹' F n =
        (fun x : ℕ → InvLimAlpha C ↦ invLimProj C (n + 1) ∘ x) ⁻¹'
          ((fun y ↦ f ((seq (n + 1)).cov.proj ∘ y)) ⁻¹' F n) := by
      ext x
      have hfx : cInf.proj ∘ x = (seq (n + 1)).cov.proj ∘ (invLimProj C (n + 1) ∘ x) :=
        funext fun i ↦ by rw [hcInf]; exact (hproj_coh (n + 1) (x i)).symm
      simp [Set.mem_preimage, hfx]
    rw [heq]
    exact invLimProj_preimage_isOpenIn C (n + 1) (hcl_step n).1
  have hopen_u : IsOpenIn (invLimTree C) ((fun x ↦ f (cInf.proj ∘ x)) ⁻¹' ⋃ n, F n) := by
    rw [Set.preimage_iUnion]
    exact isOpenIn_iUnion hopen_n
  obtain ⟨Tfin, d, hcl_fin⟩ :=
    exists_closedUnraveling (invLimTree C) (isClosedIn_compl_iff.mpr hopen_u) k
  refine ⟨Tfin, d.comp cInf, ?_⟩
  exact isClopenIn_compl_iff.mp hcl_fin

/-- **Martin's Borel Unraveling Theorem** (Martin 1985; Kechris Theorem 20.5): every Borel subset
`A ⊆ (ℕ → ℕ)` admits, for every pruned tree `T`, tree-continuous map `f : [T] → ℕ^ω`, and depth
`k : ℕ`, a `k`-covering pulling `f ⁻¹' A` back to a clopen set. -/
theorem exists_borelUnraveling {A : Set (ℕ → ℕ)} (hA : MeasurableSet A)
    (T : PrunedTree) (f : (ℕ → T.Alpha) → (ℕ → ℕ))
    (hf : ∀ U, IsOpen U → IsOpenIn T (f ⁻¹' U)) (k : ℕ) :
    ∃ (T₁ : PrunedTree) (c : Covering T₁ T k),
      IsClopenIn T₁ ((fun x ↦ f (c.proj ∘ x)) ⁻¹' A) := by
  have hunr : HasUnraveling A := by
    refine MeasurableSet.induction_on_open (C := fun s _ ↦ HasUnraveling s)
      (fun U hU T' f' hf' k' ↦ ?_) (fun t _ ht T' f' hf' k' ↦ ?_)
      (fun F _ _ hF ↦ hasUnraveling_iUnion hF) A hA
    · obtain ⟨T₁, c, hcl⟩ :=
        exists_closedUnraveling T' (isClosedIn_compl_iff.mpr (hf' U hU)) k'
      exact ⟨T₁, c, isClopenIn_compl_iff.mp hcl⟩
    · obtain ⟨T₁, c, hcl⟩ := ht T' f' hf' k'
      exact ⟨T₁, c, isClopenIn_compl_iff.mpr hcl⟩
  exact hunr T f hf k

/-- **Martin's Borel Determinacy Theorem** (Martin 1975, 1985): every Borel measurable subset of
Baire space `ℕ → ℕ` is determined in $\mathrm{ZFC}$ (formalized under standard Lean axioms). -/
theorem borel_determinacy {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) : IsDetermined A := by
  obtain ⟨T₁, c, hcl⟩ := exists_borelUnraveling hA baireTree _root_.id
    (fun _ hU ↦ isOpenIn_of_isOpen_baire hU) 0
  exact isDetermined_of_baireTree (c.determinacy (isDetermined_of_isOpenIn T₁ hcl.1))

end BorelDeterminacy

end Descriptive

module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.Greendlinger

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exterior Face Deletion, Relator Geodesic Convexity, and Vertex Injectivity

Establishes single-edge exterior face deletion (`Group.deleteExteriorFaceEdge`) and proves that in
any graphical `C'(1/K)` presentation with `12 ≤ K`:

1. Every Cayley geodesic between two vertices of a relator graph lifts to a walk inside that
   relator graph (`Group.relator_geodesic_convex`).
2. The canonical relator vertex map `P.embedVertex r v₀` is injective
   (`Group.embedVertex_injective`).

## Main declarations

* `Group.deleteExteriorFaceEdge`: deleting an exterior boundary edge merges its adjacent interior
  face into `D.fExt`, lowering `D.numInteriorFaces` by `1`.
* `Group.walk_splice_edge`, `Group.walk_remove_backtrack`: graph-walk splicing and backtrack
  removal helpers.
* `Group.relator_geodesic_convex`: Cayley geodesic convexity of relator graphs.
* `Group.embedVertex_injective`: injectivity of `P.embedVertex r v₀`.
-/

@[expose] public section

namespace Group

section ExteriorFaceDeletion

variable {S : Type} {P : GraphicalPresentation S}

/-- Deleting a single exterior-boundary edge `{d₀, D.M.α d₀}` separating an interior face `f` from
`D.fExt` merges `f` into `D.fExt`, drops `numInteriorFaces` by `1`, and replaces the single letter
at index `a` of `D.boundaryWord` with the remaining `D.faceLen f - 1` letters of `f`. -/
theorem deleteExteriorFaceEdge (D : ThetaDiagram P) (hred : D.IsReduced) (hns : D.NoSpurs)
    (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (a : ℕ)
    (ha : a < D.boundaryWord.length) (d₀ : D.M.Dart) (hd₀ : faceOf D.M d₀ = f)
    (hαd₀ : D.M.α d₀ = (D.M.φ ^ a) D.dStart) :
    ∃ D' : ThetaDiagram P,
      D'.numInteriorFaces + 1 = D.numInteriorFaces ∧
      D'.boundaryWord = D.boundaryWord.take a ++
        ((List.finRange (D.faceLen f - 1)).map fun j ↦ D.lbl ((D.M.φ ^ (j.val + 1)) d₀)) ++
        D.boundaryWord.drop (a + 1) := by
  classical
  have hcongr : ∀ {g : Quotient (orbitSetoid D.M.φ)} (hg : g ≠ D.fExt) {x y : D.M.Dart}
      (_hxy : x = y) (hx : faceOf D.M x = g) (hy : faceOf D.M y = g),
      D.vMap g hg x hx = D.vMap g hg y hy := by
    rintro _ _ _ _ rfl _ _; rfl
  set N := cycleLen D.M.φ D.dStart
  have hN_pos : 0 < N := cycleLen_pos D.M.φ D.dStart
  have haN : a < N := by rwa [D.boundaryWord_length] at ha
  set Lf := cycleLen D.M.φ d₀
  have hLf_eq : Lf = D.faceLen f := by rw [← hd₀, D.faceLen_eq_cycleLen d₀]
  have hφd₀_ne_self : D.M.φ d₀ ≠ d₀ := fun hfix ↦ by
    have hadj := D.vMap_adj f hf d₀ hd₀
    have hv := hcongr hf hfix ((faceOf_φ D.M d₀).trans hd₀) hd₀
    rw [hv] at hadj
    exact P.irrefl _ _ hadj
  have hLf_ge2 : 2 ≤ Lf := by
    have hp := cycleLen_pos D.M.φ d₀
    by_contra hlt
    have h1 : Lf = 1 := by omega
    have hpow : (D.M.φ ^ Lf) d₀ = d₀ := pow_cycleLen D.M.φ d₀
    rw [h1, pow_one] at hpow; exact hφd₀_ne_self hpow
  have hσ_ne : ∀ x : D.M.Dart, D.M.σ x ≠ x := D.σ_ne_self_of_noBacktracks_noSpurs hred.1 hns
  have hloop : ¬ (D.M.σ (D.M.α d₀) = d₀ ∧ D.M.σ d₀ = D.M.α d₀) :=
    fun ⟨h1, _⟩ ↦ hφd₀_ne_self (by rw [CombMap.φ_apply]; exact h1)
  have hfad : faceOf D.M (D.M.α d₀) = D.fExt := by
    rw [hαd₀, faceOf_pow_φ]; exact D.dStart_mem
  have hdiff : ¬ D.M.φ.SameCycle d₀ (D.M.α d₀) := fun hsc ↦
    hf (hd₀.symm.trans (((faceOf_eq_iff D.M d₀ (D.M.α d₀)).mpr hsc).trans hfad))
  set M' := D.M.deleteEdge d₀
  have hiso' : IsEmpty M'.Iso := deleteEdge_isEmpty_iso D.M d₀ D.hiso (hσ_ne d₀) (hσ_ne _) hloop
  have hdel := D.M.planar_deleteEdge_diffFace d₀ (by rw [D.hpl, D.hconn]; norm_num) hdiff
  have hconn' : M'.numComps = 1 := by
    change (D.M.deleteEdge d₀).numComps = 1; rw [hdel.1, D.hconn]
  have hpl' : M'.eulerChar = 2 := by
    change (D.M.deleteEdge d₀).eulerChar = 2; rw [hdel.2, hconn']; norm_num
  have hF_drop : M'.numFaces + 1 = D.M.numFaces := by
    have := D.M.deleteEdge_numFaces_of_not_sameCycle d₀ hdiff; omega
  have hF_ge2 : 2 ≤ D.M.numFaces := by
    have hi0 : Fintype.card D.M.Iso = 0 := @Fintype.card_eq_zero _ _ D.hiso
    have hFeq : D.M.numFaces = Fintype.card (Quotient (orbitSetoid D.M.φ)) := by
      change numCycles D.M.φ + Fintype.card D.M.Iso = _
      rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]
    have h2 : 2 ≤ Fintype.card (Quotient (orbitSetoid D.M.φ)) :=
      Fintype.one_lt_card_iff.mpr ⟨f, D.fExt, hf⟩
    omega
  have hφd₀_ne : D.M.φ d₀ ≠ d₀ ∧ D.M.φ d₀ ≠ D.M.α d₀ :=
    ⟨hφd₀_ne_self, fun h ↦ hσ_ne (D.M.α d₀) (by rwa [CombMap.φ_apply] at h)⟩
  let seq : ℕ → D.M.Dart := fun k ↦
    if k < a then (D.M.φ ^ k) D.dStart
    else if k < a + (Lf - 1) then (D.M.φ ^ (k - a + 1)) d₀
    else (D.M.φ ^ (k - (Lf - 1) + 1)) D.dStart
  have hseq_mem : ∀ k : ℕ, k < N + Lf - 2 → seq k ≠ d₀ ∧ seq k ≠ D.M.α d₀ := fun k hk ↦ by
    dsimp only [seq]
    have hinjN := pow_injOn_fin_cycleLen D.M.φ D.dStart
    have hinjF := pow_injOn_fin_cycleLen D.M.φ d₀
    split_ifs with h1 h2
    · refine ⟨fun heq ↦ hf (hd₀.symm.trans (by rw [← heq, faceOf_pow_φ]; exact D.dStart_mem)),
        fun heq ↦ ?_⟩
      rw [hαd₀] at heq
      have := congrArg Fin.val (@hinjN ⟨k, by omega⟩ ⟨a, haN⟩ heq); dsimp only at this; omega
    · refine ⟨fun heq ↦ cycleLen_minimal D.M.φ d₀ (j := k - a + 1) (by omega) (by omega) heq,
        fun heq ↦ hf (by rw [← hd₀, ← faceOf_pow_φ D.M (k - a + 1) d₀, heq]; exact hfad)⟩
    · refine ⟨fun heq ↦ hf (hd₀.symm.trans (by rw [← heq, faceOf_pow_φ]; exact D.dStart_mem)),
        fun heq ↦ ?_⟩
      rw [hαd₀] at heq
      have := congrArg Fin.val (@hinjN ⟨k - (Lf - 1) + 1, by omega⟩ ⟨a, haN⟩ heq)
      dsimp only at this; omega
  let dStart' : M'.Dart := ⟨⟨seq 0, (hseq_mem 0 (by omega)).1⟩, (hseq_mem 0 (by omega)).2⟩
  have hseq_step : ∀ (k : ℕ) (hk : k < N + Lf - 2),
      (M'.φ ⟨⟨seq k, (hseq_mem k hk).1⟩, (hseq_mem k hk).2⟩).val.val =
        if k + 1 < N + Lf - 2 then seq (k + 1) else seq 0 := by
    intro k hk
    let xk : M'.Dart := ⟨⟨seq k, (hseq_mem k hk).1⟩, (hseq_mem k hk).2⟩
    have hstep_ne : ∀ (x : M'.Dart), D.M.φ x.val.val ≠ d₀ → D.M.φ x.val.val ≠ D.M.α d₀ →
        (M'.φ x).val.val = D.M.φ x.val.val := deleteEdge_φ_eq_of_ne D.M d₀
    have hstep_ad : ∀ (x : M'.Dart), D.M.φ x.val.val = D.M.α d₀ → (M'.φ x).val.val = D.M.φ d₀ :=
      fun x hx ↦ deleteEdge_φ_of_eq_ad D.M d₀ x hx hφd₀_ne.1
    have hstep_d : ∀ (x : M'.Dart), D.M.φ x.val.val = d₀ →
        (M'.φ x).val.val = if D.M.φ (D.M.α d₀) = D.M.α d₀ then D.M.φ d₀ else D.M.φ (D.M.α d₀) :=
      fun x hx ↦ by
        rw [deleteEdge_φ_val]; dsimp only
        simp only [hx, ↓reduceIte]
        by_cases hfix : D.M.φ (D.M.α d₀) = D.M.α d₀
        · simp only [hfix, ↓reduceIte, hφd₀_ne.1]
        · simp only [hfix, ↓reduceIte]
    change (M'.φ xk).val.val = _
    by_cases h1 : k < a
    · have hsk : seq k = (D.M.φ ^ k) D.dStart := by dsimp only [seq]; simp only [h1, ↓reduceIte]
      have hφk : D.M.φ (seq k) = (D.M.φ ^ (k + 1)) D.dStart := by
        rw [hsk, pow_succ', Equiv.Perm.mul_apply]
      have hlt_tot : k + 1 < N + Lf - 2 := by omega
      simp only [hlt_tot, ↓reduceIte]
      by_cases hka : k + 1 = a
      · rw [hstep_ad xk (by rw [show xk.val.val = seq k from rfl, hφk, hka, hαd₀])]
        dsimp only [seq]
        simp only [show ¬ (k + 1 < a) by omega, show k + 1 < a + (Lf - 1) by omega, ↓reduceIte,
          show k + 1 - a + 1 = 1 by omega, pow_one]
      · have hne1 : D.M.φ (seq k) ≠ d₀ := fun h ↦
          hf (hd₀.symm.trans (by rw [← h, hφk, faceOf_pow_φ]; exact D.dStart_mem))
        have hne2 : D.M.φ (seq k) ≠ D.M.α d₀ := fun h ↦ by
          rw [hφk, hαd₀] at h
          have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
            ⟨k + 1, by omega⟩ ⟨a, haN⟩ h)
          dsimp only at this; omega
        rw [hstep_ne xk hne1 hne2, show xk.val.val = seq k from rfl, hφk]
        dsimp only [seq]; simp only [show k + 1 < a by omega, ↓reduceIte]
    · by_cases h2 : k < a + (Lf - 1)
      · have hsk : seq k = (D.M.φ ^ (k - a + 1)) d₀ := by
          dsimp only [seq]; simp only [h1, h2, ↓reduceIte]
        have hφk : D.M.φ (seq k) = (D.M.φ ^ (k - a + 2)) d₀ := by
          rw [hsk, ← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlastF : k + 1 < a + (Lf - 1)
        · have hlt_tot : k + 1 < N + Lf - 2 := by omega
          simp only [hlt_tot, ↓reduceIte]
          have hne1 : D.M.φ (seq k) ≠ d₀ := fun h ↦
            cycleLen_minimal D.M.φ d₀ (j := k - a + 2) (by omega) (by omega) (hφk.symm.trans h)
          have hne2 : D.M.φ (seq k) ≠ D.M.α d₀ := fun h ↦
            hf (by rw [← hd₀, ← faceOf_pow_φ D.M (k - a + 2) d₀, ← hφk, h]; exact hfad)
          rw [hstep_ne xk hne1 hne2, show xk.val.val = seq k from rfl, hφk]
          dsimp only [seq]
          simp only [show ¬ (k + 1 < a) by omega, hlastF, ↓reduceIte,
            show k + 1 - a + 1 = k - a + 2 by omega]
        · have hφd : D.M.φ (seq k) = d₀ := by
            rw [hφk, show k - a + 2 = Lf by omega]; exact pow_cycleLen D.M.φ d₀
          rw [hstep_d xk hφd]
          by_cases hlt_tot : k + 1 < N + Lf - 2
          · simp only [hlt_tot, ↓reduceIte]
            have haN1 : a + 1 < N := by omega
            have hne_fix : D.M.φ (D.M.α d₀) ≠ D.M.α d₀ := fun h ↦ by
              rw [hαd₀, ← Equiv.Perm.mul_apply, ← pow_succ'] at h
              have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
                ⟨a + 1, haN1⟩ ⟨a, haN⟩ h)
              dsimp only at this; omega
            simp only [hne_fix, ↓reduceIte]
            rw [hαd₀, ← Equiv.Perm.mul_apply, ← pow_succ']
            dsimp only [seq]
            simp only [show ¬ (k + 1 < a) by omega, hlastF, ↓reduceIte,
              show k + 1 - (Lf - 1) + 1 = a + 1 by omega]
          · simp only [hlt_tot, ↓reduceIte]
            have haN1 : a + 1 = N := by omega
            have hφad : D.M.φ (D.M.α d₀) = D.dStart := by
              rw [hαd₀, ← Equiv.Perm.mul_apply, ← pow_succ', haN1]
              exact pow_cycleLen D.M.φ D.dStart
            by_cases ha0 : a = 0
            · have hfix : D.M.φ (D.M.α d₀) = D.M.α d₀ := by
                rw [hφad, hαd₀, ha0]; simp
              simp only [hfix, ↓reduceIte, seq, ha0, Nat.not_lt_zero, zero_add,
                show 0 < Lf - 1 by omega, ↓reduceIte, Nat.sub_zero, pow_one]
            · have hne_fix : D.M.φ (D.M.α d₀) ≠ D.M.α d₀ := fun h ↦ by
                rw [hφad, hαd₀] at h
                have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
                  ⟨0, hN_pos⟩ ⟨a, haN⟩ (by simpa using h))
                dsimp only at this; omega
              rw [ite_eq_right (fun h ↦ False.elim (hne_fix h))]
              simp only [hφad, seq, show 0 < a by omega, ↓reduceIte,
                pow_zero, Equiv.Perm.coe_one, id_eq]
      · have hsk : seq k = (D.M.φ ^ (k - (Lf - 1) + 1)) D.dStart := by
          dsimp only [seq]; simp only [h1, h2, ↓reduceIte]
        have hφk : D.M.φ (seq k) = (D.M.φ ^ (k - (Lf - 1) + 2)) D.dStart := by
          rw [hsk, ← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlt_tot : k + 1 < N + Lf - 2
        · simp only [hlt_tot, ↓reduceIte]
          have hne1 : D.M.φ (seq k) ≠ d₀ := fun h ↦
            hf (hd₀.symm.trans (by rw [← h, hφk, faceOf_pow_φ]; exact D.dStart_mem))
          have hne2 : D.M.φ (seq k) ≠ D.M.α d₀ := fun h ↦ by
            rw [hφk, hαd₀] at h
            have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
              ⟨k - (Lf - 1) + 2, by omega⟩ ⟨a, haN⟩ h)
            dsimp only at this; omega
          rw [hstep_ne xk hne1 hne2, show xk.val.val = seq k from rfl, hφk]
          dsimp only [seq]
          simp only [show ¬ (k + 1 < a) by omega, show ¬ (k + 1 < a + (Lf - 1)) by omega,
            ↓reduceIte, show k + 1 - (Lf - 1) + 1 = k - (Lf - 1) + 2 by omega]
        · simp only [hlt_tot, ↓reduceIte]
          have hφ_end : D.M.φ (seq k) = D.dStart := by
            rw [hφk, show k - (Lf - 1) + 2 = N by omega]; exact pow_cycleLen D.M.φ D.dStart
          by_cases ha0 : a = 0
          · have hφ_ad : D.M.φ (seq k) = D.M.α d₀ := by rw [hφ_end, hαd₀, ha0]; simp
            rw [hstep_ad xk hφ_ad]
            dsimp only [seq]
            simp only [ha0, Nat.not_lt_zero, zero_add, show 0 < Lf - 1 by omega, ↓reduceIte,
              Nat.sub_zero, pow_one]
          · have hne1 : D.M.φ (seq k) ≠ d₀ := fun h ↦
              hf (hd₀.symm.trans (by rw [← h, hφ_end]; exact D.dStart_mem))
            have hne2 : D.M.φ (seq k) ≠ D.M.α d₀ := fun h ↦ by
              rw [hφ_end, hαd₀] at h
              have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
                ⟨0, hN_pos⟩ ⟨a, haN⟩ (by simpa using h))
              dsimp only at this; omega
            rw [hstep_ne xk hne1 hne2, show xk.val.val = seq k from rfl, hφ_end]
            dsimp only [seq]; simp only [show 0 < a by omega, ↓reduceIte, pow_zero,
              Equiv.Perm.coe_one, id_eq]
  have hpow_seq : ∀ k : ℕ, k < N + Lf - 2 → ((M'.φ ^ k) dStart').val.val = seq k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hsub : (M'.φ ^ k) dStart' =
          ⟨⟨seq k, (hseq_mem k (by omega)).1⟩, (hseq_mem k (by omega)).2⟩ :=
        Subtype.ext (Subtype.ext (ih (by omega)))
      rw [hsub, hseq_step k (by omega)]; simp only [hk, ↓reduceIte]
  have hseq_inj : ∀ i j : ℕ, i < N + Lf - 2 → j < N + Lf - 2 → seq i = seq j → i = j := by
    intro i j hi hj heq
    have hface_split : ∀ k < N + Lf - 2,
        faceOf D.M (seq k) = if a ≤ k ∧ k < a + (Lf - 1) then f else D.fExt := fun k hk ↦ by
      dsimp only [seq]
      split_ifs with h1 h2 h3 h4
      · omega
      · rw [faceOf_pow_φ]; exact D.dStart_mem
      · rw [faceOf_pow_φ]; exact hd₀
      · omega
      · omega
      · rw [faceOf_pow_φ]; exact D.dStart_mem
    have hf_eq : (if a ≤ i ∧ i < a + (Lf - 1) then f else D.fExt) =
        (if a ≤ j ∧ j < a + (Lf - 1) then f else D.fExt) := by
      rw [← hface_split i hi, ← hface_split j hj, heq]
    by_cases hiF : a ≤ i ∧ i < a + (Lf - 1) <;> by_cases hjF : a ≤ j ∧ j < a + (Lf - 1)
    · dsimp only [seq] at heq
      simp only [show ¬ (i < a) by omega, hiF.2, show ¬ (j < a) by omega, hjF.2,
        ↓reduceIte] at heq
      have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ d₀
        ⟨i - a + 1, by omega⟩ ⟨j - a + 1, by omega⟩ heq)
      dsimp only at this; omega
    · simp only [hiF, hjF, ↓reduceIte] at hf_eq; exact False.elim (hf hf_eq)
    · simp only [hiF, hjF, ↓reduceIte] at hf_eq; exact False.elim (hf hf_eq.symm)
    · have hidx : ∀ k, k < N + Lf - 2 → ¬ (a ≤ k ∧ k < a + (Lf - 1)) →
          seq k = (D.M.φ ^ (if k < a then k else k - (Lf - 1) + 1)) D.dStart := fun k _ hk ↦ by
        dsimp only [seq]; split_ifs with h1 h2 <;> [rfl; omega; rfl]
      rw [hidx i hi hiF, hidx j hj hjF] at heq
      have := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ D.dStart
        ⟨if i < a then i else i - (Lf - 1) + 1, by split_ifs <;> omega⟩
        ⟨if j < a then j else j - (Lf - 1) + 1, by split_ifs <;> omega⟩ heq)
      dsimp only at this; split_ifs at this <;> omega
  have hcl_dStart' : cycleLen M'.φ dStart' = N + Lf - 2 := by
    have hret : (M'.φ ^ (N + Lf - 2)) dStart' = dStart' := by
      have hpos : 0 < N + Lf - 2 := by omega
      rw [show N + Lf - 2 = (N + Lf - 3) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      apply Subtype.ext; apply Subtype.ext
      have hsub : (M'.φ ^ (N + Lf - 3)) dStart' =
          ⟨⟨seq (N + Lf - 3), (hseq_mem _ (by omega)).1⟩, (hseq_mem _ (by omega)).2⟩ :=
        Subtype.ext (Subtype.ext (hpow_seq (N + Lf - 3) (by omega)))
      rw [hsub, hseq_step (N + Lf - 3) (by omega)]
      simp only [show ¬ (N + Lf - 3 + 1 < N + Lf - 2) by omega, ↓reduceIte]; rfl
    have hle1 : cycleLen M'.φ dStart' ≤ N + Lf - 2 := by
      by_contra hgt
      exact cycleLen_minimal M'.φ dStart' (j := N + Lf - 2) (by omega) (by omega) hret
    have hle2 : N + Lf - 2 ≤ cycleLen M'.φ dStart' := by
      by_contra hlt
      have hpos := cycleLen_pos M'.φ dStart'
      have h0 := hpow_seq (cycleLen M'.φ dStart') (by omega)
      rw [pow_cycleLen M'.φ dStart'] at h0
      have := hseq_inj 0 (cycleLen M'.φ dStart') (by omega) (by omega) h0
      omega
    omega
  let fExt' := faceOf M' dStart'
  have hnot_f_ext : ∀ x : M'.Dart, faceOf M' x ≠ fExt' →
      faceOf D.M x.val.val ≠ f ∧ faceOf D.M x.val.val ≠ D.fExt := by
    have hmem_ext' : ∀ x : M'.Dart, (faceOf D.M x.val.val = f ∨ faceOf D.M x.val.val = D.fExt) →
        faceOf M' x = fExt' := fun x hx ↦ by
      rcases hx with hf_x | he_x
      · rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ x.val.val).mp
            ((faceOf_eq_iff D.M d₀ x.val.val).mp (hd₀.trans hf_x.symm)) with ⟨t, ht⟩
        set r := t % Lf
        have hr_lt : r < Lf := Nat.mod_lt t (cycleLen_pos D.M.φ d₀)
        have hr_eq : (D.M.φ ^ r) d₀ = x.val.val := by dsimp only [r]; rw [pow_mod_cycleLen, ht]
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0, pow_zero, Equiv.Perm.coe_one, id_eq] at hr_eq
          exact x.val.property hr_eq.symm
        have hseq_hit : seq (a + (r - 1)) = x.val.val := by
          dsimp only [seq]
          simp only [show ¬ (a + (r - 1) < a) by omega,
            show a + (r - 1) < a + (Lf - 1) by omega, ↓reduceIte,
            show a + (r - 1) - a + 1 = r by omega, hr_eq]
        have hpow_hit : (M'.φ ^ (a + (r - 1))) dStart' = x :=
          Subtype.ext (Subtype.ext ((hpow_seq (a + (r - 1)) (by omega)).trans hseq_hit))
        exact (faceOf_eq_iff M' x dStart').mpr
          ((sameCycle_iff_exists_nat_pow M'.φ dStart' x).mpr ⟨a + (r - 1), hpow_hit⟩).symm
      · rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart x.val.val).mp
            ((faceOf_eq_iff D.M D.dStart x.val.val).mp (D.dStart_mem.trans he_x.symm)) with ⟨t, ht⟩
        set r := t % N
        have hr_lt : r < N := Nat.mod_lt t hN_pos
        have hr_eq : (D.M.φ ^ r) D.dStart = x.val.val := by
            dsimp only [r]; rw [pow_mod_cycleLen, ht]
        have hr_ne_a : r ≠ a := fun h ↦ x.property (by rw [← hr_eq, h, hαd₀])
        by_cases hra : r < a
        · have hpow_hit : (M'.φ ^ r) dStart' = x :=
            Subtype.ext (Subtype.ext ((hpow_seq r (by omega)).trans (by
              dsimp only [seq]; simp only [hra, ↓reduceIte, hr_eq])))
          exact (faceOf_eq_iff M' x dStart').mpr
            ((sameCycle_iff_exists_nat_pow M'.φ dStart' x).mpr ⟨r, hpow_hit⟩).symm
        · have hpow_hit : (M'.φ ^ (r + (Lf - 1) - 1)) dStart' = x :=
            Subtype.ext (Subtype.ext ((hpow_seq (r + (Lf - 1) - 1) (by omega)).trans (by
              dsimp only [seq]
              simp only [show ¬ (r + (Lf - 1) - 1 < a) by omega,
                show ¬ (r + (Lf - 1) - 1 < a + (Lf - 1)) by omega, ↓reduceIte,
                show r + (Lf - 1) - 1 - (Lf - 1) + 1 = r by omega, hr_eq])))
          exact (faceOf_eq_iff M' x dStart').mpr
            ((sameCycle_iff_exists_nat_pow M'.φ dStart' x).mpr
              ⟨r + (Lf - 1) - 1, hpow_hit⟩).symm
    exact fun x hx ↦
      ⟨fun h ↦ hx (hmem_ext' x (Or.inl h)), fun h ↦ hx (hmem_ext' x (Or.inr h))⟩
  have hproj_wd : ∀ x y : M'.Dart, M'.φ.SameCycle x y →
      (if faceOf M' x = fExt' then D.fExt else faceOf D.M x.val.val) =
        (if faceOf M' y = fExt' then D.fExt else faceOf D.M y.val.val) := fun x y hsc ↦ by
    have hfeq : faceOf M' x = faceOf M' y := Quotient.sound hsc
    by_cases hx : faceOf M' x = fExt'
    · simp only [hx, hfeq ▸ hx, ↓reduceIte]
    · have hy : faceOf M' y ≠ fExt' := hfeq ▸ hx
      simp only [hx, hy, ↓reduceIte]
      rcases (sameCycle_iff_exists_nat_pow M'.φ x y).mp hsc with ⟨k, rfl⟩
      have hne := hnot_f_ext x hx
      have hpow := (deleteEdge_untouched_face_pow D.M d₀ x
        (hd₀.symm ▸ hne.1) (hfad.symm ▸ hne.2)).1 k
      rw [hpow, faceOf_pow_φ]
  let projF : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun x : M'.Dart ↦ if faceOf M' x = fExt' then D.fExt else faceOf D.M x.val.val)
      hproj_wd
  have hproj_ne : ∀ g : Quotient (orbitSetoid M'.φ), g ≠ fExt' → projF g ≠ D.fExt :=
    fun g hg ↦ Quotient.inductionOn g (fun x hx ↦ by
      have hx' : faceOf M' x ≠ fExt' := hx
      change (if faceOf M' x = fExt' then D.fExt else faceOf D.M x.val.val) ≠ D.fExt
      simp only [hx', ↓reduceIte]; exact (hnot_f_ext x hx').2) hg
  have hproj_val : ∀ (g : Quotient (orbitSetoid M'.φ)) (hg : g ≠ fExt') (x : M'.Dart),
      faceOf M' x = g → faceOf D.M x.val.val = projF g := fun g hg x hx ↦ by
    rw [← hx]; change faceOf D.M x.val.val = if faceOf M' x =
        fExt' then D.fExt else faceOf D.M x.val.val
    simp only [hx ▸ hg, ↓reduceIte]
  have hM'φ_eq : ∀ (g : Quotient (orbitSetoid M'.φ)) (hg : g ≠ fExt') (x : M'.Dart),
      faceOf M' x = g → (M'.φ x).val.val = D.M.φ x.val.val := fun g hg x hx ↦ by
    have hne := hnot_f_ext x (hx ▸ hg)
    have h1 := (deleteEdge_untouched_face_pow D.M d₀ x (hd₀.symm ▸ hne.1)
      (hfad.symm ▸ hne.2)).1 1
    simpa using h1
  let D' : ThetaDiagram P := {
    M := M', hiso := hiso', hconn := hconn', hpl := hpl', fExt := fExt', dStart := dStart'
    dStart_mem := rfl, lbl := fun x ↦ D.lbl x.val.val, lbl_α := fun x ↦ D.lbl_α x.val.val
    rel := fun g hg ↦ D.rel (projF g) (hproj_ne g hg)
    vMap := fun g hg x hx ↦ D.vMap (projF g) (hproj_ne g hg) x.val.val (hproj_val g hg x hx)
    vMap_adj := fun g hg x hx ↦ by
      rw [hcongr (hproj_ne g hg) (hM'φ_eq g hg x hx) _
        ((faceOf_φ D.M x.val.val).trans (hproj_val g hg x hx))]
      exact D.vMap_adj (projF g) (hproj_ne g hg) x.val.val (hproj_val g hg x hx)
    vMap_lbl := fun g hg x hx ↦ by
      rw [hcongr (hproj_ne g hg) (hM'φ_eq g hg x hx) _
        ((faceOf_φ D.M x.val.val).trans (hproj_val g hg x hx))]
      exact D.vMap_lbl (projF g) (hproj_ne g hg) x.val.val (hproj_val g hg x hx) }
  refine ⟨D', ?_, ?_⟩
  · change M'.numFaces - 1 + 1 = D.M.numFaces - 1; omega
  · set mid := (List.finRange (D.faceLen f - 1)).map fun j ↦ D.lbl ((D.M.φ ^ (j.val + 1)) d₀)
    have htake_len : (D.boundaryWord.take a).length = a := by
      rw [List.length_take]; omega
    have hmid_len : mid.length = Lf - 1 := by simp [mid, hLf_eq]
    have hdrop_len : (D.boundaryWord.drop (a + 1)).length = N - (a + 1) := by
      rw [List.length_drop, D.boundaryWord_length]
    refine List.ext_getElem ?_ fun i h1 _ ↦ ?_
    · rw [D'.boundaryWord_length, show cycleLen D'.M.φ D'.dStart = N + Lf - 2 from hcl_dStart',
        List.length_append, List.length_append, htake_len, hmid_len, hdrop_len]; omega
    · have hi : i < N + Lf - 2 := by
        rw [D'.boundaryWord_length] at h1; exact hcl_dStart' ▸ h1
      rw [D'.boundaryWord_getElem h1]
      change D.lbl (((M'.φ ^ i) dStart').val.val) = _
      rw [hpow_seq i hi]
      dsimp only [seq]
      have htm : (D.boundaryWord.take a ++ mid).length = a + (Lf - 1) := by
        rw [List.length_append, htake_len, hmid_len]
      by_cases h1' : i < a
      · simp only [h1', ↓reduceIte]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega)]
      · by_cases h2' : i < a + (Lf - 1)
        · simp only [h1', h2', ↓reduceIte]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [mid, htake_len, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        · simp only [h1', h2', ↓reduceIte]
          rw [List.getElem_append_right (by omega), List.getElem_drop,
            D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega)]
          have hidx : i - (Lf - 1) + 1 =
              a + 1 + (i - (D.boundaryWord.take a ++ mid).length) := by rw [htm]; omega
          rw [hidx]

end ExteriorFaceDeletion

section RelatorConvexityAndInjectivity

variable {S : Type}

private lemma walkSub_apply {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L)
    (i : Fin (m + 1)) : walkSub p a m h i = p ⟨a + i.val, by omega⟩ := rfl

private lemma walkWord_walkSub {V S : Type*} (lbl : V → V → S × Bool) {L : ℕ}
    (p : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L) :
    walkWord lbl (walkSub p a m h) = ((walkWord lbl p).drop a).take m := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  simp only [walkWord_def, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk]
  rw [walkSub_apply, walkSub_apply]
  congr 1

private lemma walkAppend_zero {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V)
    (p₂ : Fin (L₂ + 1) → V) : walkAppend p₁ p₂ 0 = p₁ 0 := dite_eq_left (Nat.zero_le L₁)

private lemma walkAppend_last {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V)
    (p₂ : Fin (L₂ + 1) → V) (hm : p₁ (Fin.last L₁) = p₂ 0) :
    walkAppend p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) := by
  by_cases h0 : L₂ = 0
  · subst h0
    have h1 : walkAppend p₁ p₂ (Fin.last (L₁ + 0)) = p₁ (Fin.last L₁) := dite_eq_left (by simp)
    exact h1.trans hm
  · have h1 : walkAppend p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ ⟨L₁ + L₂ - L₁, by omega⟩ :=
      dite_eq_right (by simp; omega)
    exact h1.trans (congrArg p₂ (Fin.ext (by simp)))

/-- Replacing edge `a` of a walk `p` in `P.V r` by a walk `q` with matching endpoints produces a
walk with the same endpoints whose `walkWord` replaces letter `a` by `walkWord q`. -/
theorem walk_splice_edge (P : GraphicalPresentation S) {r : P.Rel} {L₁ M : ℕ}
    (p : Fin (L₁ + 1) → P.V r) (hp : IsGraphWalk (P.adj r) p) (a : ℕ) (ha : a < L₁)
    (q : Fin (M + 1) → P.V r) (hq : IsGraphWalk (P.adj r) q)
    (hq0 : q 0 = p ⟨a, by omega⟩) (hqM : q (Fin.last M) = p ⟨a + 1, by omega⟩) :
    ∃ p' : Fin (a + M + (L₁ - 1 - a) + 1) → P.V r,
      IsGraphWalk (P.adj r) p' ∧
      p' 0 = p 0 ∧ p' (Fin.last _) = p (Fin.last L₁) ∧
      walkWord (P.lbl r) p' =
        (walkWord (P.lbl r) p).take a ++ walkWord (P.lbl r) q ++
          (walkWord (P.lbl r) p).drop (a + 1) := by
  let pPre := walkSub p 0 a (by omega)
  let pSuf := walkSub p (a + 1) (L₁ - 1 - a) (by omega)
  have hpPre : IsGraphWalk (P.adj r) pPre := isGraphWalk_walkSub hp 0 a (by omega)
  have hpSuf : IsGraphWalk (P.adj r) pSuf :=
    isGraphWalk_walkSub hp (a + 1) (L₁ - 1 - a) (by omega)
  have hm1 : pPre (Fin.last a) = q 0 := by
    rw [hq0, show pPre (Fin.last a) = p ⟨0 + a, by omega⟩ from walkSub_apply p 0 a _ (Fin.last a)]
    exact congrArg p (Fin.ext (by simp))
  let p12 := walkAppend pPre q
  have hp12 : IsGraphWalk (P.adj r) p12 := isGraphWalk_walkAppend hpPre hq hm1
  have hm2 : p12 (Fin.last (a + M)) = pSuf 0 := by
    rw [show p12 (Fin.last (a + M)) = q (Fin.last M) from walkAppend_last pPre q hm1, hqM,
      show pSuf 0 = p ⟨a + 1 + 0, by omega⟩ from walkSub_apply p (a + 1) (L₁ - 1 - a) _ 0]
  let p' := walkAppend p12 pSuf
  refine ⟨p', isGraphWalk_walkAppend hp12 hpSuf hm2, ?_, ?_, ?_⟩
  · rw [show p' 0 = p12 0 from walkAppend_zero p12 pSuf,
      show p12 0 = pPre 0 from walkAppend_zero pPre q,
      show pPre 0 = p ⟨0 + 0, by omega⟩ from walkSub_apply p 0 a _ 0]
    exact congrArg p (Fin.ext (by simp))
  · rw [show p' (Fin.last _) = pSuf (Fin.last _) from walkAppend_last p12 pSuf hm2,
      show pSuf (Fin.last _) = p ⟨a + 1 + (L₁ - 1 - a), by omega⟩ from
        walkSub_apply p (a + 1) (L₁ - 1 - a) _ (Fin.last _)]
    exact congrArg p (Fin.ext (by simp; omega))
  · have hsuf : ((walkWord (P.lbl r) p).drop (a + 1)).take (L₁ - 1 - a) =
        (walkWord (P.lbl r) p).drop (a + 1) :=
      List.take_of_length_le (by rw [List.length_drop, walkWord_length]; omega)
    rw [walkWord_walkAppend (P.lbl r) p12 pSuf hm2, walkWord_walkAppend (P.lbl r) pPre q hm1,
      show walkWord (P.lbl r) pPre = ((walkWord (P.lbl r) p).drop 0).take a from
        walkWord_walkSub (P.lbl r) p 0 a (by omega),
      show walkWord (P.lbl r) pSuf = ((walkWord (P.lbl r) p).drop (a + 1)).take (L₁ - 1 - a) from
        walkWord_walkSub (P.lbl r) p (a + 1) (L₁ - 1 - a) (by omega),
      List.drop_zero, hsuf]

/-- Removing a 2-step backtrack `p i = p (i + 2)` shortens a walk in `P.V r` while preserving its
endpoints and `evalWord`. -/
theorem walk_remove_backtrack (P : GraphicalPresentation S) {r : P.Rel} {L : ℕ}
    (p : Fin (L + 1) → P.V r) (hp : IsGraphWalk (P.adj r) p) (i : ℕ) (hi : i + 2 ≤ L)
    (hbt : p ⟨i, by omega⟩ = p ⟨i + 2, by omega⟩) :
    ∃ p' : Fin (i + (L - (i + 2)) + 1) → P.V r,
      IsGraphWalk (P.adj r) p' ∧
      p' 0 = p 0 ∧ p' (Fin.last _) = p (Fin.last L) ∧
      evalWord (walkWord (P.lbl r) p') = evalWord (walkWord (P.lbl r) p) := by
  let p₁ := walkSub p 0 i (by omega)
  let p₂ := walkSub p (i + 2) (L - (i + 2)) (by omega)
  have hm : p₁ (Fin.last i) = p₂ 0 := by
    rw [show p₁ (Fin.last i) = p ⟨0 + i, by omega⟩ from walkSub_apply p 0 i _ (Fin.last i),
      show p₂ 0 = p ⟨i + 2 + 0, by omega⟩ from walkSub_apply p (i + 2) (L - (i + 2)) _ 0]
    convert hbt using 2; ext; simp
  let p' := walkAppend p₁ p₂
  refine ⟨p', isGraphWalk_walkAppend (isGraphWalk_walkSub hp 0 i (by omega))
    (isGraphWalk_walkSub hp (i + 2) (L - (i + 2)) (by omega)) hm, ?_, ?_, ?_⟩
  · rw [show p' 0 = p₁ 0 from walkAppend_zero p₁ p₂,
      show p₁ 0 = p ⟨0 + 0, by omega⟩ from walkSub_apply p 0 i _ 0]
    exact congrArg p (Fin.ext (by simp))
  · rw [show p' (Fin.last _) = p₂ (Fin.last _) from walkAppend_last p₁ p₂ hm,
      show p₂ (Fin.last _) = p ⟨i + 2 + (L - (i + 2)), by omega⟩ from
        walkSub_apply p (i + 2) (L - (i + 2)) _ (Fin.last _)]
    exact congrArg p (Fin.ext (by simp; omega))
  · have hsuf : ((walkWord (P.lbl r) p).drop (i + 2)).take (L - (i + 2)) =
        (walkWord (P.lbl r) p).drop (i + 2) :=
      List.take_of_length_le (by rw [List.length_drop, walkWord_length])
    rw [walkWord_walkAppend (P.lbl r) p₁ p₂ hm,
      show walkWord (P.lbl r) p₁ = ((walkWord (P.lbl r) p).drop 0).take i from
        walkWord_walkSub (P.lbl r) p 0 i (by omega),
      show walkWord (P.lbl r) p₂ = ((walkWord (P.lbl r) p).drop (i + 2)).take (L - (i + 2)) from
        walkWord_walkSub (P.lbl r) p (i + 2) (L - (i + 2)) (by omega),
      List.drop_zero, hsuf]
    refine evalWord_take_drop_cancel (i := i) (by rw [walkWord_length]; omega) ?_
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have h1 := hp ⟨i, by omega⟩
    have hflip := P.lbl_symm r _ _ h1
    have hidx : (⟨i + 1, by omega⟩ : Fin L).succ = ⟨i + 2, by omega⟩ := Fin.ext (by simp)
    have hidx2 : (⟨i + 1, by omega⟩ : Fin L).castSucc = (⟨i, by omega⟩ : Fin L).succ :=
      Fin.ext (by simp)
    rw [hidx, hidx2, ← hbt]; exact hflip

/-- Helper: given a pure exterior arc of `f` matching a contiguous subinterval `[c, c + ℓ)` of
`[0, L₁)` along `D.boundaryWord = walkWord p₁ ++ invWord w₂`, either
`K * ℓ < P.girth (D.rel f hf)` or there exists `d₀ ∈ f` opposite to index `c` deck-matched to
edge `c` of `p₁`. -/
private lemma ext_subinterval_small_or_match {P : GraphicalPresentation S}
    (D : ThetaDiagram P) (hred : D.IsReduced) {r : P.Rel} {L₁ : ℕ}
    (p₁ : Fin (L₁ + 1) → P.V r) (hp₁ : IsGraphWalk (P.adj r) p₁)
    (hp₁_r : IsReducedWalk p₁)
    {w₂ : List (S × Bool)} (hbd : D.boundaryWord = walkWord (P.lbl r) p₁ ++ invWord w₂)
    (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (A : PureArc D f hf)
    (s : ℕ) (hs_dart : ∀ k : ℕ, k < A.len →
      (D.M.φ ^ ((s + k) % D.boundaryWord.length)) D.dStart =
        D.M.α ((D.M.φ ^ (A.len - 1 - k)) A.start))
    (k₀ ℓ c : ℕ) (hℓ : 1 ≤ ℓ) (hk₀ : k₀ + ℓ ≤ A.len) (hc : c + ℓ ≤ L₁)
    (hmatch_idx : ∀ j : ℕ, j < ℓ → (s + (k₀ + j)) % D.boundaryWord.length = c + j) :
    P.smallCancFactor * ℓ < P.girth (D.rel f hf) ∨
    ∃ (d₀ : D.M.Dart) (hd₀ : faceOf D.M d₀ = f) (hr : D.rel f hf = r)
      (τ : P.Deck (D.rel f hf)),
      D.M.α d₀ = (D.M.φ ^ c) D.dStart ∧
      hr ▸ p₁ ⟨c, by omega⟩ = P.act (D.rel f hf) τ (D.vMap f hf (D.M.φ d₀)
        ((faceOf_φ D.M d₀).trans hd₀)) := by
  let aSub := (D.M.φ ^ (A.len - (k₀ + ℓ))) A.start
  have haSub : faceOf D.M aSub = f := (faceOf_pow_φ D.M _ _).trans A.start_mem
  let q₁ := walkRev (D.faceWalk f hf aSub haSub ℓ)
  let q₂ := walkSub p₁ c ℓ hc
  have hq₁_w : IsGraphWalk (P.adj (D.rel f hf)) q₁ :=
    isGraphWalk_walkRev (P.symm _) (D.isGraphWalk_faceWalk f hf aSub haSub ℓ)
  have hq₁_r : IsReducedWalk q₁ := by
    rw [isReducedWalk_def]; intro i hi heq
    have hrf := D.isReducedWalk_faceWalk hred.1 f hf aSub haSub ℓ
    rw [isReducedWalk_def] at hrf
    rw [show q₁ ⟨i, by omega⟩ = D.faceWalk f hf aSub haSub ℓ ⟨ℓ - i, by omega⟩ from
        walkRev_apply _ ⟨i, by omega⟩,
      show q₁ ⟨i + 2, by omega⟩ = D.faceWalk f hf aSub haSub ℓ ⟨ℓ - (i + 2), by omega⟩ from
        walkRev_apply _ ⟨i + 2, by omega⟩] at heq
    apply hrf (ℓ - (i + 2)) (by omega)
    convert heq.symm using 2; ext; simp; omega
  have hq₂_w : IsGraphWalk (P.adj r) q₂ := isGraphWalk_walkSub hp₁ c ℓ hc
  have hq₂_r : IsReducedWalk q₂ := isReducedWalk_walkSub hp₁_r c ℓ hc
  have hword : walkWord (P.lbl (D.rel f hf)) q₁ = walkWord (P.lbl r) q₂ := by
    have hrev := walkWord_walkRev (P.lbl_symm (D.rel f hf))
      (D.isGraphWalk_faceWalk f hf aSub haSub ℓ)
    have hfw := D.walkWord_faceWalk f hf aSub haSub ℓ
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj' : j < ℓ := by simpa using hj
    have h1 : (walkWord (P.lbl (D.rel f hf)) q₁)[j]'hj =
        flipLetter (D.lbl ((D.M.φ ^ (A.len - 1 - (k₀ + j))) A.start)) := by
      have hq1_eq : walkWord (P.lbl (D.rel f hf)) q₁ =
          invWord ((List.finRange ℓ).map fun i ↦ D.lbl ((D.M.φ ^ i.val) aSub)) := by
        dsimp only [q₁]; rw [hrev, hfw]
      simp only [hq1_eq, invWord_def, List.getElem_reverse, List.getElem_map,
        List.getElem_finRange, List.length_map, List.length_finRange, Fin.cast_mk, aSub]
      rw [← Equiv.Perm.mul_apply, ← pow_add,
        show ℓ - 1 - j + (A.len - (k₀ + ℓ)) = A.len - 1 - (k₀ + j) by omega]
    have h2 : (walkWord (P.lbl r) q₂)[j]'(by simp; omega) =
        D.boundaryWord[c + j]'(by rw [hbd]; simp; omega) := by
      have hbw_get : D.boundaryWord[c + j]'(by rw [hbd]; simp; omega) =
          (walkWord (P.lbl r) p₁)[c + j]'(by simp; omega) := by
        simp only [hbd, List.getElem_append_left (show c + j < (walkWord (P.lbl r) p₁).length
          by simp; omega)]
      have hq2_eq : walkWord (P.lbl r) q₂ = ((walkWord (P.lbl r) p₁).drop c).take ℓ :=
        walkWord_walkSub (P.lbl r) p₁ c ℓ hc
      rw [hbw_get]; simp only [hq2_eq, List.getElem_take, List.getElem_drop]
    rw [h1, h2, D.boundaryWord_getElem (by rw [hbd]; simp; omega), ← hmatch_idx j hj',
      hs_dart (k₀ + j) (by omega), D.lbl_α]
  rcases P.smallCanc (D.rel f hf) r ℓ q₁ q₂ hq₁_w hq₂_w hq₁_r hq₂_r hword with
    ⟨hr, τ, hmatch⟩ | hlt
  · right
    let d₀ := (D.M.φ ^ (A.len - 1 - k₀)) A.start
    have hd₀ : faceOf D.M d₀ = f := (faceOf_pow_φ D.M _ _).trans A.start_mem
    have hαd₀ : D.M.α d₀ = (D.M.φ ^ c) D.dStart := by
      have h0 := hs_dart k₀ (by omega)
      have hm0 := hmatch_idx 0 (by omega)
      rw [add_zero] at hm0; rw [hm0] at h0; exact h0.symm
    have hq₁0 : q₁ 0 = D.vMap f hf (D.M.φ d₀) ((faceOf_φ D.M d₀).trans hd₀) := by
      rw [show q₁ 0 = D.faceWalk f hf aSub haSub ℓ ⟨ℓ - 0, by omega⟩ from walkRev_apply _ 0]
      change D.vMap f hf ((D.M.φ ^ ℓ) aSub) _ = _
      have hcongr : ∀ {x y : D.M.Dart} (_hxy : x = y) (hx : faceOf D.M x = f)
          (hy : faceOf D.M y = f), D.vMap f hf x hx = D.vMap f hf y hy :=
        fun hxy _ _ ↦ by cases hxy; rfl
      exact hcongr (by
        dsimp only [aSub, d₀]
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_succ',
          show ℓ + (A.len - (k₀ + ℓ)) = A.len - 1 - k₀ + 1 by omega]) _ _
    have hq₂0 : q₂ 0 = p₁ ⟨c, by omega⟩ := by
      rw [show q₂ 0 = p₁ ⟨c + 0, by omega⟩ from walkSub_apply p₁ c ℓ hc 0]
      exact congrArg p₁ (Fin.ext (by simp))
    rw [hq₁0, hq₂0] at hmatch
    exact ⟨d₀, hd₀, hr, τ, hαd₀, hmatch⟩
  · exact Or.inl (lt_of_lt_of_le hlt (min_le_left _ _))

/-- Core double-induction for `relator_geodesic_convex`: if `D` has at most `n` interior faces and
`evalWord D.boundaryWord` is conjugate to `evalWord (walkWord p₁ ++ invWord w₂)` with `w₂` a
Cayley geodesic, then `w₂` lifts to a walk in `P.V r` from `p₁ 0` to `p₁ (Fin.last L₁)`. -/
private lemma relator_geodesic_convex_aux (P : GraphicalPresentation S)
    (hK : 12 ≤ P.smallCancFactor) {r : P.Rel} :
    ∀ (n : ℕ) (L₁ : ℕ) (p₁ : Fin (L₁ + 1) → P.V r)
      (_hp₁ : IsGraphWalk (P.adj r) p₁)
      (w₂ : List (S × Bool)) (_hw₂ : P.IsGeodesicWord w₂)
      (D : ThetaDiagram P) (_hF : D.numInteriorFaces ≤ n)
      (_hconj : ∃ g : FreeGroup S,
        evalWord D.boundaryWord = g * evalWord (walkWord (P.lbl r) p₁ ++ invWord w₂) * g⁻¹),
      ∃ q : Fin (w₂.length + 1) → P.V r,
        IsGraphWalk (P.adj r) q ∧ q 0 = p₁ 0 ∧
        q (Fin.last w₂.length) = p₁ (Fin.last L₁) ∧
        walkWord (P.lbl r) q = w₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    have hinner : ∀ (M : ℕ) (L₁ : ℕ) (p₁ : Fin (L₁ + 1) → P.V r)
        (_hp₁ : IsGraphWalk (P.adj r) p₁) (w₂ : List (S × Bool))
        (_hw₂ : P.IsGeodesicWord w₂) (_hsum : L₁ + w₂.length = M)
        (D : ThetaDiagram P) (_hF : D.numInteriorFaces ≤ n)
        (_hconj : ∃ g : FreeGroup S, evalWord D.boundaryWord =
          g * evalWord (walkWord (P.lbl r) p₁ ++ invWord w₂) * g⁻¹),
        ∃ q : Fin (w₂.length + 1) → P.V r,
          IsGraphWalk (P.adj r) q ∧ q 0 = p₁ 0 ∧
          q (Fin.last w₂.length) = p₁ (Fin.last L₁) ∧
          walkWord (P.lbl r) q = w₂ := by
      intro M; induction M using Nat.strong_induction_on with
      | ind M ihM =>
        intro L₁ p₁ hp₁ w₂ hw₂ hsum D hF hconj
        set w₁ := walkWord (P.lbl r) p₁
        set w := w₁ ++ invWord w₂
        by_cases hred1 : IsReducedWalk p₁
        · have hw₁_red : IsReducedWord w₁ := (P.isReducedWalk_iff_isReducedWord hp₁).mp hred1
          have hw₂_red : IsReducedWord (invWord w₂) := hw₂.invWord.isReducedWord
          by_cases hwnil : w = []
          · have hL₁0 : L₁ = 0 := by
              have := congrArg List.length hwnil; simp [w, w₁] at this; omega
            have hw₂0 : w₂ = [] := by
              have hlen0 : L₁ + w₂.length = 0 := by
                have := congrArg List.length hwnil
                rw [show w = w₁ ++ invWord w₂ from rfl, List.length_append, walkWord_length,
                  invWord_length, List.length_nil] at this
                exact this
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hL₁0; subst hw₂0
            exact ⟨fun _ ↦ p₁ 0, fun i ↦ Fin.elim0 i, rfl, rfl, by simp [walkWord_def]⟩
          · -- Check seam cancellations at `v` (end) and `u` (start) of `p₁` / `w₂`.
            by_cases hseamV : ∃ (h1 : 0 < L₁) (h2 : 0 < w₂.length),
                w₁[L₁ - 1]'(by simp [w₁]; omega) = w₂[w₂.length - 1]'(by omega)
            · rcases hseamV with ⟨h1, h2, hlast_eq⟩
              let p₁' := walkSub p₁ 0 (L₁ - 1) (by omega)
              let w₂' := w₂.take (w₂.length - 1)
              have hw₁'_eq : walkWord (P.lbl r) p₁' = w₁.take (L₁ - 1) := by
                rw [show walkWord (P.lbl r) p₁' = (w₁.drop 0).take (L₁ - 1) from
                  walkWord_walkSub (P.lbl r) p₁ 0 (L₁ - 1) (by omega), List.drop_zero]
              have hw₁_sp : w₁ =
                  w₁.take (L₁ - 1) ++ [w₁[L₁ - 1]'(by simp [w₁]; omega)] := by
                refine List.ext_getElem (by simp [w₁]; omega) fun k hk _ ↦ ?_
                by_cases hk1 : k < L₁ - 1
                · rw [List.getElem_append_left (by simp [w₁]; omega), List.getElem_take]
                · have hk2 : k = L₁ - 1 := by simp [w₁] at hk; omega
                  subst hk2; simp [w₁]
              have hw₂_sp : w₂ = w₂' ++ [w₂[w₂.length - 1]'(by omega)] := by
                refine List.ext_getElem (by simp [w₂']; omega) fun k hk _ ↦ ?_
                by_cases hk1 : k < w₂.length - 1
                · rw [List.getElem_append_left (by simp [w₂']; omega)]; simp [w₂']
                · have hk2 : k = w₂.length - 1 := by omega
                  subst hk2; simp [w₂']
              have hev_eq : evalWord (walkWord (P.lbl r) p₁' ++ invWord w₂') = evalWord w := by
                rw [hw₁'_eq]
                conv_rhs => rw [show w = w₁ ++ invWord w₂ from rfl, hw₁_sp, hw₂_sp]
                simp only [invWord_def, List.map_append, List.map_singleton, List.reverse_append,
                  List.reverse_singleton, evalWord_append, evalWord_singleton,
                  evalLetter_flipLetter, ← hlast_eq]
                group
              have hw₂'_geo : P.IsGeodesicWord w₂' := by
                have heq : w₂' = (w₂.drop 0).take (w₂.length - 1) := by simp [w₂']
                rw [heq]; exact hw₂.subword 0 (w₂.length - 1)
              obtain ⟨q', hq'w, hq'0, hq'L, hq'wd⟩ := ihM (L₁ - 1 + w₂'.length)
                (by simp [w₂']; omega) (L₁ - 1) p₁'
                (isGraphWalk_walkSub hp₁ 0 (L₁ - 1) (by omega))
                w₂' hw₂'_geo rfl D hF (by rwa [hev_eq])
              let edge : Fin 2 → P.V r :=
                fun i ↦ if i.val = 0 then p₁ ⟨L₁ - 1, by omega⟩ else p₁ (Fin.last L₁)
              have hedge : IsGraphWalk (P.adj r) edge := fun i ↦ by
                have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
                have hstep := hp₁ ⟨L₁ - 1, by omega⟩
                have ha : (⟨L₁ - 1, by omega⟩ : Fin L₁).castSucc = ⟨L₁ - 1, by omega⟩ :=
                  Fin.ext (by simp)
                have hb : (⟨L₁ - 1, by omega⟩ : Fin L₁).succ = Fin.last L₁ :=
                  Fin.ext (by simp [Fin.last]; omega)
                rw [ha, hb] at hstep; exact hstep
              have hm_end : q' (Fin.last w₂'.length) = edge 0 := by
                rw [hq'L, show p₁' (Fin.last (L₁ - 1)) = p₁ ⟨0 + (L₁ - 1), by omega⟩ from
                  walkSub_apply p₁ 0 (L₁ - 1) _ (Fin.last _)]
                exact congrArg p₁ (Fin.ext (by simp))
              let qRaw := walkAppend q' edge
              have hlen_q : w₂'.length + 1 = w₂.length := by simp [w₂']; omega
              let q : Fin (w₂.length + 1) → P.V r := fun i ↦ qRaw ⟨i.val, by omega⟩
              refine ⟨q, fun i ↦ isGraphWalk_walkAppend hq'w hedge hm_end ⟨i.val, by omega⟩,
                ?_, ?_, ?_⟩
              · change qRaw 0 = p₁ 0
                rw [show qRaw 0 = q' 0 from walkAppend_zero q' edge, hq'0,
                  show p₁' 0 = p₁ ⟨0 + 0, by omega⟩ from walkSub_apply p₁ 0 (L₁ - 1) _ 0]
                exact congrArg p₁ (Fin.ext (by simp))
              · change qRaw ⟨w₂.length, by omega⟩ = p₁ (Fin.last L₁)
                have hlast : (⟨w₂.length, by omega⟩ : Fin (w₂'.length + 1 + 1)) =
                    Fin.last (w₂'.length + 1) := Fin.ext (by simp; omega)
                rw [hlast, show qRaw (Fin.last _) = edge (Fin.last 1) from
                  walkAppend_last q' edge hm_end]
                rfl
              · have hwRaw : walkWord (P.lbl r) q = walkWord (P.lbl r) qRaw :=
                  List.ext_getElem (by simp; omega) fun i hi _ ↦ by simp [walkWord_def, q]
                rw [hwRaw, walkWord_walkAppend (P.lbl r) q' edge hm_end, hq'wd]
                conv_rhs => rw [hw₂_sp]
                congr 1
                rw [walkWord_def, List.finRange_succ, List.finRange_zero]
                simp only [List.map_cons, List.map_nil, edge,
                  Fin.val_castSucc, Fin.val_succ, Fin.val_zero, ↓reduceIte, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false, ← hlast_eq]
                simp only [w₁, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                congr 1; congr 1
                exact congrArg p₁ (Fin.ext (by simp [Fin.last]; omega))
            · by_cases hseamU : ∃ (h1 : 0 < L₁) (h2 : 0 < w₂.length),
                  w₁[0]'(by simp [w₁]; omega) = w₂[0]'h2
              · rcases hseamU with ⟨h1, h2, hfirst_eq⟩
                let p₁' := walkSub p₁ 1 (L₁ - 1) (by omega)
                let w₂' := w₂.drop 1
                have hw₁'_eq : walkWord (P.lbl r) p₁' = w₁.drop 1 := by
                  rw [show walkWord (P.lbl r) p₁' = (w₁.drop 1).take (L₁ - 1) from
                    walkWord_walkSub (P.lbl r) p₁ 1 (L₁ - 1) (by omega),
                    List.take_of_length_le (by rw [List.length_drop, walkWord_length])]
                have hw₁_sp : w₁ = [w₁[0]'(by simp [w₁]; omega)] ++ w₁.drop 1 := by
                  refine List.ext_getElem (by simp [w₁]; omega) fun k hk _ ↦ ?_
                  rcases k with _ | k <;> simp
                have hw₂_sp : w₂ = [w₂[0]'h2] ++ w₂' := by
                  refine List.ext_getElem (by simp [w₂']; omega) fun k hk _ ↦ ?_
                  rcases k with _ | k <;> simp [w₂']
                have hconj' : ∃ g' : FreeGroup S, evalWord D.boundaryWord =
                    g' * evalWord (walkWord (P.lbl r) p₁' ++ invWord w₂') * g'⁻¹ := by
                  rcases hconj with ⟨g, hg⟩
                  refine ⟨g * evalLetter (w₁[0]'(by simp [w₁]; omega)), ?_⟩
                  rw [hg, hw₁'_eq]
                  conv_lhs => rw [show w = w₁ ++ invWord w₂ from rfl, hw₁_sp, hw₂_sp]
                  simp only [invWord_def, List.map_append, List.map_singleton, List.reverse_append,
                    List.reverse_singleton, evalWord_append, evalWord_singleton,
                    evalLetter_flipLetter, ← hfirst_eq]
                  group
                have hw₂'_geo : P.IsGeodesicWord w₂' := by
                  have heq : w₂' = (w₂.drop 1).take (w₂.length - 1) := by simp [w₂']
                  rw [heq]; exact hw₂.subword 1 (w₂.length - 1)
                obtain ⟨q', hq'w, hq'0, hq'L, hq'wd⟩ := ihM (L₁ - 1 + w₂'.length)
                  (by simp [w₂']; omega) (L₁ - 1) p₁'
                  (isGraphWalk_walkSub hp₁ 1 (L₁ - 1) (by omega))
                  w₂' hw₂'_geo rfl D hF hconj'
                let edge : Fin 2 → P.V r :=
                  fun i ↦ if i.val = 0 then p₁ 0 else p₁ ⟨1, by omega⟩
                have hedge : IsGraphWalk (P.adj r) edge := fun i ↦ by
                  have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
                  have hstep := hp₁ ⟨0, h1⟩
                  have ha : (⟨0, h1⟩ : Fin L₁).castSucc = 0 := Fin.ext (by simp)
                  have hb : (⟨0, h1⟩ : Fin L₁).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
                  rw [ha, hb] at hstep; exact hstep
                have hm_start : edge (Fin.last 1) = q' 0 := by
                  rw [hq'0, show p₁' 0 = p₁ ⟨1 + 0, by omega⟩ from walkSub_apply p₁ 1 (L₁ - 1) _ 0]
                  rfl
                let qRaw := walkAppend edge q'
                have hlen_q : 1 + w₂'.length = w₂.length := by simp [w₂']; omega
                let q : Fin (w₂.length + 1) → P.V r := fun i ↦ qRaw ⟨i.val, by omega⟩
                refine ⟨q, fun i ↦ isGraphWalk_walkAppend hedge hq'w hm_start ⟨i.val, by omega⟩,
                  ?_, ?_, ?_⟩
                · change qRaw 0 = p₁ 0
                  rw [show qRaw 0 = edge 0 from walkAppend_zero edge q']; rfl
                · change qRaw ⟨w₂.length, by omega⟩ = p₁ (Fin.last L₁)
                  have hlast : (⟨w₂.length, by omega⟩ : Fin (1 + w₂'.length + 1)) =
                      Fin.last (1 + w₂'.length) := Fin.ext (by simp; omega)
                  rw [hlast, show qRaw (Fin.last _) = q' (Fin.last _) from
                      walkAppend_last edge q' hm_start,
                    hq'L, show p₁' (Fin.last _) = p₁ ⟨1 + (L₁ - 1), by omega⟩ from
                      walkSub_apply p₁ 1 (L₁ - 1) _ (Fin.last _)]
                  exact congrArg p₁ (Fin.ext (by simp; omega))
                · have hwRaw : walkWord (P.lbl r) q = walkWord (P.lbl r) qRaw :=
                    List.ext_getElem (by simp; omega) fun i hi _ ↦ by simp [walkWord_def, q]
                  rw [hwRaw, walkWord_walkAppend (P.lbl r) edge q' hm_start, hq'wd]
                  conv_rhs => rw [hw₂_sp]
                  congr 1
                  rw [walkWord_def, List.finRange_succ, List.finRange_zero]
                  simp only [List.map_cons, List.map_nil, edge,
                    Fin.val_castSucc, Fin.val_succ, Fin.val_zero, ↓reduceIte, Nat.add_eq_zero_iff,
                    one_ne_zero, and_false, ← hfirst_eq]
                  simp only [w₁, walkWord_def, List.getElem_map,
                    List.getElem_finRange, Fin.cast_mk]
                  rfl
              · by_cases hwrap0 : ∃ (h1 : 0 < L₁) (_hw2 : w₂ = []),
                    w₁[L₁ - 1]'(by simp [w₁]; omega) =
                      flipLetter (w₁[0]'(by simp [w₁]; omega))
                · -- `w₂ = []` and `w₁` wraps (`w₁.getLast = flipLetter w₁[0]`): strip both ends!
                  rcases hwrap0 with ⟨h1, rfl, hfl⟩
                  have hL1_ge2 : 2 ≤ L₁ := by
                    by_contra hlt
                    have hL1_1 : L₁ = 1 := by omega
                    have h := hfl; simp only [hL1_1, Nat.sub_self] at h
                    exact flipLetter_ne _ h.symm
                  let p₁' := walkSub p₁ 1 (L₁ - 2) (by omega)
                  have hw₁'_eq : walkWord (P.lbl r) p₁' = (w₁.drop 1).take (L₁ - 2) :=
                    walkWord_walkSub (P.lbl r) p₁ 1 (L₁ - 2) (by omega)
                  have hw₁_sp : w₁ = [w₁[0]'(by simp [w₁]; omega)] ++
                      walkWord (P.lbl r) p₁' ++ [flipLetter (w₁[0]'(by simp [w₁]; omega))] := by
                    refine List.ext_getElem (by simp [w₁]; omega) fun k hk _ ↦ ?_
                    by_cases hk0 : k = 0
                    · subst hk0; simp
                    · by_cases hkL : k < L₁ - 1
                      · have hlt1 : k < ([w₁[0]'(by simp [w₁]; omega)] ++
                            walkWord (P.lbl r) p₁').length := by simp; omega
                        rw [List.getElem_append_left hlt1,
                          List.getElem_append_right (by simp; omega)]
                        simp only [hw₁'_eq, List.length_singleton, List.getElem_take,
                          List.getElem_drop]
                        congr 1; omega
                      · have hk_eq : k = L₁ - 1 := by simp [w₁] at hk; omega
                        subst hk_eq
                        rw [List.getElem_append_right (by simp; omega)]
                        simp only [List.length_append, List.length_singleton, walkWord_length,
                          show L₁ - 1 - (1 + (L₁ - 2)) = 0 by omega, List.getElem_singleton]
                        exact hfl
                  have hconj' : ∃ g' : FreeGroup S, evalWord D.boundaryWord =
                      g' * evalWord (walkWord (P.lbl r) p₁' ++ invWord []) * g'⁻¹ := by
                    rcases hconj with ⟨g, hg⟩
                    refine ⟨g * evalLetter (w₁[0]'(by simp [w₁]; omega)), ?_⟩
                    rw [hg, show w = w₁ ++ invWord [] from rfl,
                      show invWord ([] : List (S × Bool)) = [] by simp [invWord_def],
                      List.append_nil, List.append_nil]
                    conv_lhs => rw [hw₁_sp]
                    simp only [evalWord_append, evalWord_singleton, evalLetter_flipLetter]
                    group
                  obtain ⟨q', _, hq'0, hq'L, _⟩ := ihM (L₁ - 2 + 0) (by omega) (L₁ - 2) p₁'
                    (isGraphWalk_walkSub hp₁ 1 (L₁ - 2) (by omega)) []
                    (P.isGeodesicWord_nil) rfl D hF hconj'
                  have hmid_eq : p₁ ⟨1, by omega⟩ = p₁ ⟨L₁ - 1, by omega⟩ := by
                    have h0 : q' 0 = q' (Fin.last 0) := rfl
                    have h1' : p₁' 0 = p₁ ⟨1, by omega⟩ :=
                      walkSub_apply p₁ 1 (L₁ - 2) _ 0
                    have h2' : p₁' (Fin.last (L₁ - 2)) = p₁ ⟨L₁ - 1, by omega⟩ := by
                      rw [show p₁' (Fin.last (L₁ - 2)) = p₁ ⟨1 + (L₁ - 2), by omega⟩ from
                        walkSub_apply p₁ 1 (L₁ - 2) _ (Fin.last _)]
                      exact congrArg p₁ (Fin.ext (by simp; omega))
                    exact h1'.symm.trans (hq'0.symm.trans (h0.trans (hq'L.trans h2')))
                  have hadj1 : P.adj r (p₁ ⟨1, by omega⟩) (p₁ 0) :=
                    P.symm r _ _ (hp₁ ⟨0, by omega⟩)
                  have hadj2 : P.adj r (p₁ ⟨1, by omega⟩) (p₁ (Fin.last L₁)) := by
                    rw [hmid_eq]
                    have hstep := hp₁ ⟨L₁ - 1, by omega⟩
                    have ha : (⟨L₁ - 1, by omega⟩ : Fin L₁).castSucc = ⟨L₁ - 1, by omega⟩ :=
                      Fin.ext (by simp)
                    have hb : (⟨L₁ - 1, by omega⟩ : Fin L₁).succ = Fin.last L₁ :=
                      Fin.ext (by simp [Fin.last]; omega)
                    rw [ha, hb] at hstep; exact hstep
                  have hlbl1 : P.lbl r (p₁ ⟨1, by omega⟩) (p₁ 0) =
                      flipLetter (w₁[0]'(by simp [w₁]; omega)) := by
                    have h := P.lbl_symm r _ _ (hp₁ ⟨0, by omega⟩)
                    have ha : (⟨0, by omega⟩ : Fin L₁).castSucc = 0 := Fin.ext (by simp)
                    have hb : (⟨0, by omega⟩ : Fin L₁).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
                    rw [ha, hb] at h; rw [h]; congr 1
                    simp only [w₁, walkWord_def, List.getElem_map, List.getElem_finRange,
                      Fin.cast_mk]
                    rfl
                  have hlbl2 : P.lbl r (p₁ ⟨1, by omega⟩) (p₁ (Fin.last L₁)) =
                      flipLetter (w₁[0]'(by simp [w₁]; omega)) := by
                    rw [← hfl, hmid_eq]
                    simp only [w₁, walkWord_def, List.getElem_map,
                      List.getElem_finRange, Fin.cast_mk]
                    congr 1
                    exact congrArg p₁ (Fin.ext (by simp [Fin.last]; omega))
                  have huv : p₁ 0 = p₁ (Fin.last L₁) :=
                    P.folded r _ _ _ hadj1 hadj2 (hlbl1.trans hlbl2.symm)
                  exact ⟨fun _ ↦ p₁ 0, fun i ↦ Fin.elim0 i, rfl, huv, by simp [walkWord_def]⟩
                · -- Now `w = w₁ ++ invWord w₂` is cyclically reduced!
                  have hw_cr : IsCyclicallyReducedWord w := by
                    have hw1_len : w₁.length = L₁ := walkWord_length _ _
                    have hw2_len : (invWord w₂).length = w₂.length := invWord_length _
                    have hw_len : w.length = L₁ + w₂.length := by
                      rw [show w = w₁ ++ invWord w₂ from rfl, List.length_append, hw1_len, hw2_len]
                    constructor
                    · rw [isReducedWord_def]; intro i hi
                      by_cases h1 : i + 1 < L₁
                      · simp only [w, List.getElem_append_left (show i < w₁.length by omega),
                          List.getElem_append_left (show i + 1 < w₁.length by omega)]
                        exact hw₁_red i (by omega)
                      · by_cases h2 : i + 1 = L₁
                        · have hL1 : 0 < L₁ := by omega
                          have hL2 : 0 < w₂.length := by omega
                          simp only [w, List.getElem_append_left (show i < w₁.length by omega),
                            List.getElem_append_right (show w₁.length ≤ i + 1 by omega),
                            invWord_def, List.getElem_reverse, List.getElem_map, List.length_map]
                          intro hflip
                          have hfl2 : w₁[L₁ - 1]'(by omega) = w₂[w₂.length - 1]'(by omega) := by
                            have := congrArg flipLetter hflip
                            simp only [flipLetter_flipLetter] at this
                            convert this.symm using 1
                            · congr 1; omega
                            · congr 1; omega
                          exact hseamV ⟨hL1, hL2, hfl2⟩
                        · simp only [w, List.getElem_append_right (show w₁.length ≤ i by omega),
                            List.getElem_append_right (show w₁.length ≤ i + 1 by omega)]
                          have hstep := hw₂_red (i - L₁) (by omega)
                          have he1 : (invWord w₂)[i + 1 - w₁.length]'(by omega) =
                              (invWord w₂)[i - L₁ + 1]'(by omega) := by congr 1; omega
                          have he2 : (invWord w₂)[i - w₁.length]'(by omega) =
                              (invWord w₂)[i - L₁]'(by omega) := by congr 1; omega
                          rw [he1, he2]; exact hstep
                    · intro hw_pos
                      by_cases hL1 : 0 < L₁
                      · by_cases hL2 : 0 < w₂.length
                        · intro hflip
                          have h0 : w[0]'hw_pos = w₁[0]'(by omega) :=
                            List.getElem_append_left (show 0 < w₁.length by omega)
                          have hlast : w[w.length - 1]'(by omega) =
                              flipLetter (w₂[0]'hL2) := by
                            have hsub : w[w.length - 1]'(by omega) =
                                (invWord w₂)[w.length - 1 - w₁.length]'(by omega) :=
                              List.getElem_append_right (by omega)
                            rw [hsub]; simp only [invWord_def, List.getElem_reverse,
                              List.getElem_map, List.length_map]
                            congr 1; congr 1; omega
                          rw [h0, hlast, flipLetter_flipLetter] at hflip
                          exact hseamU ⟨hL1, hL2, hflip⟩
                        · have hw20 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
                          subst hw20
                          have hweq : w = w₁ := by
                            simp only [w, show invWord ([] : List (S × Bool)) = [] by
                              simp [invWord_def], List.append_nil]
                          intro hfl
                          have hfl' : w₁[0]'(by omega) = flipLetter (w₁[L₁ - 1]'(by omega)) := by
                            convert hfl using 1
                            · simp only [hweq]
                            · congr 1; simp only [hweq]; congr 1; omega
                          exact hwrap0 ⟨hL1, rfl, by
                            have := congrArg flipLetter hfl'
                            simpa [flipLetter_flipLetter] using this.symm⟩
                      · have hL10 : L₁ = 0 := by omega
                        have hL2 : 0 < w₂.length := by omega
                        have hweq : w = invWord w₂ := by
                          have : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
                          simp [w, this]
                        exfalso
                        have hnil_ev : P.evalGroup (invWord w₂) = 1 := by
                          rcases hconj with ⟨g, hg⟩
                          have hD1 : P.evalGroup D.boundaryWord = 1 := by
                            obtain ⟨ψ, hψ⟩ := exists_vertex_eval D
                            have h1 := potential_pow_φ D.M D.lbl ψ hψ D.dStart
                              (cycleLen D.M.φ D.dStart)
                            rw [pow_cycleLen D.M.φ D.dStart] at h1
                            exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
                          have h1 : P.mkQuot (evalWord D.boundaryWord) = 1 := hD1
                          rw [hg, map_mul, map_mul, map_inv, hweq] at h1
                          have := congrArg (fun x ↦ (P.mkQuot g)⁻¹ * x * P.mkQuot g) h1
                          simpa [GraphicalPresentation.evalGroup_def, mul_assoc] using this
                        have hle0 := hw₂.invWord [] (by simpa using hnil_ev.symm)
                        rw [invWord_length, List.length_nil] at hle0; omega
                  obtain ⟨D', hbd', hred', hns', hF'⟩ :=
                    exists_reduced_spurFree_of_isConj D hwnil hw_cr hconj
                  obtain ⟨f, hf, m, arcs, E, hm1, hm5, hsumF, hinj, hcov, hEmem, hE_pos, _, _⟩ :=
                    greendlinger_exterior_arcs D' hred' hns' (by omega)
                  classical
                  let I : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦
                    faceOf D'.M (D'.M.α (arcs t).start) ≠ D'.fExt
                  have hEI_disj : Disjoint E I :=
                    Finset.disjoint_left.mpr fun t htE htI ↦
                      (Finset.mem_filter.mp htI).2 ((hEmem t).mp htE)
                  have hEI_union : E ∪ I = Finset.univ := by
                    ext t; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                      true_and, hEmem]
                    by_cases h : faceOf D'.M (D'.M.α (arcs t).start) = D'.fExt <;> simp [h]
                  have hcard_EI : E.card + I.card = m := by
                    rw [← Finset.card_union_of_disjoint hEI_disj, hEI_union, Finset.card_univ,
                      Fintype.card_fin]
                  have hgirth : P.girth (D'.rel f hf) ≤ D'.faceLen f :=
                    D'.girth_le_faceLen hred'.1 f hf
                  have hI_bound : P.smallCancFactor * ∑ t ∈ I, (arcs t).len ≤
                      I.card * D'.faceLen f := by
                    rw [Finset.mul_sum]
                    calc ∑ t ∈ I, P.smallCancFactor * (arcs t).len
                        ≤ ∑ _t ∈ I, D'.faceLen f := Finset.sum_le_sum fun t ht ↦
                          le_of_lt (lt_of_lt_of_le ((arcs t).int_small
                            (Finset.mem_filter.mp ht).2) hgirth)
                      _ = I.card * D'.faceLen f := by rw [Finset.sum_const, smul_eq_mul]
                  have hN_eq : D'.boundaryWord.length = L₁ + w₂.length := by
                    rw [hbd']; simp [w, w₁]
                  have hgeo_B : P.IsGeodesicWord ((D'.boundaryWord.drop L₁).take w₂.length) := by
                    have heq : (D'.boundaryWord.drop L₁).take w₂.length = invWord w₂ := by
                      rw [hbd']; simp [w, w₁]
                    rw [heq]; exact hw₂.invWord
                  have hSB_le :=
                    card_face_darts_on_geodesic_le D' f L₁ w₂.length (by omega) hgeo_B
                  let SB : Finset D'.M.Dart := Finset.univ.filter fun d : D'.M.Dart ↦
                    faceOf D'.M d = f ∧ ∃ j : ℕ, j < w₂.length ∧
                      D'.M.α d = (D'.M.φ ^ (L₁ + j)) D'.dStart
                  have hwalk_ext : ∀ t : Fin m, t ∈ E →
                      ∃ s : ℕ, s < D'.boundaryWord.length ∧
                        ∀ k : ℕ, k < (arcs t).len →
                          (D'.M.φ ^ ((s + k) % D'.boundaryWord.length)) D'.dStart =
                            D'.M.α ((D'.M.φ ^ ((arcs t).len - 1 - k)) (arcs t).start) :=
                    fun t ht ↦ by
                      obtain ⟨s, _, hs, _, _, hd, _⟩ :=
                        pureArc_ext_cyclic_walk D' hred' f hf (arcs t) ((hEmem t).mp ht)
                      exact ⟨s, hs, hd⟩
                  have hex_match : ∃ (d₀ : D'.M.Dart) (hd₀ : faceOf D'.M d₀ = f) (c : ℕ)
                      (hc : c < L₁) (hr : D'.rel f hf = r) (τ : P.Deck (D'.rel f hf)),
                      D'.M.α d₀ = (D'.M.φ ^ c) D'.dStart ∧
                      hr ▸ p₁ ⟨c, by omega⟩ = P.act (D'.rel f hf) τ
                        (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)) := by
                    by_contra hno_match; push Not at hno_match
                    set N' := D'.boundaryWord.length
                    have hN'_pos : 0 < N' := by
                      rw [show N' = D'.boundaryWord.length from rfl, D'.boundaryWord_length]
                      exact cycleLen_pos D'.M.φ D'.dStart
                    let s_fn : Fin m → ℕ :=
                      fun t ↦ if h : t ∈ E then (hwalk_ext t h).choose else 0
                    have hs_lt : ∀ t (ht : t ∈ E), s_fn t < N' := fun t ht ↦ by
                      simp only [s_fn, ht, ↓reduceDIte]; exact (hwalk_ext t ht).choose_spec.1
                    have hs_dart : ∀ t (ht : t ∈ E) k, k < (arcs t).len →
                        (D'.M.φ ^ ((s_fn t + k) % N')) D'.dStart =
                          D'.M.α ((D'.M.φ ^ ((arcs t).len - 1 - k)) (arcs t).start) :=
                      fun t ht ↦ by
                        simp only [s_fn, ht, ↓reduceDIte]; exact (hwalk_ext t ht).choose_spec.2
                    let lenA1 : Fin m → ℕ := fun t ↦
                      if s_fn t < L₁ then min (arcs t).len (L₁ - s_fn t) else 0
                    let lenA2 : Fin m → ℕ := fun t ↦
                      if N' < s_fn t + (arcs t).len then
                        min (s_fn t + (arcs t).len - N') L₁ else 0
                    have hlenA1_lt : ∀ t ∈ E, P.smallCancFactor * lenA1 t < D'.faceLen f := by
                      intro t ht
                      dsimp only [lenA1]
                      by_cases h1 : s_fn t < L₁ ∧ 1 ≤ min (arcs t).len (L₁ - s_fn t)
                      · simp only [h1.1, ↓reduceIte]
                        have hres := ext_subinterval_small_or_match D' hred' p₁ hp₁ hred1 hbd'
                          f hf (arcs t) (s_fn t) (hs_dart t ht) 0 (min (arcs t).len (L₁ - s_fn t))
                          (s_fn t) h1.2 (by omega) (by omega) (fun j hj ↦ by
                            rw [zero_add, Nat.mod_eq_of_lt (by omega)])
                        rcases hres with hlt | ⟨d₀, hd₀, hr, τ, hα, hm⟩
                        · exact lt_of_lt_of_le hlt hgirth
                        · exact False.elim (hno_match d₀ hd₀ (s_fn t) h1.1 hr τ hα hm)
                      · have h0 :
                            (if s_fn t < L₁ then min (arcs t).len (L₁ - s_fn t) else 0) = 0 := by
                          split_ifs <;> omega
                        rw [h0, mul_zero]; exact D'.faceLen_pos f
                    have hlenA2_lt : ∀ t ∈ E, lenA2 t = 0 ∨
                        P.smallCancFactor * lenA2 t < D'.faceLen f := by
                      intro t ht
                      by_cases h2 : N' < s_fn t + (arcs t).len ∧ 1 ≤ L₁
                      · right
                        have hℓ_pos : 1 ≤ lenA2 t := by
                          dsimp only [lenA2]; simp only [h2.1, ↓reduceIte]; omega
                        have hℓ_eq : lenA2 t = min (s_fn t + (arcs t).len - N') L₁ := by
                          dsimp only [lenA2]; simp only [h2.1, ↓reduceIte]
                        have hres := ext_subinterval_small_or_match D' hred' p₁ hp₁ hred1 hbd'
                          f hf (arcs t) (s_fn t) (hs_dart t ht) (N' - s_fn t) (lenA2 t) 0
                          hℓ_pos (by have := hs_lt t ht; omega) (by omega) (fun j hj ↦ by
                            have := hs_lt t ht
                            rw [zero_add, show s_fn t + (N' - s_fn t + j) = N' + j by omega,
                              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
                        rcases hres with hlt | ⟨d₀, hd₀, hr, τ, hα, hm⟩
                        · exact lt_of_lt_of_le hlt hgirth
                        · exact False.elim (hno_match d₀ hd₀ 0 h2.2 hr τ hα hm)
                      · left; dsimp only [lenA2]; split_ifs <;> omega
                    let Ewrap := E.filter fun t ↦ N' < s_fn t + (arcs t).len
                    have hEwrap_le1 : Ewrap.card ≤ 1 :=
                      Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ by
                        have h1 := Finset.mem_filter.mp ht₁
                        have h2 := Finset.mem_filter.mp ht₂
                        have hs1 := hs_lt t₁ h1.1; have hs2 := hs_lt t₂ h2.1
                        have hd1 := hs_dart t₁ h1.1 (N' - s_fn t₁) (by omega)
                        have hd2 := hs_dart t₂ h2.1 (N' - s_fn t₂) (by omega)
                        rw [show s_fn t₁ + (N' - s_fn t₁) = N' by omega, Nat.mod_self] at hd1
                        rw [show s_fn t₂ + (N' - s_fn t₂) = N' by omega, Nat.mod_self] at hd2
                        exact (hinj t₁ t₂ _ _ (by omega) (by omega)
                          (D'.M.α.injective (hd1.symm.trans hd2))).1
                    have hsumA2 : P.smallCancFactor * ∑ t ∈ E, lenA2 t ≤ D'.faceLen f := by
                      have hsub_sum : ∑ t ∈ E, lenA2 t = ∑ t ∈ Ewrap, lenA2 t := by
                        symm; refine Finset.sum_subset (Finset.filter_subset _ E) fun t ht hnot ↦ ?_
                        have hnot' : ¬ (N' < s_fn t + (arcs t).len) := fun h ↦
                          hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
                        dsimp only [lenA2]; simp only [hnot', ↓reduceIte]
                      rw [hsub_sum]
                      by_cases hwne : Ewrap.Nonempty
                      · obtain ⟨t₀, ht₀⟩ := hwne
                        have hEq : Ewrap = {t₀} :=
                          Finset.card_le_one.mp hEwrap_le1 |> fun h ↦ by
                            ext t; simp only [Finset.mem_singleton]
                            exact ⟨fun ht ↦ h t ht t₀ ht₀, fun heq ↦ heq ▸ ht₀⟩
                        rw [hEq, Finset.sum_singleton]
                        rcases hlenA2_lt t₀ (Finset.mem_filter.mp ht₀).1 with h0 | hlt
                        · rw [h0, mul_zero]; exact Nat.zero_le _
                        · exact le_of_lt hlt
                      · rw [Finset.not_nonempty_iff_eq_empty.mp hwne, Finset.sum_empty, mul_zero]
                        exact Nat.zero_le _
                    have hE_split : ∑ t ∈ E, (arcs t).len ≤
                        ∑ t ∈ E, lenA1 t + ∑ t ∈ E, lenA2 t + SB.card := by
                      let T := E.sigma fun t ↦ Finset.range (arcs t).len
                      let TB := T.filter fun p ↦ L₁ ≤ (s_fn p.1 + p.2) % N'
                      let TA := T.filter fun p ↦ (s_fn p.1 + p.2) % N' < L₁
                      have hT_card : T.card = ∑ t ∈ E, (arcs t).len := by
                        simp [T, Finset.card_sigma]
                      have hT_eq : TA.card + TB.card = T.card := by
                        have hdisj : Disjoint TA TB :=
                          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
                        have hun : TA ∪ TB = T := by
                          ext p; simp only [TA, TB, Finset.mem_union, Finset.mem_filter]
                          constructor
                          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                          · intro hp; by_cases h : (s_fn p.1 + p.2) % N' < L₁
                            · exact Or.inl ⟨hp, h⟩
                            · exact Or.inr ⟨hp, by omega⟩
                        rw [← Finset.card_union_of_disjoint hdisj, hun]
                      have hTB_le : TB.card ≤ SB.card := by
                        refine Finset.card_le_card_of_injOn
                          (fun p : Σ _ : Fin m, ℕ ↦ (D'.M.φ ^ ((arcs p.1).len - 1 - p.2))
                            (arcs p.1).start)
                          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
                        · simp only [Finset.mem_coe, TB, T, Finset.mem_filter, Finset.mem_sigma,
                            Finset.mem_range] at hp ⊢
                          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                            (faceOf_pow_φ D'.M _ _).trans (arcs p.1).start_mem,
                            (s_fn p.1 + p.2) % N' - L₁, ?_, ?_⟩
                          · have hltN := Nat.mod_lt (s_fn p.1 + p.2) hN'_pos; omega
                          · rw [show L₁ + ((s_fn p.1 + p.2) % N' - L₁) = (s_fn p.1 + p.2) % N'
                              by omega, hs_dart p.1 hp.1.1 p.2 hp.1.2]
                        · simp only [Finset.mem_coe, TB, T, Finset.mem_filter, Finset.mem_sigma,
                            Finset.mem_range] at hp₁ hp₂
                          have ⟨hr, hj⟩ := hinj p₁.1 p₂.1 _ _ (by omega) (by omega) heq
                          rcases p₁ with ⟨t₁, k₁⟩; rcases p₂ with ⟨t₂, k₂⟩
                          dsimp only at hr hj hp₁ hp₂; subst hr
                          have hk : k₁ = k₂ := by omega
                          subst hk; rfl
                      have hTA_le : TA.card ≤ ∑ t ∈ E, lenA1 t + ∑ t ∈ E, lenA2 t := by
                        rw [← Finset.sum_add_distrib]
                        have hsub : TA ⊆ E.sigma fun t ↦
                            (Finset.range (arcs t).len).filter fun k ↦
                              (s_fn t + k) % N' < L₁ := by
                          intro p hp
                          simp only [TA, T, Finset.mem_filter, Finset.mem_sigma,
                            Finset.mem_range] at hp ⊢
                          exact ⟨hp.1.1, hp.1.2, hp.2⟩
                        refine (Finset.card_le_card hsub).trans ?_
                        rw [Finset.card_sigma]
                        refine Finset.sum_le_sum fun t ht ↦ ?_
                        have hs_t := hs_lt t ht
                        have hlen_le_N' : (arcs t).len ≤ N' := by
                          have hinjA : Function.Injective (fun j : Fin (arcs t).len ↦
                              (D'.M.φ ^ ((s_fn t + j.val) % N')) D'.dStart) := fun i j heq ↦ by
                            dsimp only at heq
                            rw [hs_dart t ht i.val i.isLt, hs_dart t ht j.val j.isLt] at heq
                            have ⟨_, hj⟩ :=
                              hinj t t _ _ (by omega) (by omega) (D'.M.α.injective heq)
                            exact Fin.ext (by omega)
                          have hcardA := Fintype.card_le_of_injective
                            (fun j : Fin (arcs t).len ↦
                              (⟨(s_fn t + j.val) % N', Nat.mod_lt _ hN'_pos⟩ : Fin N'))
                            (fun i j heq ↦ hinjA (by
                              have hval := congrArg Fin.val heq
                              dsimp only at hval ⊢; rw [hval]))
                          simpa using hcardA
                        let R₁ := Finset.range (lenA1 t)
                        let R₂ := (Finset.range (lenA2 t)).image (fun j ↦ (N' - s_fn t) + j)
                        have hcov_t : (Finset.range (arcs t).len).filter
                            (fun k ↦ (s_fn t + k) % N' < L₁) ⊆ R₁ ∪ R₂ := fun k hk ↦ by
                          simp only [Finset.mem_filter, Finset.mem_range] at hk
                          rw [Finset.mem_union]
                          by_cases hltN : s_fn t + k < N'
                          · left
                            rw [Nat.mod_eq_of_lt hltN] at hk
                            simp only [R₁, Finset.mem_range, lenA1, show s_fn t < L₁ by omega,
                              ↓reduceIte, lt_min_iff]
                            exact ⟨hk.1, by omega⟩
                          · right
                            have hlt2N : s_fn t + k < 2 * N' := by omega
                            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk
                            simp only [R₂, Finset.mem_image, Finset.mem_range, lenA2,
                              show N' < s_fn t + (arcs t).len by omega, ↓reduceIte, lt_min_iff]
                            exact ⟨s_fn t + k - N', ⟨by omega, by omega⟩, by omega⟩
                        exact (Finset.card_le_card hcov_t).trans
                          ((Finset.card_union_le R₁ R₂).trans (by
                            have hR₂ : R₂.card ≤ lenA2 t :=
                              Finset.card_image_le.trans (by simp)
                            simp only [R₁, Finset.card_range]; omega))
                      omega
                    have hsumA1_lt : P.smallCancFactor * ∑ t ∈ E, lenA1 t <
                        E.card * D'.faceLen f := by
                      rw [Finset.mul_sum]
                      calc ∑ t ∈ E, P.smallCancFactor * lenA1 t
                          < ∑ _t ∈ E, D'.faceLen f :=
                            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                              fun t ht ↦ hlenA1_lt t ht
                        _ = E.card * D'.faceLen f := by rw [Finset.sum_const, smul_eq_mul]
                    have hsum_EI :
                        ∑ t ∈ E, (arcs t).len + ∑ t ∈ I, (arcs t).len = D'.faceLen f := by
                      rw [← Finset.sum_union hEI_disj, hEI_union, hsumF]
                    have h2SB : 2 * SB.card ≤ D'.faceLen f := hSB_le
                    have hfin : 2 * (P.smallCancFactor * D'.faceLen f) <
                        (2 * m + 2 + P.smallCancFactor) * D'.faceLen f := by
                      have h1 : P.smallCancFactor * D'.faceLen f ≤
                          P.smallCancFactor * ∑ t ∈ E, lenA1 t +
                          P.smallCancFactor * ∑ t ∈ E, lenA2 t +
                          P.smallCancFactor * SB.card +
                          P.smallCancFactor * ∑ t ∈ I, (arcs t).len := by
                        have := Nat.mul_le_mul_left P.smallCancFactor hE_split
                        have heq : P.smallCancFactor * D'.faceLen f =
                            P.smallCancFactor * ∑ t ∈ E, (arcs t).len +
                            P.smallCancFactor * ∑ t ∈ I, (arcs t).len := by
                          rw [← mul_add, hsum_EI]
                        rw [heq]; ring_nf at this ⊢; omega
                      have h2 : 2 * (P.smallCancFactor * SB.card) ≤
                          P.smallCancFactor * D'.faceLen f := by
                        calc 2 * (P.smallCancFactor * SB.card)
                            = P.smallCancFactor * (2 * SB.card) := by ring
                          _ ≤ P.smallCancFactor * D'.faceLen f := Nat.mul_le_mul_left _ h2SB
                      have h3 : (2 * m + 2 + P.smallCancFactor) * D'.faceLen f =
                          2 * (E.card * D'.faceLen f) + 2 * D'.faceLen f +
                          P.smallCancFactor * D'.faceLen f + 2 * (I.card * D'.faceLen f) := by
                        have h3' : (2 * (E.card + I.card) + 2 + P.smallCancFactor) * D'.faceLen f =
                            2 * (E.card * D'.faceLen f) + 2 * D'.faceLen f +
                            P.smallCancFactor * D'.faceLen f + 2 * (I.card * D'.faceLen f) := by
                          ring
                        rwa [hcard_EI] at h3'
                      rw [h3]; omega
                    have hge : (2 * m + 2 + P.smallCancFactor) * D'.faceLen f ≤
                        2 * (P.smallCancFactor * D'.faceLen f) := by
                      rw [show 2 * (P.smallCancFactor * D'.faceLen f) =
                        (2 * P.smallCancFactor) * D'.faceLen f by ring]
                      exact Nat.mul_le_mul_right _ (by omega)
                    omega
                  obtain ⟨d₀, hd₀, c, hc, hr, τ, hαd₀, hmatch⟩ := hex_match
                  obtain ⟨D'', hF_drop, hbd''⟩ := deleteExteriorFaceEdge D' hred' hns' f hf c
                    (by rw [hbd']; simp [w, w₁]; omega) d₀ hd₀ hαd₀
                  set Lf := D'.faceLen f
                  have hLf_eq : Lf = cycleLen D'.M.φ d₀ := by
                    rw [show Lf = D'.faceLen f from rfl, ← hd₀, D'.faceLen_eq_cycleLen d₀]
                  have hLf_pos : 1 ≤ Lf := D'.faceLen_pos f
                  let qRaw :=
                    D'.faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1)
                  let qRep : Fin ((Lf - 1) + 1) → P.V r :=
                    fun i ↦ hr ▸ P.act (D'.rel f hf) τ (qRaw i)
                  have hqRep_w : IsGraphWalk (P.adj r) qRep := by
                    cases hr
                    exact fun i ↦ P.act_adj _ τ _ _
                      (D'.isGraphWalk_faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)
                        (Lf - 1) i)
                  have hcongr' : ∀ {x y : D'.M.Dart} (_hxy : x = y) (hx : faceOf D'.M x = f)
                      (hy : faceOf D'.M y = f), D'.vMap f hf x hx = D'.vMap f hf y hy := by
                    rintro _ _ rfl _ _; rfl
                  have hqRep_0 : qRep 0 = p₁ ⟨c, by omega⟩ := by
                    dsimp only [qRep]
                    have h1 : qRaw 0 = D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) :=
                      hcongr' (by simp) _ _
                    rw [h1]; cases hr; exact hmatch.symm
                  have hqRep_end : qRep (Fin.last (Lf - 1)) = p₁ ⟨c + 1, by omega⟩ := by
                    have hlast_q : qRaw (Fin.last (Lf - 1)) = D'.vMap f hf d₀ hd₀ :=
                      hcongr' (by
                        change (D'.M.φ ^ (Lf - 1)) (D'.M.φ d₀) = d₀
                        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hLf_pos,
                          hLf_eq]
                        exact pow_cycleLen D'.M.φ d₀) _ _
                    dsimp only [qRep]; rw [hlast_q]
                    have he_lbl : P.lbl r (p₁ ⟨c, by omega⟩) (p₁ ⟨c + 1, by omega⟩) =
                        flipLetter (D'.lbl d₀) := by
                      have hget : D'.boundaryWord[c]'(by rw [hbd']; simp [w, w₁]; omega) =
                          w₁[c]'(by simp [w₁]; omega) := by
                        simp only [hbd', w]
                        exact List.getElem_append_left (by simp [w₁]; omega)
                      have hw1_get : w₁[c]'(by simp [w₁]; omega) =
                          P.lbl r (p₁ ⟨c, by omega⟩) (p₁ ⟨c + 1, by omega⟩) := by
                        simp only [w₁, walkWord_def, List.getElem_map, List.getElem_finRange,
                          Fin.cast_mk]
                        congr 1
                      rw [← hw1_get, ← hget,
                        D'.boundaryWord_getElem (by rw [hbd']; simp [w, w₁]; omega),
                        ← hαd₀, D'.lbl_α]
                    cases hr
                    dsimp only at hmatch ⊢
                    have hstep_f := D'.vMap_adj f hf d₀ hd₀
                    have hlbl_f := D'.vMap_lbl f hf d₀ hd₀
                    have hact_adj := P.symm _ _ _ (P.act_adj _ τ _ _ hstep_f)
                    have hact_lbl : P.lbl _ (P.act _ τ (D'.vMap f hf (D'.M.φ d₀)
                        ((faceOf_φ D'.M d₀).trans hd₀))) (P.act _ τ (D'.vMap f hf d₀ hd₀)) =
                        flipLetter (D'.lbl d₀) := by
                      rw [P.lbl_symm _ _ _ (P.act_adj _ τ _ _ hstep_f),
                        P.act_lbl _ τ _ _ hstep_f, hlbl_f]
                    rw [← hmatch] at hact_adj hact_lbl
                    exact P.folded _ _ _ _ hact_adj (hp₁ ⟨c, hc⟩) (hact_lbl.trans he_lbl.symm)
                  have hqRep_wd : walkWord (P.lbl r) qRep =
                      (List.finRange (Lf - 1)).map fun j ↦ D'.lbl ((D'.M.φ ^ (j.val + 1)) d₀) := by
                    cases hr
                    have hqeq : walkWord (P.lbl (D'.rel f hf)) qRep =
                        walkWord (P.lbl (D'.rel f hf)) qRaw := by
                      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
                      have hj' : j < Lf - 1 := by simpa using hj
                      simp only [walkWord_def, qRep, List.getElem_map, List.getElem_finRange,
                        Fin.cast_mk]
                      exact P.act_lbl _ τ _ _ (D'.isGraphWalk_faceWalk f hf (D'.M.φ d₀)
                        ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1) ⟨j, hj'⟩)
                    rw [hqeq, show walkWord (P.lbl (D'.rel f hf)) qRaw =
                        (List.finRange (Lf - 1)).map fun i ↦
                          D'.lbl ((D'.M.φ ^ i.val) (D'.M.φ d₀)) from
                      D'.walkWord_faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1)]
                    refine List.map_congr_left fun j _ ↦ ?_
                    rw [← Equiv.Perm.mul_apply, ← pow_succ]
                  obtain ⟨p₁', hp₁'w, hp₁'0, hp₁'L, hp₁'wd⟩ :=
                    walk_splice_edge P p₁ hp₁ c hc qRep hqRep_w hqRep_0 hqRep_end
                  have hbd''_eq : D''.boundaryWord = walkWord (P.lbl r) p₁' ++ invWord w₂ := by
                    rw [hbd'', hp₁'wd, hqRep_wd, hbd']
                    have htake : (w₁ ++ invWord w₂).take c = w₁.take c := by
                      rw [List.take_append_of_le_length (by simp [w₁]; omega)]
                    have hdrop : (w₁ ++ invWord w₂).drop (c + 1) =
                        w₁.drop (c + 1) ++ invWord w₂ := by
                      rw [List.drop_append_of_le_length (by simp [w₁]; omega)]
                    rw [show w = w₁ ++ invWord w₂ from rfl, htake, hdrop]
                    simp only [w₁, List.append_assoc]
                  have hF''_lt : D''.numInteriorFaces < n := by omega
                  obtain ⟨q, hqw, hq0, hqL, hqwd⟩ := ihn D''.numInteriorFaces hF''_lt _ p₁'
                    hp₁'w w₂ hw₂ D'' le_rfl ⟨1, by rw [hbd''_eq]; simp⟩
                  exact ⟨q, hqw, hq0.trans hp₁'0, hqL.trans hp₁'L, hqwd⟩
        · rw [isReducedWalk_def] at hred1; push Not at hred1
          rcases hred1 with ⟨i, hi, hbt⟩
          obtain ⟨p₁', hp₁'w, hp₁'0, hp₁'L, hp₁'ev⟩ :=
            walk_remove_backtrack P p₁ hp₁ i hi hbt
          have hconj' : ∃ g : FreeGroup S, evalWord D.boundaryWord =
              g * evalWord (walkWord (P.lbl r) p₁' ++ invWord w₂) * g⁻¹ := by
            rcases hconj with ⟨g, hg⟩
            refine ⟨g, ?_⟩
            rw [hg, evalWord_append, evalWord_append, hp₁'ev]
          obtain ⟨q, hqw, hq0, hqL, hqwd⟩ := ihM (i + (L₁ - (i + 2)) + w₂.length)
            (by omega) _ p₁' hp₁'w w₂ hw₂ rfl D hF hconj'
          exact ⟨q, hqw, hq0.trans hp₁'0, hqL.trans hp₁'L, hqwd⟩
    exact fun L₁ p₁ hp₁ w₂ hw₂ D hF hconj ↦
      hinner (L₁ + w₂.length) L₁ p₁ hp₁ w₂ hw₂ rfl D hF hconj

/-- Helper: if a walk `p₁` in `P.V r` has the same `evalWord` in `FreeGroup S` as a freely reduced
word `w`, then `w` lifts to a walk in `P.V r` with the same endpoints as `p₁`. -/
private lemma walk_lift_of_evalWord_eq (P : GraphicalPresentation S) {r : P.Rel}
    {w : List (S × Bool)} (hw : IsReducedWord w) :
    ∀ (L₁ : ℕ) (p₁ : Fin (L₁ + 1) → P.V r) (_hp₁ : IsGraphWalk (P.adj r) p₁)
      (_hev : evalWord (walkWord (P.lbl r) p₁) = evalWord w),
      ∃ q : Fin (w.length + 1) → P.V r,
        IsGraphWalk (P.adj r) q ∧ q 0 = p₁ 0 ∧
        q (Fin.last w.length) = p₁ (Fin.last L₁) ∧
        walkWord (P.lbl r) q = w := by
  intro L₁; induction L₁ using Nat.strong_induction_on with
  | ind L₁ ih =>
    intro p₁ hp₁ hev
    by_cases hred : IsReducedWalk p₁
    · have hw1 : walkWord (P.lbl r) p₁ = w :=
        eq_of_isReducedWord_evalWord_eq ((P.isReducedWalk_iff_isReducedWord hp₁).mp hred) hw hev
      have hlen : L₁ = w.length := by rw [← hw1, walkWord_length]
      subst hlen
      exact ⟨p₁, hp₁, rfl, rfl, hw1⟩
    · rw [isReducedWalk_def] at hred; push Not at hred
      rcases hred with ⟨i, hi, hbt⟩
      obtain ⟨p₁', hp₁'w, hp₁'0, hp₁'L, hp₁'ev⟩ := walk_remove_backtrack P p₁ hp₁ i hi hbt
      obtain ⟨q, hqw, hq0, hqL, hqwd⟩ := ih _ (by omega) p₁' hp₁'w (hp₁'ev.trans hev)
      exact ⟨q, hqw, hq0.trans hp₁'0, hqL.trans hp₁'L, hqwd⟩

/-- **Relator Geodesic Convexity**: in any graphical `C'(1/K)` presentation with `12 ≤ K`, every
Cayley geodesic word `w` between the embedded images of two vertices `u, v` of a relator graph
`P.V r` lifts to a walk in `P.V r` from `u` to `v`. -/
theorem relator_geodesic_convex (P : GraphicalPresentation S) (hK : 12 ≤ P.smallCancFactor)
    (r : P.Rel) (v₀ u v : P.V r) (w : List (S × Bool))
    (hgeo : P.IsGeodesicWord w)
    (heq : P.embedVertex r v₀ u * P.evalGroup w = P.embedVertex r v₀ v) :
    ∃ q : Fin (w.length + 1) → P.V r,
      IsGraphWalk (P.adj r) q ∧ q 0 = u ∧ q (Fin.last w.length) = v ∧
      walkWord (P.lbl r) q = w := by
  obtain ⟨L₁, p₁, hp₁, h0, hL⟩ := exists_walk_of_reflTransGen (P.connected r u v)
  have hev_p₁ : P.evalGroup (walkWord (P.lbl r) p₁) = P.evalGroup w := by
    obtain ⟨L₀, p₀, hp₀, hp₀0, hp₀L⟩ :=
      exists_walk_of_reflTransGen (P.connected r v₀ u)
    have hm : p₀ (Fin.last L₀) = p₁ 0 := hp₀L.trans h0.symm
    have h1 := P.embedVertex_eq_of_walk hp₀ hp₀0 hp₀L
    have h2 := P.embedVertex_eq_of_walk (isGraphWalk_walkAppend hp₀ hp₁ hm)
      ((walkAppend_zero p₀ p₁).trans hp₀0)
      ((walkAppend_last p₀ p₁ hm).trans hL)
    rw [walkWord_walkAppend (P.lbl r) p₀ p₁ hm, P.evalGroup_append, ← h1] at h2
    exact mul_left_cancel (h2.symm.trans heq.symm)
  have hnull : P.evalGroup (walkWord (P.lbl r) p₁ ++ invWord w) = 1 := by
    rw [P.evalGroup_append, P.evalGroup_invWord, hev_p₁, mul_inv_cancel]
  have hmem : evalWord (walkWord (P.lbl r) p₁ ++ invWord w) ∈
      Subgroup.normalClosure P.relatorWords := (QuotientGroup.eq_one_iff _).mp hnull
  rcases exists_thetaDiagram_of_mem_normalClosure P hmem with h1 | ⟨D, hD⟩
  · have hev_free : evalWord (walkWord (P.lbl r) p₁) = evalWord w := by
      rw [evalWord_append, evalWord_invWord] at h1
      exact eq_of_mul_inv_eq_one h1
    obtain ⟨q, hqw, hq0, hqL, hqwd⟩ :=
      walk_lift_of_evalWord_eq P hgeo.isReducedWord L₁ p₁ hp₁ hev_free
    exact ⟨q, hqw, hq0.trans h0, hqL.trans hL, hqwd⟩
  · obtain ⟨q, hqw, hq0, hqL, hqwd⟩ :=
      relator_geodesic_convex_aux P hK D.numInteriorFaces L₁ p₁ hp₁ w hgeo D le_rfl
        ⟨1, by rw [hD]; simp⟩
    exact ⟨q, hqw, hq0.trans h0, hqL.trans hL, hqwd⟩

/-- **Relator Vertex Injectivity**: in any graphical `C'(1/K)` presentation with `12 ≤ K`, the
canonical vertex embedding `P.embedVertex r v₀ : P.V r → P.PGroup` is injective. -/
theorem embedVertex_injective (P : GraphicalPresentation S) (hK : 12 ≤ P.smallCancFactor)
    (r : P.Rel) (v₀ : P.V r) : Function.Injective (P.embedVertex r v₀) := by
  intro u v huv
  obtain ⟨q, _, hq0, hqL, _⟩ := relator_geodesic_convex P hK r v₀ u v []
    (P.isGeodesicWord_nil) (by simpa using huv)
  exact hq0.symm.trans hqL

end RelatorConvexityAndInjectivity

end Group


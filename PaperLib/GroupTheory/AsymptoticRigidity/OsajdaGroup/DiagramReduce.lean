module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.ThetaDiagram

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Reduction Surgeries for Combinatorial Disc Diagrams

Implements the four diagram-reduction surgeries on `Group.ThetaDiagram` over a folded graphical
presentation `Group.GraphicalPresentation`:
1. Exterior backtrack folding (deleting a consecutive cancelling pair from the boundary word),
2. Interior backtrack folding (eliminating a label backtrack inside an interior face),
3. R3 face-merging along an internal deck-matched edge,
4. Strong-induction termination producing a reduced disc diagram with exact boundary word.

## Main declarations

* `Group.exists_merge_internal_match`: R3 face-merging surgery.
* `Group.exists_fold_exterior_backtrack`: exterior boundary-backtrack reduction.
* `Group.exists_fold_interior_backtrack`: interior face-backtrack reduction.
* `Group.reduce_thetaDiagram`: reduces any `ThetaDiagram` with non-trivial boundary evaluation.
* `Group.exists_reduced_thetaDiagram_of_isReducedWord`, `Group.exists_reduced_thetaDiagram`:
  existence of a reduced disc diagram for any null-homotopic (cyclically) reduced word.
-/

@[expose] public section

namespace Group

section ReductionHelpers

variable {S : Type} {P : GraphicalPresentation S}

/-- For a map with no isolated vertices, `numFaces` equals the number of `φ`-orbits. -/
private lemma numFaces_eq_card_quot (M : CombMap) (hiso : IsEmpty M.Iso)
    [Fintype (Quotient (orbitSetoid M.φ))] :
    M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) := by
  have hi0 : Fintype.card M.Iso = 0 := @Fintype.card_eq_zero _ _ hiso
  change numCycles M.φ + Fintype.card M.Iso = _
  rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]

/-- An injection from a finite type into another that misses a point gives strict cardinality `<`.
-/
private lemma card_lt_of_inj_not_surj {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (b : β) (hb : ∀ a, f a ≠ b) :
    Fintype.card α < Fintype.card β := by
  classical
  have himg : (Finset.univ.image f).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hsub : Finset.univ.image f ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hmem : b ∈ Finset.univ.image f := heq.symm ▸ Finset.mem_univ b
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    exact hb a ha
  rw [← himg]; exact Finset.card_lt_card hsub

/-- Proof-irrelevant congruence for `ThetaDiagram.vMap` along an equality of darts. -/
private lemma vMap_congr (D : ThetaDiagram P) {f : Quotient (orbitSetoid D.M.φ)}
    (hf : f ≠ D.fExt) {u v : D.M.Dart} (h : u = v)
    (hu : faceOf D.M u = f) (hv : faceOf D.M v = f) :
    D.vMap f hf u hu = D.vMap f hf v hv := by
  subst h; rfl

/-- No letter equals its own formal inverse. -/
private lemma ne_flipLetter (a : S × Bool) : a ≠ flipLetter a := by
  rcases a with ⟨s, b⟩; cases b <;> intro h <;> cases h

/-- Transporting an adjacency and its label across `hr : r₁ = r₂` and `τ⁻¹`. -/
private lemma act_inv_adj_lbl {r₁ r₂ : P.Rel} (hr : r₁ = r₂) (τ : P.Deck r₁)
    {u v : P.V r₂} (huv : P.adj r₂ u v) :
    P.adj r₁ (P.act r₁ τ⁻¹ (hr ▸ u)) (P.act r₁ τ⁻¹ (hr ▸ v)) ∧
      P.lbl r₁ (P.act r₁ τ⁻¹ (hr ▸ u)) (P.act r₁ τ⁻¹ (hr ▸ v)) =
        P.lbl r₂ u v := by
  cases hr; exact ⟨P.act_adj r₁ τ⁻¹ u v huv, P.act_lbl r₁ τ⁻¹ u v huv⟩

/-- Deleting an adjacent cancelling pair from a word preserves `evalWord`. -/
private lemma evalWord_take_drop_cancel {w : List (S × Bool)} {i : ℕ}
    (hi : i + 1 < w.length) (hcancel : w[i + 1] = flipLetter w[i]) :
    evalWord (w.take i ++ w.drop (i + 2)) = evalWord w := by
  have hsplit : w = w.take i ++ [w[i], w[i + 1]] ++ w.drop (i + 2) := by
    have h1 : w.take i ++ w.drop i = w := List.take_append_drop i w
    have h2 : w.drop i = w[i] :: w[i + 1] :: w.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
    rw [h2] at h1
    exact h1.symm.trans (by simp [List.append_assoc])
  conv_rhs => rw [hsplit]
  rw [evalWord_append, evalWord_append, evalWord_append, show [w[i], w[i + 1]] =
    [w[i]] ++ [w[i + 1]] from rfl, evalWord_append, evalWord_singleton, evalWord_singleton,
    hcancel, evalLetter_flipLetter, mul_inv_cancel, mul_one]

/-- In an interior face of a `ThetaDiagram`, a label backtrack `lbl (φ d) = flipLetter (lbl d)`
forces `vMap (φ (φ d)) = vMap d` by foldedness of `P`. -/
private lemma vMap_eq_of_backtrack (D : ThetaDiagram P) {f : Quotient (orbitSetoid D.M.φ)}
    (hf : f ≠ D.fExt) {d : D.M.Dart} (hd : faceOf D.M d = f)
    (hbt : D.lbl (D.M.φ d) = flipLetter (D.lbl d)) :
    D.vMap f hf (D.M.φ (D.M.φ d)) ((faceOf_φ D.M _).trans ((faceOf_φ D.M d).trans hd)) =
      D.vMap f hf d hd := by
  have hd1 : faceOf D.M (D.M.φ d) = f := (faceOf_φ D.M d).trans hd
  have hadj1 := D.vMap_adj f hf d hd
  have hlbl1' : P.lbl (D.rel f hf) (D.vMap f hf (D.M.φ d) hd1) (D.vMap f hf d hd) =
      flipLetter (D.lbl d) := by
    rw [P.lbl_symm (D.rel f hf) _ _ hadj1, D.vMap_lbl f hf d hd]
  exact P.folded (D.rel f hf) _ _ _ (D.vMap_adj f hf (D.M.φ d) hd1)
    (P.symm (D.rel f hf) _ _ hadj1) ((D.vMap_lbl f hf (D.M.φ d) hd1).trans (hbt.trans hlbl1'.symm))

/-- Generic orbit-skipping lemma: if `q` on `β` embeds via `f : β → α` and skips
`(p ^ i) dStart` and `(p ^ (i + 1)) dStart`, then `cycleLen q b₀ = L - 2` and powers agree
with `p` skipping indices `i, i + 1`. -/
private lemma skipTwo_orbit {α β : Type*} [Finite α] [Finite β] [DecidableEq α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : β → α) (hf : Function.Injective f)
    (dStart : α) {i : ℕ} (hi : i + 1 < cycleLen p dStart) (hL3 : 3 ≤ cycleLen p dStart)
    (hskip : ∀ x : β, f x ≠ (p ^ i) dStart → f x ≠ (p ^ (i + 1)) dStart →
      f (q x) = if p (f x) = (p ^ i) dStart then (p ^ (i + 2)) dStart else p (f x))
    (b₀ : β) (hb₀ : f b₀ = if i = 0 then (p ^ 2) dStart else dStart) :
    let L := cycleLen p dStart
    (∀ k < i, f ((q ^ k) b₀) = (p ^ k) dStart) ∧
    (∀ k, i ≤ k → k + 2 < L → f ((q ^ k) b₀) = (p ^ (k + 2)) dStart) ∧
    cycleLen q b₀ = L - 2 := by
  intro L
  have hinj := pow_injOn_fin_cycleLen p dStart
  have hne : ∀ a b : ℕ, a < L → b < L → a ≠ b → (p ^ a) dStart ≠ (p ^ b) dStart :=
    fun a b ha hb hab h ↦ hab (congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ h))
  have hstep : ∀ k : ℕ, f ((q ^ k) b₀) ≠ (p ^ i) dStart →
      f ((q ^ k) b₀) ≠ (p ^ (i + 1)) dStart → f ((q ^ (k + 1)) b₀) =
        if p (f ((q ^ k) b₀)) = (p ^ i) dStart then (p ^ (i + 2)) dStart
        else p (f ((q ^ k) b₀)) :=
    fun k h1 h2 ↦ by rw [pow_succ', Equiv.Perm.mul_apply]; exact hskip _ h1 h2
  have hpow_step : ∀ n : ℕ, p ((p ^ n) dStart) = (p ^ (n + 1)) dStart :=
    fun n ↦ by rw [pow_succ', Equiv.Perm.mul_apply]
  have hlt : ∀ k < i, f ((q ^ k) b₀) = (p ^ k) dStart := by
    intro k hk; induction k with
    | zero =>
      have hi0 : i ≠ 0 := by omega
      simp [hb₀, hi0]
    | succ k ih =>
      have hk' := ih (by omega)
      rw [hstep k (hk' ▸ hne k i (by omega) (by omega) (by omega))
        (hk' ▸ hne k (i + 1) (by omega) (by omega) (by omega)), hk', hpow_step k]
      simp [hne (k + 1) i (by omega) (by omega) (by omega)]
  have hge : ∀ k, i ≤ k → k + 2 < L → f ((q ^ k) b₀) = (p ^ (k + 2)) dStart := by
    intro k hik hkL
    obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    induction m with
    | zero =>
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hb₀]
      · have hp1 := hlt (i - 1) (by omega)
        rw [Nat.add_zero, show i = (i - 1) + 1 by omega,
          hstep (i - 1) (hp1 ▸ hne (i - 1) i (by omega) (by omega) (by omega))
            (hp1 ▸ hne (i - 1) (i + 1) (by omega) (by omega) (by omega)),
          hp1, hpow_step (i - 1), show i - 1 + 1 = i by omega]; simp
    | succ m ih =>
      have hpm := ih (by omega) (by omega)
      rw [show i + (m + 1) = (i + m) + 1 by omega,
        hstep (i + m) (hpm ▸ hne (i + m + 2) i (by omega) (by omega) (by omega))
          (hpm ▸ hne (i + m + 2) (i + 1) (by omega) (by omega) (by omega)),
        hpm, hpow_step (i + m + 2), show i + m + 2 + 1 = i + m + 3 by omega]
      simp [hne (i + m + 3) i (by omega) (by omega) (by omega)]
  have hpL : (p ^ L) dStart = dStart := by
    rw [← pow_mod_cycleLen p dStart L, Nat.mod_self, pow_zero]; rfl
  have hret : (q ^ (L - 2)) b₀ = b₀ := by
    apply hf; rw [show L - 2 = (L - 3) + 1 by omega]
    by_cases hi_last : i = L - 2
    · have hp1 := hlt (L - 3) (by omega)
      rw [hstep (L - 3) (hp1 ▸ hne (L - 3) i (by omega) (by omega) (by omega))
        (hp1 ▸ hne (L - 3) (i + 1) (by omega) (by omega) (by omega)),
        hp1, hpow_step (L - 3), show L - 3 + 1 = i by omega]
      have hi0 : i ≠ 0 := by omega
      simp only [↓reduceIte, hb₀, hi0, show i + 2 = L by omega, hpL]
    · have hp1 := hge (L - 3) (by omega) (by omega)
      rw [hstep (L - 3) (hp1 ▸ hne (L - 3 + 2) i (by omega) (by omega) (by omega))
        (hp1 ▸ hne (L - 3 + 2) (i + 1) (by omega) (by omega) (by omega)),
        hp1, show L - 3 + 2 = L - 1 by omega, hpow_step (L - 1),
        show L - 1 + 1 = L by omega, hpL]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hb₀]
      · have h0 : dStart ≠ (p ^ i) dStart := by
          simpa using hne 0 i (by omega) (by omega) (by omega)
        have hi0 : i ≠ 0 := by omega
        simp [h0, hb₀, hi0]
  have hcl : cycleLen q b₀ = L - 2 := by
    have hle : cycleLen q b₀ ≤ L - 2 := by
      by_contra h; exact cycleLen_minimal q b₀ (by omega) (by omega) hret
    have hpos := cycleLen_pos q b₀
    by_contra hne_c
    have hfix : f ((q ^ cycleLen q b₀) b₀) = f b₀ := by
      congr 1; rw [← pow_mod_cycleLen q b₀ (cycleLen q b₀), Nat.mod_self, pow_zero]; rfl
    by_cases hci : cycleLen q b₀ < i
    · have hi0 : i ≠ 0 := by omega
      rw [hlt _ hci, hb₀] at hfix; simp only [hi0, ↓reduceIte] at hfix
      exact hne (cycleLen q b₀) 0 (by omega) (by omega) (by omega) (by simpa using hfix)
    · rw [hge _ (by omega) (by omega), hb₀] at hfix
      split_ifs at hfix with hi0
      · exact hne (cycleLen q b₀ + 2) 2 (by omega) (by omega) (by omega) hfix
      · exact hne (cycleLen q b₀ + 2) 0 (by omega) (by omega) (by omega) (by simpa using hfix)
  exact ⟨hlt, hge, hcl⟩

/-- Translates `skipTwo_orbit` into an exact word identity `w' = D.boundaryWord.take i ++ drop`. -/
private lemma word_eq_take_drop_of_skipTwo (D : ThetaDiagram P) {β : Type*} [Finite β]
    (q : Equiv.Perm β) (f : β → D.M.Dart) (b₀ : β) {i : ℕ}
    (hi : i + 1 < cycleLen D.M.φ D.dStart)
    (hlt : ∀ k < i, f ((q ^ k) b₀) = (D.M.φ ^ k) D.dStart)
    (hge : ∀ k, i ≤ k → k + 2 < cycleLen D.M.φ D.dStart →
      f ((q ^ k) b₀) = (D.M.φ ^ (k + 2)) D.dStart)
    (hcl : cycleLen q b₀ = cycleLen D.M.φ D.dStart - 2) :
    (List.finRange (cycleLen q b₀)).map (fun j ↦ D.lbl (f ((q ^ j.val) b₀))) =
      D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) := by
  apply List.ext_getElem
  · simp [hcl, D.boundaryWord_length]; omega
  · intro k h1 _
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hkL : k < cycleLen D.M.φ D.dStart - 2 := by simpa [hcl] using h1
    by_cases hki : k < i
    · rw [hlt k hki, List.getElem_append_left (by simp [D.boundaryWord_length]; omega),
        List.getElem_take, D.boundaryWord_getElem]
    · rw [hge k (by omega) (by omega),
        List.getElem_append_right (by simp [D.boundaryWord_length]; omega),
        List.getElem_drop, D.boundaryWord_getElem]
      have hlen_t : (D.boundaryWord.take i).length = i := by simp [D.boundaryWord_length]; omega
      simp only [hlen_t, show i + 2 + (k - i) = k + 2 by omega]

/-- If `q` embeds via injective `f` into `p` and agrees with `p` along the orbit of `dStart`,
then `cycleLen q b₀ = cycleLen p dStart` and powers match. -/
private lemma same_orbit_of_agree {α β : Type*} [Finite α] [Finite β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : β → α) (hf : Function.Injective f)
    (dStart : α) (b₀ : β) (hb₀ : f b₀ = dStart)
    (hstep : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) dStart →
      f (q ((q ^ k) b₀)) = p (f ((q ^ k) b₀))) :
    (∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) dStart) ∧ cycleLen q b₀ = cycleLen p dStart := by
  have hpow : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) dStart := by
    intro k; induction k with
    | zero => exact hb₀
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep k ih, ih, pow_succ']; rfl
  have hcl : cycleLen q b₀ = cycleLen p dStart := by
    have h1 : cycleLen q b₀ ≤ cycleLen p dStart := by
      by_contra hlt; exact cycleLen_minimal q b₀ (cycleLen_pos p dStart) (by omega)
        (hf (by rw [hpow, hb₀, ← pow_mod_cycleLen p dStart (cycleLen p dStart), Nat.mod_self,
          pow_zero]; rfl))
    have h2 : cycleLen p dStart ≤ cycleLen q b₀ := by
      by_contra hlt
      have hfix : (q ^ cycleLen q b₀) b₀ = b₀ := by
        rw [← pow_mod_cycleLen q b₀ (cycleLen q b₀), Nat.mod_self, pow_zero]; rfl
      exact cycleLen_minimal p dStart (cycleLen_pos q b₀) (by omega)
        (by rw [← hpow, hfix, hb₀])
    omega
  exact ⟨hpow, hcl⟩

/-- Collapse an interior 2-gon `{d, d'}` (`lbl₁ d' = flipLetter (lbl₁ d)`, `d' ≠ M₁.α d`)
by deleting `d`, preserving the boundary word and reducing darts by 2 and faces by ≥ 1. -/
private lemma collapseBigon (M₁ : CombMap) (hiso₁ : IsEmpty M₁.Iso)
    (hconn₁ : M₁.numComps = 1) (hpl₁ : M₁.eulerChar = 2)
    (d d' : M₁.Dart) (hφd : M₁.φ d = d') (hφd' : M₁.φ d' = d)
    (hdd' : d' ≠ d) (hα : d' ≠ M₁.α d)
    (fExt₁ : Quotient (orbitSetoid M₁.φ)) (hfExt_ne : fExt₁ ≠ faceOf M₁ d)
    (dStart₁ : M₁.Dart) (hdStart₁ : faceOf M₁ dStart₁ = fExt₁)
    (lbl₁ : M₁.Dart → S × Bool)
    (hlbl_α : ∀ x, lbl₁ (M₁.α x) = flipLetter (lbl₁ x))
    (hlbl_dd' : lbl₁ d' = flipLetter (lbl₁ d))
    (rel₁ : ∀ f : Quotient (orbitSetoid M₁.φ),
      f ≠ fExt₁ → f ≠ faceOf M₁ d → P.Rel)
    (vMap₁ : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d) (x : M₁.Dart),
      faceOf M₁ x = f → P.V (rel₁ f hf hb))
    (vMap₁_adj : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d) (x : M₁.Dart)
      (hx : faceOf M₁ x = f),
      P.adj (rel₁ f hf hb) (vMap₁ f hf hb x hx)
        (vMap₁ f hf hb (M₁.φ x) ((faceOf_φ M₁ x).trans hx)))
    (vMap₁_lbl : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d) (x : M₁.Dart)
      (hx : faceOf M₁ x = f),
      P.lbl (rel₁ f hf hb) (vMap₁ f hf hb x hx)
        (vMap₁ f hf hb (M₁.φ x) ((faceOf_φ M₁ x).trans hx)) = lbl₁ x) :
    ∃ D₂ : ThetaDiagram P, Fintype.card D₂.M.Dart + 2 = Fintype.card M₁.Dart ∧
      D₂.M.numFaces < M₁.numFaces ∧
      D₂.boundaryWord = (List.finRange (cycleLen M₁.φ dStart₁)).map
        (fun i ↦ lbl₁ ((M₁.φ ^ i.val) dStart₁)) := by
  classical
  have hbigon : ∀ x : M₁.Dart, M₁.φ.SameCycle d x ↔ x = d ∨ x = d' := by
    intro x; rw [sameCycle_iff_exists_nat_pow]; constructor
    · rintro ⟨k, rfl⟩; induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih with h | h <;> rw [h]
        · right; exact hφd
        · left; exact hφd'
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [pow_one]; exact hφd⟩
  have hdiff : ¬ M₁.φ.SameCycle d (M₁.α d) := by
    rw [hbigon]; rintro (h | h)
    · exact M₁.α_no_fix d h
    · exact hα h.symm
  set M₂ := M₁.deleteEdge d
  have hdel := M₁.planar_deleteEdge_diffFace d (by rw [hpl₁, hconn₁]; norm_num) hdiff
  have hiso₂ : IsEmpty M₂.Iso := deleteEdge_isEmpty_iso M₁ d hiso₁
    (fun h ↦ hdiff ((sameCycle_iff_exists_nat_pow M₁.φ (M₁.α d) d).mpr
      ⟨1, by rw [pow_one, CombMap.φ_apply, M₁.α_involution, h]⟩).symm)
    (fun h ↦ hα (hφd.symm.trans (by rw [CombMap.φ_apply, h])))
    (fun ⟨h, _⟩ ↦ hdd' (hφd.symm.trans (by rw [CombMap.φ_apply, h])))
  let toOld : M₂.Dart → M₁.Dart := fun x ↦ if x.val.val = d' then M₁.α d else x.val.val
  have htoOld_ne : ∀ x : M₂.Dart, toOld x ≠ d ∧ toOld x ≠ d' := fun x ↦ by
    dsimp only [toOld]; split_ifs with h
    · exact ⟨M₁.α_no_fix d, hα.symm⟩
    · exact ⟨x.val.property, h⟩
  have htoOld_inj : Function.Injective toOld := fun x y hxy ↦ by
    dsimp only [toOld] at hxy; split_ifs at hxy with hx hy hy
    · exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
    · exact False.elim (y.property hxy.symm)
    · exact False.elim (x.property hxy)
    · exact Subtype.ext (Subtype.ext hxy)
  have htoOld_φ : ∀ x : M₂.Dart, toOld (M₂.φ x) = M₁.φ (toOld x) := by
    intro x
    by_cases hx : x.val.val = d'
    · rw [show toOld x = M₁.α d by simp [toOld, hx]]
      have hval : (M₂.φ x).val.val = _ := deleteEdge_φ_val M₁ d x
      rw [hx, hφd'] at hval; simp only [↓reduceIte] at hval
      by_cases hfix : M₁.φ (M₁.α d) = M₁.α d
      · simp only [hfix, ↓reduceIte, hφd] at hval
        have hval' : (M₂.φ x).val.val = d' := by simpa [hdd'] using hval
        dsimp only [toOld]; rw [hval', hfix]; simp
      · simp only [hfix, ↓reduceIte] at hval
        have hne' : M₁.φ (M₁.α d) ≠ d' := fun h ↦
          M₁.α_no_fix d (M₁.φ.injective (h.trans hφd.symm))
        dsimp only [toOld]; rw [hval]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hne' h))
    · rw [show toOld x = x.val.val by simp [toOld, hx]]
      have hne_d : M₁.φ x.val.val ≠ d := fun h ↦ hx (M₁.φ.injective (h.trans hφd'.symm))
      by_cases hαx : M₁.φ x.val.val = M₁.α d
      · have hval : (M₂.φ x).val.val = d' :=
          hφd ▸ deleteEdge_φ_of_eq_ad M₁ d x hαx (hφd.symm ▸ hdd')
        dsimp only [toOld]; rw [hval, hαx]; simp
      · have hval : (M₂.φ x).val.val = M₁.φ x.val.val := deleteEdge_φ_eq_of_ne M₁ d x hne_d hαx
        have hne' : M₁.φ x.val.val ≠ d' :=
            fun h ↦ x.val.property (M₁.φ.injective (h.trans hφd.symm))
        dsimp only [toOld]; rw [hval]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hne' h))
  have htoOld_pow : ∀ (k : ℕ) (x : M₂.Dart),
      toOld ((M₂.φ ^ k) x) = (M₁.φ ^ k) (toOld x) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply, htoOld_φ, ih, pow_succ', Equiv.Perm.mul_apply]
  have htoOld_sc : ∀ x y : M₂.Dart,
      M₂.φ.SameCycle x y ↔ M₁.φ.SameCycle (toOld x) (toOld y) := by
    intro x y; rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← htoOld_pow, hk]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, htoOld_inj (by rw [htoOld_pow, hk])⟩
  have htoOld_lbl : ∀ x : M₂.Dart, lbl₁ x.val.val = lbl₁ (toOld x) := fun x ↦ by
    dsimp only [toOld]; split_ifs with h
    · rw [h, hlbl_dd', hlbl_α]
    · rfl
  have hdStart₁_ne : dStart₁ ≠ d ∧ dStart₁ ≠ d' :=
    ⟨fun h ↦ hfExt_ne (hdStart₁.symm.trans (by rw [h])),
     fun h ↦ hfExt_ne (hdStart₁.symm.trans (by rw [h, ← hφd]; exact faceOf_φ M₁ d))⟩
  let dStart₂ : M₂.Dart := if h : dStart₁ = M₁.α d then ⟨⟨d', hdd'⟩, hα⟩
    else ⟨⟨dStart₁, hdStart₁_ne.1⟩, h⟩
  have hdStart₂_old : toOld dStart₂ = dStart₁ := by
    dsimp only [dStart₂, toOld]; split_ifs with h1 <;> simp_all
  let fExt₂ := faceOf M₂ dStart₂
  let projF : Quotient (orbitSetoid M₂.φ) → Quotient (orbitSetoid M₁.φ) :=
    Quotient.lift (fun x ↦ faceOf M₁ (toOld x)) fun x y h ↦
      Quotient.sound ((htoOld_sc x y).mp h)
  have hproj_inj : Function.Injective projF := fun f g hfg ↦
    Quotient.inductionOn₂ f g (fun x y h ↦
      Quotient.sound ((htoOld_sc x y).mpr (Quotient.exact h))) hfg
  have hproj_ne_bigon : ∀ f, projF f ≠ faceOf M₁ d := fun f ↦
    Quotient.inductionOn f fun x heq ↦ by
      rcases (hbigon (toOld x)).mp ((faceOf_eq_iff M₁ d (toOld x)).mp heq.symm) with h | h
      · exact (htoOld_ne x).1 h
      · exact (htoOld_ne x).2 h
  have hproj_ne_ext : ∀ f, f ≠ fExt₂ → projF f ≠ fExt₁ := fun f hf heq ↦
    Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound ((htoOld_sc x dStart₂).mpr
      (by rw [hdStart₂_old]
          exact (faceOf_eq_iff M₁ _ _).mp (heqx.trans hdStart₁.symm))))) hf heq
  have hv_congr : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d) {u v : M₁.Dart}, u = v →
      ∀ (hu : faceOf M₁ u = f) (hv : faceOf M₁ v = f),
        vMap₁ f hf hb u hu = vMap₁ f hf hb v hv := by rintro f hf hb u _ rfl _ _; rfl
  let D₂ : ThetaDiagram P :=
    { M := M₂, hiso := hiso₂, hconn := by rw [hdel.1, hconn₁]
      hpl := by rw [hdel.2, hdel.1, hconn₁]; norm_num
      fExt := fExt₂, dStart := dStart₂, dStart_mem := rfl
      lbl := fun x ↦ lbl₁ x.val.val, lbl_α := fun x ↦ hlbl_α x.val.val
      rel := fun f hf ↦ rel₁ (projF f) (hproj_ne_ext f hf) (hproj_ne_bigon f)
      vMap := fun f hf x hx ↦
        vMap₁ (projF f) (hproj_ne_ext f hf) (hproj_ne_bigon f) (toOld x) (by rw [← hx]; rfl)
      vMap_adj := fun f hf x hx ↦ by
        have h := vMap₁_adj (projF f) (hproj_ne_ext f hf) (hproj_ne_bigon f) (toOld x)
          (by rw [← hx]; rfl)
        have heq := hv_congr _ (hproj_ne_ext f hf) (hproj_ne_bigon f) (htoOld_φ x)
          (by rw [← (faceOf_φ M₂ x).trans hx]; rfl)
          ((faceOf_φ M₁ (toOld x)).trans (by rw [← hx]; rfl))
        change P.adj _ _ (vMap₁ _ _ _ (toOld (M₂.φ x)) _); rw [heq]; exact h
      vMap_lbl := fun f hf x hx ↦ by
        have h := vMap₁_lbl (projF f) (hproj_ne_ext f hf) (hproj_ne_bigon f) (toOld x)
          (by rw [← hx]; rfl)
        have heq := hv_congr _ (hproj_ne_ext f hf) (hproj_ne_bigon f) (htoOld_φ x)
          (by rw [← (faceOf_φ M₂ x).trans hx]; rfl)
          ((faceOf_φ M₁ (toOld x)).trans (by rw [← hx]; rfl))
        change P.lbl _ _ (vMap₁ _ _ _ (toOld (M₂.φ x)) _) = lbl₁ x.val.val
        rw [heq, htoOld_lbl x]; exact h }
  have hcl := (same_orbit_of_agree M₁.φ M₂.φ toOld htoOld_inj dStart₁ dStart₂
    hdStart₂_old (fun _ _ ↦ htoOld_φ _)).2
  have hF_lt : D₂.M.numFaces < M₁.numFaces := by
    rw [numFaces_eq_card_quot M₂ hiso₂, numFaces_eq_card_quot M₁ hiso₁]
    exact card_lt_of_inj_not_surj projF hproj_inj (faceOf M₁ d) hproj_ne_bigon
  refine ⟨D₂, deleteEdge_card_dart M₁ d, hF_lt, List.ext_getElem ?_ fun i h1 _ ↦ ?_⟩
  · rw [D₂.boundaryWord_length, List.length_map, List.length_finRange]; exact hcl
  · rw [D₂.boundaryWord_getElem h1]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    change lbl₁ (((M₂.φ ^ i) dStart₂).val.val) = _; rw [htoOld_lbl, htoOld_pow, hdStart₂_old]

/-- Core combinatorial invariants for deleting a spur `d` (`M.φ d = M.α d`, `M.σ d ≠ d`)
and dropping the resulting isolated vertex. -/
private lemma deleteSpur_core (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2)
    (d : M.Dart) (hφd : M.φ d = M.α d) (hσd : M.σ d ≠ d) :
    IsEmpty (M.deleteEdge d).dropIso.Iso ∧ (M.deleteEdge d).dropIso.numComps = 1 ∧
      (M.deleteEdge d).dropIso.eulerChar = 2 ∧
      Fintype.card (M.deleteEdge d).dropIso.Dart + 2 = Fintype.card M.Dart ∧
      (M.deleteEdge d).dropIso.numFaces ≤ M.numFaces ∧
      (∀ x : (M.deleteEdge d).dropIso.Dart, ((M.deleteEdge d).dropIso.φ x).val.val =
        if M.φ x.val.val = d then M.φ (M.α d) else M.φ x.val.val) ∧
      (∀ x y : (M.deleteEdge d).dropIso.Dart,
        (M.deleteEdge d).dropIso.φ.SameCycle x y ↔ M.φ.SameCycle x.val.val y.val.val) := by
  classical
  set M' := (M.deleteEdge d).dropIso
  have hσad : M.σ (M.α d) = M.α d := by rwa [CombMap.φ_apply] at hφd
  have hsc_d : M.φ.SameCycle d (M.α d) :=
    (sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr ⟨1, by simpa using hφd⟩
  have hdel := M.planar_deleteEdge_sameFace d (by rw [hpl, hconn]; norm_num) hsc_d
  have hiso1 := deleteEdge_card_iso_of_spur M d hiso hσd hσad
  have hdrop := (M.deleteEdge d).dropIso_invariants
  have hCdel : (M.deleteEdge d).numComps = 2 := by omega
  have hconn' : M'.numComps = 1 := by
    have h1 : M'.numComps + Fintype.card (M.deleteEdge d).Iso = (M.deleteEdge d).numComps :=
      hdrop.2.2.2.1
    omega
  have hpl' : M'.eulerChar = 2 := by
    have h1 : (M.deleteEdge d).eulerChar = 4 := by rw [hdel.2, hCdel]; norm_num
    have h2 : M'.eulerChar + 2 * (Fintype.card (M.deleteEdge d).Iso : ℤ) =
      (M.deleteEdge d).eulerChar := hdrop.2.2.2.2
    omega
  have hφ_val : ∀ x : M'.Dart,
      (M'.φ x).val.val = if M.φ x.val.val = d then M.φ (M.α d) else M.φ x.val.val := fun x ↦ by
    have hne1 : M.φ x.val.val ≠ M.α d := fun h ↦ x.val.property (M.φ.injective (h.trans hφd.symm))
    have hne2 : M.φ (M.α d) ≠ M.α d := fun h ↦
      M.α_no_fix d (M.φ.injective (h.trans hφd.symm))
    by_cases h : M.φ x.val.val = d
    · simp only [h, ↓reduceIte]; exact deleteEdge_φ_of_eq_d M d x h hne2
    · simp only [h, ↓reduceIte]; exact deleteEdge_φ_eq_of_ne M d x h hne1
  have hφ_sc : ∀ x y : M'.Dart,
      M'.φ.SameCycle x y ↔ M.φ.SameCycle x.val.val y.val.val := fun x y ↦ by
    have hdel_sc : M'.φ.SameCycle x y ↔
        (M.φ * Equiv.swap d (M.α d)).SameCycle x.val.val y.val.val :=
      deleteEdge_φ_sameCycle_iff M d x y
    rw [hdel_sc]
    let ψ := M.φ * Equiv.swap d (M.α d)
    let p := puncturePerm M.φ (M.α d)
    have hstep : ∀ u : {z : M.Dart // z ≠ M.α d}, ψ u.val = (p u).val := fun u ↦ by
      rw [puncturePerm_val_apply]
      by_cases hu : u.val = d
      · have hψ : ψ u.val = M.φ (M.α d) := by simp [ψ, hu, Equiv.Perm.mul_apply]
        have hφu : M.φ u.val = M.α d := by rw [hu, hφd]
        simp only [hψ, hφu, ↓reduceIte]
      · have hψ : ψ u.val = M.φ u.val := by
          simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu u.property]
        have hφu : M.φ u.val ≠ M.α d := fun h ↦ hu (M.φ.injective (h.trans hφd.symm))
        simp only [hψ, hφu, ↓reduceIte]
    have hpow : ∀ (k : ℕ) (u : {z : M.Dart // z ≠ M.α d}), (ψ ^ k) u.val = ((p ^ k) u).val := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u; rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, pow_succ', Equiv.Perm.mul_apply]
    have hψ_iff : ψ.SameCycle x.val.val y.val.val ↔
        p.SameCycle ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩ := by
      rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
      · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((hpow k ⟨x.val.val, x.property⟩).symm.trans hk)⟩
      · rintro ⟨k, hk⟩; exact ⟨k, (hpow k _).trans (congrArg Subtype.val hk)⟩
    rw [hψ_iff, sameCycle_puncturePerm_iff]
  have hiso' : IsEmpty M'.Iso := CombMap.dropIso_isEmpty_iso _
  have hF_le : M'.numFaces ≤ M.numFaces := by
    rw [numFaces_eq_card_quot M' hiso', numFaces_eq_card_quot M hiso]
    refine Fintype.card_le_of_injective
      (Quotient.lift (fun x : M'.Dart ↦ faceOf M x.val.val) fun x y h ↦
        Quotient.sound ((hφ_sc x y).mp h)) ?_
    intro f g hfg
    exact Quotient.inductionOn₂ f g
      (fun x y h ↦ Quotient.sound ((hφ_sc x y).mpr (Quotient.exact h))) hfg
  exact ⟨hiso', hconn', hpl', deleteEdge_card_dart M d, hF_le, hφ_val, hφ_sc⟩

/-- Orbit and step formulas for `M.swapSigma d (M.φ (M.φ d))`, splitting `{d, M.φ d}` into
a 2-gon and short-circuiting the remainder of `faceOf M d`. -/
private lemma swapBacktrack_core (M : CombMap) (d : M.Dart) (hdd' : M.φ d ≠ d)
    (h2 : M.φ (M.φ d) ≠ d) :
    (M.swapSigma d (M.φ (M.φ d))).φ d = M.φ d ∧
      (M.swapSigma d (M.φ (M.φ d))).φ (M.φ d) = d ∧
      (∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
        (M.swapSigma d (M.φ (M.φ d))).φ x = if M.φ x = d then M.φ (M.φ d) else M.φ x) ∧
      (∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
        ¬ (M.swapSigma d (M.φ (M.φ d))).φ.SameCycle d x) ∧
      (∀ x y : M.Dart, x ≠ d → x ≠ M.φ d → y ≠ d → y ≠ M.φ d →
        ((M.swapSigma d (M.φ (M.φ d))).φ.SameCycle x y ↔ M.φ.SameCycle x y)) ∧
      (∀ x y : M.Dart,
        (M.swapSigma d (M.φ (M.φ d))).φ.SameCycle x y → M.φ.SameCycle x y) := by
  classical
  let ψ : Equiv.Perm M.Dart := Equiv.swap d (M.φ (M.φ d)) * M.φ
  have hφ : (M.swapSigma d (M.φ (M.φ d))).φ = ψ := M.swapSigma_φ d (M.φ (M.φ d))
  have hne_d'φ : M.φ d ≠ M.φ (M.φ d) := fun h ↦ hdd' (M.φ.injective h.symm)
  have h1 : ψ d = M.φ d := by
    simp only [ψ, Equiv.Perm.mul_apply]; exact Equiv.swap_apply_of_ne_of_ne hdd' hne_d'φ
  have h1' : ψ (M.φ d) = d := by
    simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hstep : ∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
      ψ x = if M.φ x = d then M.φ (M.φ d) else M.φ x := fun x _ hxd' ↦ by
    simp only [ψ, Equiv.Perm.mul_apply]
    by_cases h : M.φ x = d
    · simp only [h, Equiv.swap_apply_left, ↓reduceIte]
    · have hne2 : M.φ x ≠ M.φ (M.φ d) := fun heq ↦ hxd' (M.φ.injective heq)
      simp only [h, ↓reduceIte]; exact Equiv.swap_apply_of_ne_of_ne h hne2
  have hnot : ∀ x : M.Dart, x ≠ d → x ≠ M.φ d → ¬ ψ.SameCycle d x := by
    intro x hxd hxd' hsc
    rcases (sameCycle_iff_exists_nat_pow ψ d x).mp hsc with ⟨k, rfl⟩
    have hmem : ∀ n : ℕ, (ψ ^ n) d = d ∨ (ψ ^ n) d = M.φ d := by
      intro n; induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih with h | h <;> rw [h]
        · right; exact h1
        · left; exact h1'
    rcases hmem k with h | h
    · exact hxd h
    · exact hxd' h
  let p₁ := puncturePerm M.φ d
  let d'sub : {z : M.Dart // z ≠ d} := ⟨M.φ d, hdd'⟩
  let p₂ := puncturePerm p₁ d'sub
  have hp2 : ∀ u : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub},
      ψ u.val.val = (p₂ u).val.val := fun u ↦ by
    have hu1 : u.val.val ≠ d := u.val.property
    have hu2 : u.val.val ≠ M.φ d := fun h ↦ u.property (Subtype.ext h)
    rw [hstep u.val.val hu1 hu2, puncturePerm_val_apply]
    have hp1_d' : (p₁ d'sub).val = M.φ (M.φ d) := by
      rw [puncturePerm_val_apply]; simp only [d'sub, h2, ↓reduceIte]
    by_cases h : M.φ u.val.val = d
    · have hpeq : p₁ u.val = d'sub :=
        Subtype.ext (by rw [puncturePerm_val_apply]; simp only [h, ↓reduceIte]; rfl)
      simp only [h, hpeq, ↓reduceIte, hp1_d']
    · have hpne : p₁ u.val ≠ d'sub := fun heq ↦ hu1 (M.φ.injective (by
        have hv := congrArg Subtype.val heq; rw [puncturePerm_val_apply] at hv
        simp only [h, ↓reduceIte] at hv; exact hv))
      simp only [h, hpne, ↓reduceIte]; rw [puncturePerm_val_apply]; simp only [h, ↓reduceIte]
  have hpow : ∀ (k : ℕ) (u : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub}),
      (ψ ^ k) u.val.val = ((p₂ ^ k) u).val.val := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro u; rw [pow_succ', Equiv.Perm.mul_apply, ih, hp2, pow_succ', Equiv.Perm.mul_apply]
  have hsc : ∀ x y : M.Dart, x ≠ d → x ≠ M.φ d → y ≠ d → y ≠ M.φ d →
      (ψ.SameCycle x y ↔ M.φ.SameCycle x y) := by
    intro x y hx1 hx2 hy1 hy2
    let ux : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub} :=
      ⟨⟨x, hx1⟩, fun h ↦ hx2 (congrArg Subtype.val h)⟩
    let uy : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub} :=
      ⟨⟨y, hy1⟩, fun h ↦ hy2 (congrArg Subtype.val h)⟩
    have hiff : ψ.SameCycle x y ↔ p₂.SameCycle ux uy := by
      rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
      · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (Subtype.ext ((hpow k ux).symm.trans hk))⟩
      · rintro ⟨k, hk⟩; exact ⟨k, (hpow k ux).trans (congrArg (fun z ↦ z.val.val) hk)⟩
    rw [hiff, sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]
  have hdd'_sc : ψ.SameCycle d (M.φ d) :=
    (sameCycle_iff_exists_nat_pow ψ d (M.φ d)).mpr ⟨1, by rw [pow_one]; exact h1⟩
  have hdd'_φ : M.φ.SameCycle d (M.φ d) :=
    (sameCycle_iff_exists_nat_pow M.φ d (M.φ d)).mpr ⟨1, by rw [pow_one]⟩
  have hsub : ∀ x y : M.Dart, ψ.SameCycle x y → M.φ.SameCycle x y := by
    intro x y hxy
    by_cases hx : x = d ∨ x = M.φ d
    · have hdx : ψ.SameCycle d x := by
        rcases hx with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact hdd'_sc
      have hdy : ψ.SameCycle d y := hdx.trans hxy
      have hy : y = d ∨ y = M.φ d := by
        by_contra h; push Not at h; exact hnot y h.1 h.2 hdy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact hdd'_φ
      · exact hdd'_φ.symm
      · exact Equiv.Perm.SameCycle.refl _ _
    · push Not at hx
      have hy : y ≠ d ∧ y ≠ M.φ d := ⟨fun h ↦ hnot x hx.1 hx.2 (h ▸ hxy.symm),
        fun h ↦ hnot x hx.1 hx.2 (hdd'_sc.trans (h ▸ hxy.symm))⟩
      exact (hsc x y hx.1 hx.2 hy.1 hy.2).mp hxy
  rw [hφ]; exact ⟨h1, h1', hstep, hnot, hsc, hsub⟩

/-- Planar invariants of `M.swapSigma d (M.φ (M.φ d))` when `d` and `M.φ (M.φ d)` lie in
distinct vertices. -/
private lemma swapBacktrack_connected (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2)
    (d : M.Dart) (h2 : M.φ (M.φ d) ≠ d) (hnotσ : ¬ M.σ.SameCycle d (M.φ (M.φ d))) :
    IsEmpty (M.swapSigma d (M.φ (M.φ d))).Iso ∧
      (M.swapSigma d (M.φ (M.φ d))).numComps = 1 ∧
      (M.swapSigma d (M.φ (M.φ d))).eulerChar = 2 ∧
      (M.swapSigma d (M.φ (M.φ d))).numFaces = M.numFaces + 1 := by
  have hscφ : M.φ.SameCycle d (M.φ (M.φ d)) :=
    (sameCycle_iff_exists_nat_pow M.φ d (M.φ (M.φ d))).mpr
      ⟨2, by simp [pow_succ', Equiv.Perm.mul_apply]⟩
  have hV := M.swapSigma_numVerts_of_not_sameCycle hnotσ
  have hE := M.swapSigma_numEdges d (M.φ (M.φ d))
  have hF := M.swapSigma_numFaces_of_sameCycle hscφ (Ne.symm h2)
  have hV1 : 1 ≤ M.numVerts := by
    have hpos : 0 < Nat.card (Quotient (orbitSetoid M.σ)) :=
      Nat.card_pos_iff.mpr ⟨⟨Quotient.mk (orbitSetoid M.σ) d⟩, inferInstance⟩
    change 1 ≤ numCycles M.σ + Fintype.card M.Iso
    rw [numCycles_def]; omega
  have hχ : (M.swapSigma d (M.φ (M.φ d))).eulerChar = 2 := by
    have h1 : (M.swapSigma d (M.φ (M.φ d))).eulerChar =
        ((M.swapSigma d (M.φ (M.φ d))).numVerts : ℤ) -
        ((M.swapSigma d (M.φ (M.φ d))).numEdges : ℤ) +
        ((M.swapSigma d (M.φ (M.φ d))).numFaces : ℤ) := rfl
    have h2' : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
    omega
  have hall : ∀ x y : (M.swapSigma d (M.φ (M.φ d))).Dart,
      (M.swapSigma d (M.φ (M.φ d))).compSetoid.r x y := fun x y ↦
    M.swapSigma_comp_of_not_sameCycle hnotσ x y (compSetoid_all M hiso hconn x y)
  have hsub : Subsingleton (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (hall x y)⟩
  have hle1 : Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  have hpos1 : 0 < Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) :=
    Nat.card_pos_iff.mpr
      ⟨⟨Quotient.mk (M.swapSigma d (M.φ (M.φ d))).compSetoid d⟩, inferInstance⟩
  have hi0 : Fintype.card (M.swapSigma d (M.φ (M.φ d))).Iso = 0 := @Fintype.card_eq_zero _ _ hiso
  have hconn₁ : (M.swapSigma d (M.φ (M.φ d))).numComps = 1 := by
    change Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) +
      Fintype.card (M.swapSigma d (M.φ (M.φ d))).Iso = 1
    omega
  exact ⟨hiso, hconn₁, hχ, hF⟩

/-- Strict dart and face count decrease when restricting a 2-component map `M₁` to one
component. -/
private lemma restrictComp_card_lt (M₁ : CombMap) (hiso₁ : IsEmpty M₁.Iso)
    {c₀ c₁ : M₁.Dart} (hsep : ¬ M₁.compSetoid.r c₁ c₀) :
    Fintype.card (M₁.restrictComp c₀).Dart < Fintype.card M₁.Dart ∧
      (M₁.restrictComp c₀).numFaces < M₁.numFaces := by
  classical
  set C := M₁.restrictComp c₀
  have hD : Fintype.card C.Dart < Fintype.card M₁.Dart :=
    card_lt_of_inj_not_surj Subtype.val Subtype.val_injective c₁ (fun x hx ↦ hsep (hx ▸ x.property))
  let projF : Quotient (orbitSetoid C.φ) → Quotient (orbitSetoid M₁.φ) :=
    Quotient.lift (fun x : C.Dart ↦ faceOf M₁ x.val)
      (fun x y h ↦ Quotient.sound ((M₁.restrictComp_φ_sameCycle c₀ x y).mp h))
  have hinj : Function.Injective projF := fun f g hfg ↦
    Quotient.inductionOn₂ f g (fun x y h ↦
      Quotient.sound ((M₁.restrictComp_φ_sameCycle c₀ x y).mpr (Quotient.exact h))) hfg
  have hmiss : ∀ f, projF f ≠ faceOf M₁ c₁ := fun f hf ↦
    Quotient.inductionOn f (fun x hx ↦
      hsep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
        (comp_of_sameCycle_φ M₁ (Quotient.exact hx))) x.property)) hf
  have hF : C.numFaces < M₁.numFaces := by
    rw [numFaces_eq_card_quot C (M₁.restrictComp_isEmpty_iso c₀),
      numFaces_eq_card_quot M₁ hiso₁]
    exact card_lt_of_inj_not_surj projF hinj (faceOf M₁ c₁) hmiss
  exact ⟨hD, hF⟩

/-- If an edge `{d, M.α d}` is closed under `M.σ` in a connected map, every dart is `d` or
`M.α d`. -/
private lemma dart_eq_or_α_of_closed (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (d : M.Dart)
    (hσ1 : M.σ d = d ∨ M.σ d = M.α d) (hσ2 : M.σ (M.α d) = d ∨ M.σ (M.α d) = M.α d)
    (z : M.Dart) : z = d ∨ z = M.α d := by
  have hσ_mem : ∀ u, (u = d ∨ u = M.α d) → (M.σ u = d ∨ M.σ u = M.α d) := by
    rintro u (rfl | rfl)
    · exact hσ1
    · exact hσ2
  have hσ_pre : ∀ u, (M.σ u = d ∨ M.σ u = M.α d) → (u = d ∨ u = M.α d) := by
    intro u hu
    rcases hσ1 with h1 | h1 <;> rcases hσ2 with h2 | h2
    · exact False.elim (M.α_no_fix d (M.σ.injective (h1.trans h2.symm)).symm)
    · rcases hu with h | h
      · exact Or.inl (M.σ.injective (h.trans h1.symm))
      · exact Or.inr (M.σ.injective (h.trans h2.symm))
    · rcases hu with h | h
      · exact Or.inr (M.σ.injective (h.trans h2.symm))
      · exact Or.inl (M.σ.injective (h.trans h1.symm))
    · exact False.elim (M.α_no_fix d (M.σ.injective (h1.trans h2.symm)).symm)
  have hclosed : ∀ x y : M.Dart, M.compSetoid.r x y →
      ((x = d ∨ x = M.α d) ↔ (y = d ∨ y = M.α d)) := fun x y hxy ↦ by
    induction hxy with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (M.α_involution d)
        · rintro (h | h)
          · exact Or.inr (M.α.injective (h.trans (M.α_involution d).symm))
          · exact Or.inl (M.α.injective h)
      · exact ⟨hσ_mem u, hσ_pre u⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hclosed d z (compSetoid_all M hiso hconn d z)).mp (Or.inl rfl)

end ReductionHelpers

section MainSurgeries

variable {S : Type} {P : GraphicalPresentation S}

/-- R3 face-merging surgery: if `D` has an internal deck-matched edge, deleting that edge merges
the two incident interior faces into a single valid interior face, preserving `boundaryWord` and
strictly decreasing both the dart count and the interior face count. -/
theorem exists_merge_internal_match (D : ThetaDiagram P) (hnot : ¬ D.NoInternalMatch) :
    ∃ D' : ThetaDiagram P, Fintype.card D'.M.Dart < Fintype.card D.M.Dart ∧
      D'.numInteriorFaces ≤ D.numInteriorFaces ∧ D'.boundaryWord = D.boundaryWord := by
  classical
  have hnot' : ¬ ∀ d : D.M.Dart, ¬ D.IsEdgeMatch d := hnot
  push Not at hnot'
  rcases hnot' with ⟨d, hf₁, hf₂, hne, hr, τ, hmatch⟩
  have hmatch_end := D.isEdgeMatch_end_match d hf₁ hf₂ hr τ hmatch
  let f₁ := faceOf D.M d
  let f₂ := faceOf D.M (D.M.α d)
  let r₁ := D.rel f₁ hf₁
  have hr' : r₁ = D.rel f₂ hf₂ := hr
  have hmatch' : hr' ▸ D.vMap f₂ hf₂ (D.M.α d) rfl =
      P.act r₁ τ (D.vMap f₁ hf₁ (D.M.φ d) (faceOf_φ D.M d)) := hmatch
  have hmatch_end' : hr' ▸ D.vMap f₂ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) =
      P.act r₁ τ (D.vMap f₁ hf₁ d rfl) := hmatch_end
  have hdiff : ¬ D.M.φ.SameCycle d (D.M.α d) := fun h ↦ hne (Quotient.sound h)
  have hnot_pair : ¬ (D.M.σ (D.M.α d) = d ∧ D.M.σ d = D.M.α d) := fun ⟨h1, h2⟩ ↦ by
    rcases dart_eq_or_α_of_closed D.M D.hiso D.hconn d (Or.inr h2) (Or.inl h1) D.dStart with h | h
    · exact hf₁ (show faceOf D.M d = D.fExt by rw [← h]; exact D.dStart_mem)
    · exact hf₂ (show faceOf D.M (D.M.α d) = D.fExt by rw [← h]; exact D.dStart_mem)
  set M' := D.M.deleteEdge d
  have hdel := D.M.planar_deleteEdge_diffFace d (by rw [D.hpl, D.hconn]; norm_num) hdiff
  have hiso' : IsEmpty M'.Iso := deleteEdge_isEmpty_iso D.M d D.hiso
    (fun h ↦ hdiff ((sameCycle_iff_exists_nat_pow D.M.φ (D.M.α d) d).mpr
      ⟨1, by rw [pow_one, CombMap.φ_apply, D.M.α_involution, h]⟩).symm)
    (fun h ↦ hdiff ((sameCycle_iff_exists_nat_pow D.M.φ d (D.M.α d)).mpr
      ⟨1, by rw [pow_one, CombMap.φ_apply, h]⟩)) hnot_pair
  have hmul_swap : D.M.φ * Equiv.swap d (D.M.α d) =
      Equiv.swap (D.M.φ d) (D.M.φ (D.M.α d)) * D.M.φ := by
    ext z; simp only [Equiv.Perm.mul_apply]
    by_cases h1 : z = d
    · subst h1; simp
    · by_cases h2 : z = D.M.α d
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (D.M.φ.injective h))
            (fun h ↦ h2 (D.M.φ.injective h))]
  have hsc_M' : ∀ x y : M'.Dart, M'.φ.SameCycle x y ↔
      D.M.φ.SameCycle x.val.val y.val.val ∨
      (faceOf D.M x.val.val = f₁ ∧ faceOf D.M y.val.val = f₂) ∨
      (faceOf D.M x.val.val = f₂ ∧ faceOf D.M y.val.val = f₁) := fun x y ↦ by
    have h1 : M'.φ.SameCycle x y ↔ (D.M.φ * Equiv.swap d (D.M.α d)).SameCycle x.val.val y.val.val :=
      deleteEdge_φ_sameCycle_iff D.M d x y
    rw [h1, hmul_swap, sameCycle_swap_mul_iff_of_not_sameCycle D.M.φ (fun h ↦ hdiff
      ((faceOf_eq_iff D.M d (D.M.α d)).mp
        ((faceOf_φ D.M d).symm.trans ((Quotient.sound h).trans (faceOf_φ D.M (D.M.α d))))))]
    have hf1_iff : ∀ z, D.M.φ.SameCycle z (D.M.φ d) ↔ faceOf D.M z = f₁ := fun z ↦ by
      rw [← faceOf_eq_iff, faceOf_φ]
    have hf2_iff : ∀ z, D.M.φ.SameCycle z (D.M.φ (D.M.α d)) ↔ faceOf D.M z = f₂ :=
      fun z ↦ by rw [← faceOf_eq_iff, faceOf_φ]
    simp only [hf1_iff, hf2_iff]
  let origF : M'.Dart → Quotient (orbitSetoid D.M.φ) := fun x ↦
    if faceOf D.M x.val.val = f₂ then f₁ else faceOf D.M x.val.val
  have horig_inv : ∀ x y : M'.Dart, M'.φ.SameCycle x y → origF x = origF y := by
    intro x y hxy
    rcases (hsc_M' x y).mp hxy with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hf_eq : faceOf D.M x.val.val = faceOf D.M y.val.val := Quotient.sound h
      simp only [origF, hf_eq]
    · simp only [origF, hx, hy, ite_self, ↓reduceIte]
    · simp only [origF, hx, hy, ite_self, ↓reduceIte]
  let projF : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift origF horig_inv
  have hproj_inj : Function.Injective projF := fun f g hfg ↦
    Quotient.inductionOn₂ f g (fun x y h ↦ Quotient.sound ((hsc_M' x y).mpr (by
      change origF x = origF y at h; dsimp only [origF] at h
      by_cases hx : faceOf D.M x.val.val = f₂ <;> by_cases hy : faceOf D.M y.val.val = f₂
      · exact Or.inl ((faceOf_eq_iff D.M _ _).mp (hx.trans hy.symm))
      · simp only [hx, hy, ↓reduceIte] at h; exact Or.inr (Or.inr ⟨hx, h.symm⟩)
      · simp only [hx, hy, ↓reduceIte] at h; exact Or.inr (Or.inl ⟨h, hy⟩)
      · simp only [hx, hy, ↓reduceIte] at h; exact Or.inl ((faceOf_eq_iff D.M _ _).mp h)))) hfg
  have hdStart_ne : D.dStart ≠ d ∧ D.dStart ≠ D.M.α d :=
    ⟨fun h ↦ hf₁ (show faceOf D.M d = D.fExt by rw [← h]; exact D.dStart_mem),
     fun h ↦ hf₂ (show faceOf D.M (D.M.α d) = D.fExt by rw [← h]; exact D.dStart_mem)⟩
  let dStart' : M'.Dart := ⟨⟨D.dStart, hdStart_ne.1⟩, hdStart_ne.2⟩
  let fExt' := faceOf M' dStart'
  have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ D.fExt := fun f hf heq ↦
    Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound ((hsc_M' x dStart').mpr
      (Or.inl (by
        change origF x = D.fExt at heqx; dsimp only [origF] at heqx
        have hx2 : faceOf D.M x.val.val ≠ f₂ := fun h ↦
          hf₁ (by simp only [h, ↓reduceIte] at heqx; exact heqx)
        simp only [hx2, ↓reduceIte] at heqx
        exact (faceOf_eq_iff D.M x.val.val D.dStart).mp (heqx.trans D.dStart_mem.symm)))))) hf heq
  let vMerged : ∀ x : M'.Dart, faceOf D.M x.val.val = f₁ ∨ faceOf D.M x.val.val = f₂ → P.V r₁ :=
    fun x hx ↦ if h2 : faceOf D.M x.val.val = f₂ then
      P.act r₁ τ⁻¹ (hr' ▸ D.vMap f₂ hf₂ x.val.val h2)
    else D.vMap f₁ hf₁ x.val.val (hx.resolve_right h2)
  have hact_cancel : ∀ v : P.V r₁, P.act r₁ τ⁻¹ (P.act r₁ τ v) = v := fun v ↦ by
    rw [← P.act_mul, inv_mul_cancel, P.act_one]
  have hvm_step : ∀ (x : M'.Dart) (hx : faceOf D.M x.val.val = f₁ ∨ faceOf D.M x.val.val = f₂)
      (hφx : faceOf D.M (M'.φ x).val.val = f₁ ∨ faceOf D.M (M'.φ x).val.val = f₂),
      P.adj r₁ (vMerged x hx) (vMerged (M'.φ x) hφx) ∧
      P.lbl r₁ (vMerged x hx) (vMerged (M'.φ x) hφx) = D.lbl x.val.val := by
    intro x hx hφx
    by_cases hx2 : faceOf D.M x.val.val = f₂
    · have hne_d : D.M.φ x.val.val ≠ d := fun h ↦
        hne ((hx2.symm.trans (faceOf_φ D.M x.val.val).symm).trans (by rw [h])).symm
      have hvm1 : vMerged x hx = P.act r₁ τ⁻¹ (hr' ▸ D.vMap f₂ hf₂ x.val.val hx2) := by
        simp only [vMerged, hx2, ↓reduceDIte]
      have hvm2 : vMerged (M'.φ x) hφx = P.act r₁ τ⁻¹ (hr' ▸
          D.vMap f₂ hf₂ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx2)) := by
        by_cases hαx : D.M.φ x.val.val = D.M.α d
        · by_cases hφd : D.M.φ d = d
          · have hαne : D.M.α d ≠ d := D.M.α_no_fix d
            have hval : (M'.φ x).val.val = D.M.φ (D.M.α d) := by
              have h0 : (M'.φ x).val.val = _ := deleteEdge_φ_val D.M d x
              simp only [hαx, hαne, hφd, ↓reduceIte] at h0; exact h0
            have h2' : faceOf D.M (M'.φ x).val.val = f₂ :=
              by rw [hval]; exact faceOf_φ D.M (D.M.α d)
            simp only [vMerged, h2', ↓reduceDIte]; congr 1
            have hv1 : D.vMap f₂ hf₂ (M'.φ x).val.val h2' =
                D.vMap f₂ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) :=
              vMap_congr D hf₂ hval _ _
            have hv2 : hr' ▸ D.vMap f₂ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) =
                hr' ▸ D.vMap f₂ hf₂ (D.M.α d) rfl :=
              hmatch_end'.trans ((congrArg (P.act r₁ τ)
                (vMap_congr D hf₁ hφd.symm rfl (faceOf_φ D.M d))).trans hmatch'.symm)
            have hv3 : D.vMap f₂ hf₂ (D.M.α d) rfl =
                D.vMap f₂ hf₂ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx2) :=
              vMap_congr D hf₂ hαx.symm _ _
            exact (congrArg (fun v ↦ hr' ▸ v) hv1).trans
              (hv2.trans (congrArg (fun v ↦ hr' ▸ v) hv3))
          · have hval : (M'.φ x).val.val = D.M.φ d := deleteEdge_φ_of_eq_ad D.M d x hαx hφd
            have h1' : faceOf D.M (M'.φ x).val.val = f₁ := by rw [hval]; exact faceOf_φ D.M d
            have hne2' : faceOf D.M (M'.φ x).val.val ≠ f₂ := h1'.symm ▸ hne
            simp only [vMerged, hne2', ↓reduceDIte]
            have hv1 : D.vMap f₁ hf₁ (M'.φ x).val.val (hφx.resolve_right hne2') =
                D.vMap f₁ hf₁ (D.M.φ d) (faceOf_φ D.M d) := vMap_congr D hf₁ hval _ _
            have hv3 : D.vMap f₂ hf₂ (D.M.α d) rfl =
                D.vMap f₂ hf₂ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx2) :=
              vMap_congr D hf₂ hαx.symm _ _
            exact hv1.trans ((hact_cancel _).symm.trans
              ((congrArg (P.act r₁ τ⁻¹) hmatch'.symm).trans
                (congrArg (fun v ↦ P.act r₁ τ⁻¹ (hr' ▸ v)) hv3)))
        · have hval : (M'.φ x).val.val = D.M.φ x.val.val := deleteEdge_φ_eq_of_ne D.M d x hne_d hαx
          have h2' : faceOf D.M (M'.φ x).val.val = f₂ := by
            rw [hval]; exact (faceOf_φ D.M x.val.val).trans hx2
          simp only [vMerged, h2', ↓reduceDIte]; congr 1
          exact congrArg (fun v ↦ hr' ▸ v) (vMap_congr D hf₂ hval _ _)
      rw [hvm1, hvm2]
      have ha := act_inv_adj_lbl hr' τ (D.vMap_adj f₂ hf₂ x.val.val hx2)
      exact ⟨ha.1, ha.2.trans (D.vMap_lbl f₂ hf₂ x.val.val hx2)⟩
    · have hx1 : faceOf D.M x.val.val = f₁ := hx.resolve_right hx2
      have hne_ad : D.M.φ x.val.val ≠ D.M.α d := fun h ↦
        hne ((hx1.symm.trans (faceOf_φ D.M x.val.val).symm).trans (by rw [h]))
      have hvm1 : vMerged x hx = D.vMap f₁ hf₁ x.val.val hx1 := by
        simp only [vMerged, hx2, ↓reduceDIte]
      have hvm2 : vMerged (M'.φ x) hφx =
          D.vMap f₁ hf₁ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx1) := by
        by_cases hdx : D.M.φ x.val.val = d
        · by_cases hφad : D.M.φ (D.M.α d) = D.M.α d
          · have hφd_ne : D.M.φ d ≠ d := fun h ↦ hnot_pair
              ⟨by rwa [CombMap.φ_apply] at h,
               by rw [CombMap.φ_apply, D.M.α_involution] at hφad; exact hφad⟩
            have hval : (M'.φ x).val.val = D.M.φ d := by
              have h0 : (M'.φ x).val.val = _ := deleteEdge_φ_val D.M d x
              simp only [hdx, hφad, hφd_ne, ↓reduceIte] at h0; exact h0
            have h1' : faceOf D.M (M'.φ x).val.val = f₁ := by rw [hval]; exact faceOf_φ D.M d
            have hne2' : faceOf D.M (M'.φ x).val.val ≠ f₂ := h1'.symm ▸ hne
            simp only [vMerged, hne2', ↓reduceDIte]
            have hv1 : D.vMap f₁ hf₁ (M'.φ x).val.val (hφx.resolve_right hne2') =
                D.vMap f₁ hf₁ (D.M.φ d) (faceOf_φ D.M d) := vMap_congr D hf₁ hval _ _
            have hv_eq : D.vMap f₁ hf₁ (D.M.φ d) (faceOf_φ D.M d) =
                D.vMap f₁ hf₁ d rfl := by
              have haq : P.act r₁ τ (D.vMap f₁ hf₁ (D.M.φ d) (faceOf_φ D.M d)) =
                  P.act r₁ τ (D.vMap f₁ hf₁ d rfl) :=
                hmatch'.symm.trans ((congrArg (fun v ↦ hr' ▸ v)
                  (vMap_congr D hf₂ hφad.symm rfl (faceOf_φ D.M (D.M.α d)))).trans hmatch_end')
              rw [← hact_cancel (D.vMap f₁ hf₁ (D.M.φ d) _), haq, hact_cancel]
            have hv3 : D.vMap f₁ hf₁ d rfl =
                D.vMap f₁ hf₁ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx1) :=
              vMap_congr D hf₁ hdx.symm _ _
            exact hv1.trans (hv_eq.trans hv3)
          · have hval : (M'.φ x).val.val = D.M.φ (D.M.α d) :=
              deleteEdge_φ_of_eq_d D.M d x hdx hφad
            have h2' : faceOf D.M (M'.φ x).val.val = f₂ :=
              by rw [hval]; exact faceOf_φ D.M (D.M.α d)
            simp only [vMerged, h2', ↓reduceDIte]
            have hv1 : D.vMap f₂ hf₂ (M'.φ x).val.val h2' =
                D.vMap f₂ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) :=
              vMap_congr D hf₂ hval _ _
            have hv3 : D.vMap f₁ hf₁ d rfl =
                D.vMap f₁ hf₁ (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx1) :=
              vMap_congr D hf₁ hdx.symm _ _
            exact (congrArg (fun v ↦ P.act r₁ τ⁻¹ (hr' ▸ v)) hv1).trans
              ((congrArg (P.act r₁ τ⁻¹) hmatch_end').trans ((hact_cancel _).trans hv3))
        · have hval : (M'.φ x).val.val = D.M.φ x.val.val := deleteEdge_φ_eq_of_ne D.M d x hdx hne_ad
          have h1' : faceOf D.M (M'.φ x).val.val = f₁ := by
            rw [hval]; exact (faceOf_φ D.M x.val.val).trans hx1
          have hne2' : faceOf D.M (M'.φ x).val.val ≠ f₂ := h1'.symm ▸ hne
          simp only [vMerged, hne2', ↓reduceDIte]; exact vMap_congr D hf₁ hval _ _
      rw [hvm1, hvm2]; exact ⟨D.vMap_adj f₁ hf₁ x.val.val hx1, D.vMap_lbl f₁ hf₁ x.val.val hx1⟩
  have hmem12 : ∀ (x : M'.Dart), origF x = f₁ →
      faceOf D.M x.val.val = f₁ ∨ faceOf D.M x.val.val = f₂ := fun x hx ↦ by
    dsimp only [origF] at hx; by_cases h : faceOf D.M x.val.val = f₂
    · exact Or.inr h
    · simp only [h, ↓reduceIte] at hx; exact Or.inl hx
  have horig_of_ne : ∀ (g : Quotient (orbitSetoid D.M.φ)) (x : M'.Dart),
      origF x = g → g ≠ f₁ → faceOf D.M x.val.val = g := fun g x hx hg ↦ by
    dsimp only [origF] at hx
    have h2 : faceOf D.M x.val.val ≠ f₂ := fun h ↦
      hg (hx.symm.trans (by simp only [h, ↓reduceIte]))
    simp only [h2, ↓reduceIte] at hx; exact hx
  let vOf : ∀ (g : Quotient (orbitSetoid D.M.φ)) (hg : g ≠ D.fExt) (x : M'.Dart),
      origF x = g → P.V (D.rel g hg) := fun g hg x hx ↦
    if h1 : g = f₁ then h1 ▸ vMerged x (hmem12 x (hx.trans h1))
    else D.vMap g hg x.val.val (horig_of_ne g x hx h1)
  have hv_step : ∀ (g : Quotient (orbitSetoid D.M.φ)) (hg : g ≠ D.fExt) (x : M'.Dart)
      (hx : origF x = g) (hx' : origF (M'.φ x) = g),
      P.adj (D.rel g hg) (vOf g hg x hx) (vOf g hg (M'.φ x) hx') ∧
      P.lbl (D.rel g hg) (vOf g hg x hx) (vOf g hg (M'.φ x) hx') = D.lbl x.val.val := by
    intro g hg x hx hx'
    by_cases h1 : g = f₁
    · subst h1; simp only [vOf, ↓reduceDIte]
      exact hvm_step x (hmem12 x hx) (hmem12 (M'.φ x) hx')
    · have hx_eq := horig_of_ne g x hx h1
      have hφ_eq : (M'.φ x).val.val = D.M.φ x.val.val := deleteEdge_φ_eq_of_ne D.M d x
        (fun h ↦ h1 (hx_eq.symm.trans ((faceOf_φ D.M x.val.val).symm.trans (by rw [h]))))
        (fun h ↦ by
          have hx2 : faceOf D.M x.val.val = f₂ := (faceOf_φ D.M x.val.val).symm.trans (by rw [h])
          exact h1 (hx.symm.trans (by simp only [origF, hx2, ↓reduceIte])))
      simp only [vOf, h1, ↓reduceDIte]
      rw [vMap_congr D hg hφ_eq _ ((faceOf_φ D.M x.val.val).trans hx_eq)]
      exact ⟨D.vMap_adj g hg x.val.val hx_eq, D.vMap_lbl g hg x.val.val hx_eq⟩
  let D' : ThetaDiagram P :=
    { M := M', hiso := hiso', hconn := by rw [hdel.1, D.hconn]
      hpl := by rw [hdel.2, hdel.1, D.hconn]; norm_num
      fExt := fExt', dStart := dStart', dStart_mem := rfl
      lbl := fun x ↦ D.lbl x.val.val, lbl_α := fun x ↦ D.lbl_α x.val.val
      rel := fun f hf ↦ D.rel (projF f) (hproj_ne f hf)
      vMap := fun f hf x hx ↦ vOf (projF f) (hproj_ne f hf) x (by rw [← hx]; rfl)
      vMap_adj := fun f hf x hx ↦ (hv_step (projF f) (hproj_ne f hf) x
        (by rw [← hx]; rfl) (by rw [← (faceOf_φ M' x).trans hx]; rfl)).1
      vMap_lbl := fun f hf x hx ↦ (hv_step (projF f) (hproj_ne f hf) x
        (by rw [← hx]; rfl) (by rw [← (faceOf_φ M' x).trans hx]; rfl)).2 }
  have hF_le : D'.numInteriorFaces ≤ D.numInteriorFaces := by
    have hF_lt : M'.numFaces < D.M.numFaces := by
      rw [numFaces_eq_card_quot M' hiso', numFaces_eq_card_quot D.M D.hiso]
      exact card_lt_of_inj_not_surj projF hproj_inj f₂ (fun f hf ↦
        Quotient.inductionOn f (fun x hx ↦ by
          change origF x = f₂ at hx; dsimp only [origF] at hx
          by_cases h2 : faceOf D.M x.val.val = f₂
          · simp only [h2, ↓reduceIte] at hx; exact hne hx
          · simp only [h2, ↓reduceIte] at hx) hf)
    change M'.numFaces - 1 ≤ D.M.numFaces - 1; omega
  have horb := same_orbit_of_agree D.M.φ M'.φ (fun x : M'.Dart ↦ x.val.val)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) D.dStart dStart' rfl (fun k ih ↦ by
      have hmem : faceOf D.M (((M'.φ ^ k) dStart').val.val) = D.fExt := by
        rw [ih, faceOf_pow_φ]; exact D.dStart_mem
      have h1 : D.M.φ (((M'.φ ^ k) dStart').val.val) ≠ d := fun h ↦
        hf₁ (show faceOf D.M d = D.fExt by rw [← h]; exact (faceOf_φ D.M _).trans hmem)
      have h2 : D.M.φ (((M'.φ ^ k) dStart').val.val) ≠ D.M.α d := fun h ↦
        hf₂ (show faceOf D.M (D.M.α d) = D.fExt by
          rw [← h]; exact (faceOf_φ D.M _).trans hmem)
      exact deleteEdge_φ_eq_of_ne D.M d _ h1 h2)
  have hcard : Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
    have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := deleteEdge_card_dart D.M d
    change Fintype.card M'.Dart < _; omega
  refine ⟨D', hcard, hF_le, List.ext_getElem ?_ fun i h1 _ ↦ ?_⟩
  · rw [D'.boundaryWord_length, D.boundaryWord_length]; exact horb.2
  · rw [D'.boundaryWord_getElem h1, D.boundaryWord_getElem]; exact congrArg D.lbl (horb.1 i)

/-- Exterior backtrack folding: if `D.boundaryWord` is not freely reduced and evaluates to a
non-identity element of `FreeGroup S`, there exists a strictly smaller diagram with the same
evaluated boundary element and no more interior faces. -/
theorem exists_fold_exterior_backtrack (D : ThetaDiagram P)
    (hnot : ¬ IsReducedWord D.boundaryWord) (hne1 : evalWord D.boundaryWord ≠ 1) :
    ∃ D' : ThetaDiagram P, Fintype.card D'.M.Dart < Fintype.card D.M.Dart ∧
      D'.numInteriorFaces ≤ D.numInteriorFaces ∧
      evalWord D'.boundaryWord = evalWord D.boundaryWord := by
  classical
  rw [isReducedWord_def] at hnot; push Not at hnot
  rcases hnot with ⟨i, hi_w, hbt_w⟩
  set L := cycleLen D.M.φ D.dStart
  have hi : i + 1 < L := by rwa [D.boundaryWord_length] at hi_w
  set d := (D.M.φ ^ i) D.dStart
  set d' := D.M.φ d
  have hd'_pow : d' = (D.M.φ ^ (i + 1)) D.dStart := by rw [pow_succ', Equiv.Perm.mul_apply]
  have hd2_pow : D.M.φ d' = (D.M.φ ^ (i + 2)) D.dStart := by
    rw [pow_succ', Equiv.Perm.mul_apply, ← hd'_pow]
  have hbt : D.lbl d' = flipLetter (D.lbl d) := by
    rw [D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega),
      D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega)] at hbt_w
    rwa [← hd'_pow] at hbt_w
  have hdd' : d' ≠ d := fun h ↦ ne_flipLetter (D.lbl d) (h ▸ hbt)
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hL2 : L = 2 := by omega
    have hi0 : i = 0 := by omega
    have hw_len : D.boundaryWord.length = 2 := by rw [D.boundaryWord_length]; exact hL2
    have hw_eq : D.boundaryWord = [D.boundaryWord[0]'(by omega), D.boundaryWord[1]'(by omega)] :=
      List.ext_getElem (by simp [hw_len]) fun k h1 _ ↦ by
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;> rfl
    have h10 : D.boundaryWord[1]'(by omega) = flipLetter (D.boundaryWord[0]'(by omega)) := by
      have h0 := hbt_w; simp only [hi0, Nat.zero_add] at h0; exact h0
    have hev : evalWord D.boundaryWord = 1 := by
      rw [hw_eq, show [_, _] = [D.boundaryWord[0]'(by omega)] ++ [D.boundaryWord[1]'(by omega)]
        from rfl, evalWord_append, evalWord_singleton, evalWord_singleton, h10,
        evalLetter_flipLetter, mul_inv_cancel]
    exact hne1 hev
  have h2 : D.M.φ d' ≠ d := by
    intro h
    have hcl_d : cycleLen D.M.φ d = L := (cycleLen_of_sameCycle D.M.φ
      ((sameCycle_iff_exists_nat_pow D.M.φ D.dStart d).mpr ⟨i, rfl⟩)).symm
    exact cycleLen_minimal D.M.φ d (j := 2) (by omega) (by rw [hcl_d]; omega)
      (by rw [pow_succ', Equiv.Perm.mul_apply, pow_one]; exact h)
  have hmem_d : faceOf D.M d = D.fExt := by rw [faceOf_pow_φ]; exact D.dStart_mem
  have hev_td : evalWord (D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2)) =
      evalWord D.boundaryWord := evalWord_take_drop_cancel hi_w hbt_w
  let bVal : D.M.Dart := if i = 0 then (D.M.φ ^ 2) D.dStart else D.dStart
  have hinj := pow_injOn_fin_cycleLen D.M.φ D.dStart
  have hne_pow : ∀ a b : ℕ, a < L → b < L → a ≠ b →
      (D.M.φ ^ a) D.dStart ≠ (D.M.φ ^ b) D.dStart :=
    fun a b ha hb hab h ↦ hab (congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ h))
  have hb_ne : bVal ≠ d ∧ bVal ≠ d' := by
    dsimp only [bVal]; rw [hd'_pow]; split_ifs with hi0
    · subst hi0; exact ⟨hne_pow 2 0 (by omega) (by omega) (by omega),
        hne_pow 2 1 (by omega) (by omega) (by omega)⟩
    · exact ⟨by simpa using hne_pow 0 i (by omega) (by omega) (by omega),
        by simpa using hne_pow 0 (i + 1) (by omega) (by omega) (by omega)⟩
  have hb_mem : faceOf D.M bVal = D.fExt := by
    dsimp only [bVal]; split_ifs
    · rw [faceOf_pow_φ]; exact D.dStart_mem
    · exact D.dStart_mem
  by_cases hα : d' = D.M.α d
  · have hσd : D.M.σ d ≠ d := fun h ↦
      h2 (by rw [hα, CombMap.φ_apply, D.M.α_involution, h])
    have hcore := deleteSpur_core D.M D.hiso D.hconn D.hpl d hα hσd
    set M' := (D.M.deleteEdge d).dropIso
    let b₀ : M'.Dart := ⟨⟨bVal, hb_ne.1⟩, fun h ↦ hb_ne.2 (h.trans hα.symm)⟩
    let fExt' := faceOf M' b₀
    let projF : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
      Quotient.lift (fun x : M'.Dart ↦ faceOf D.M x.val.val)
        (fun x y h ↦ Quotient.sound ((hcore.2.2.2.2.2.2 x y).mp h))
    have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ D.fExt := fun f hf heq ↦
      Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound
        ((hcore.2.2.2.2.2.2 x b₀).mpr ((faceOf_eq_iff D.M x.val.val bVal).mp
          (heqx.trans hb_mem.symm))))) hf heq
    have hφ_int : ∀ x : M'.Dart,
        faceOf D.M x.val.val ≠ D.fExt → (M'.φ x).val.val = D.M.φ x.val.val := fun x hx ↦ by
      have hne_d : D.M.φ x.val.val ≠ d := fun h ↦
        hx ((faceOf_φ D.M x.val.val).symm.trans (by rw [h, hmem_d]))
      rw [hcore.2.2.2.2.2.1 x]; simp only [hne_d, ↓reduceIte]
    let D' : ThetaDiagram P :=
      { M := M', hiso := hcore.1, hconn := hcore.2.1, hpl := hcore.2.2.1
        fExt := fExt', dStart := b₀, dStart_mem := rfl
        lbl := fun x ↦ D.lbl x.val.val, lbl_α := fun x ↦ D.lbl_α x.val.val
        rel := fun f hf ↦ D.rel (projF f) (hproj_ne f hf)
        vMap := fun f hf x hx ↦ D.vMap (projF f) (hproj_ne f hf) x.val.val (by rw [← hx]; rfl)
        vMap_adj := fun f hf x hx ↦ by
          have hx' : faceOf D.M x.val.val = projF f := by rw [← hx]; rfl
          change P.adj _ _ (D.vMap _ _ (M'.φ x).val.val _)
          rw [vMap_congr D (hproj_ne f hf) (hφ_int x (hx'.symm ▸ hproj_ne f hf)) _
            ((faceOf_φ D.M x.val.val).trans hx')]
          exact D.vMap_adj (projF f) (hproj_ne f hf) x.val.val hx'
        vMap_lbl := fun f hf x hx ↦ by
          have hx' : faceOf D.M x.val.val = projF f := by rw [← hx]; rfl
          change P.lbl _ _ (D.vMap _ _ (M'.φ x).val.val _) = D.lbl x.val.val
          rw [vMap_congr D (hproj_ne f hf) (hφ_int x (hx'.symm ▸ hproj_ne f hf)) _
            ((faceOf_φ D.M x.val.val).trans hx')]
          exact D.vMap_lbl (projF f) (hproj_ne f hf) x.val.val hx' }
    have hα_pow : D.M.φ (D.M.α d) = (D.M.φ ^ (i + 2)) D.dStart := by rw [← hα, hd2_pow]
    have hsk := skipTwo_orbit D.M.φ M'.φ (fun x : M'.Dart ↦ x.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) D.dStart hi hL3
      (fun x _ _ ↦ by rw [hcore.2.2.2.2.2.1 x, hα_pow]) b₀ rfl
    have hbd : D'.boundaryWord = D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) :=
      word_eq_take_drop_of_skipTwo D M'.φ (fun x : M'.Dart ↦ x.val.val) b₀ hi hsk.1 hsk.2.1 hsk.2.2
    have hcard : Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
      have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := hcore.2.2.2.1
      change Fintype.card M'.Dart < _; omega
    have hF_le : D'.numInteriorFaces ≤ D.numInteriorFaces := by
      have h : M'.numFaces ≤ D.M.numFaces := hcore.2.2.2.2.1
      change M'.numFaces - 1 ≤ D.M.numFaces - 1; omega
    exact ⟨D', hcard, hF_le, by rw [hbd, hev_td]⟩
  · have hsw := swapBacktrack_core D.M d hdd' h2
    set M₁ := D.M.swapSigma d (D.M.φ d')
    by_cases hσ : D.M.σ.SameCycle d (D.M.φ d')
    · have hscφ : D.M.φ.SameCycle d (D.M.φ d') :=
        (sameCycle_iff_exists_nat_pow D.M.φ d (D.M.φ d')).mpr
          ⟨2, by rw [pow_succ', pow_one, Equiv.Perm.mul_apply]⟩
      have h2c := D.M.swapSigma_two_comps D.hiso D.hconn D.hpl hσ hscφ (Ne.symm h2)
      have hrc := M₁.restrictComp_eulerChar_of_two_comps D.hiso h2c.1 h2c.2.1 h2c.2.2
      set C₂ := M₁.restrictComp (D.M.φ d')
      have hsep' : ¬ M₁.compSetoid.r d (D.M.φ d') := h2c.2.2
      have hlt := restrictComp_card_lt M₁ D.hiso hsep'
      have hF₁ : M₁.numFaces = D.M.numFaces + 1 :=
        D.M.swapSigma_numFaces_of_sameCycle hscφ (Ne.symm h2)
      have hM₁_d : M₁.φ d = d' := hsw.1
      have hsc_dd' : M₁.φ.SameCycle d d' :=
        (sameCycle_iff_exists_nat_pow M₁.φ d d').mpr ⟨1, by rw [pow_one]; exact hM₁_d⟩
      have hx_ne : ∀ x : C₂.Dart, x.val ≠ d ∧ x.val ≠ d' := fun x ↦
        ⟨fun h ↦ hsep' (Eq.mp (congrArg (fun z ↦ M₁.compSetoid.r z (D.M.φ d')) h) x.property),
         fun h ↦ hsep' (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ M₁ hsc_dd')
           (Eq.mp (congrArg (fun z ↦ M₁.compSetoid.r z (D.M.φ d')) h) x.property))⟩
      have hb_in : M₁.compSetoid.r bVal (D.M.φ d') := comp_of_sameCycle_φ M₁
        ((hsw.2.2.2.2.1 bVal (D.M.φ d') hb_ne.1 hb_ne.2 h2
          (fun h ↦ hdd' (D.M.φ.injective h))).mpr
          ((faceOf_eq_iff D.M bVal (D.M.φ d')).mp
            (hb_mem.trans (show faceOf D.M (D.M.φ d') = D.fExt by
              rw [faceOf_φ, faceOf_φ, hmem_d]).symm)))
      let b₀ : C₂.Dart := ⟨bVal, hb_in⟩
      let fExt' := faceOf C₂ b₀
      let projF : Quotient (orbitSetoid C₂.φ) → Quotient (orbitSetoid D.M.φ) :=
        Quotient.lift (fun x : C₂.Dart ↦ faceOf D.M x.val) fun x y h ↦ Quotient.sound
          (hsw.2.2.2.2.2 x.val y.val ((M₁.restrictComp_φ_sameCycle _ x y).mp h))
      have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ D.fExt := fun f hf heq ↦
        Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound
          ((M₁.restrictComp_φ_sameCycle _ x b₀).mpr
            ((hsw.2.2.2.2.1 x.val bVal (hx_ne x).1 (hx_ne x).2 hb_ne.1 hb_ne.2).mpr
              ((faceOf_eq_iff D.M x.val bVal).mp (heqx.trans hb_mem.symm)))))) hf heq
      have hφ_int : ∀ x : C₂.Dart,
          faceOf D.M x.val ≠ D.fExt → (C₂.φ x).val = D.M.φ x.val := fun x hx ↦ by
        have hne_d : D.M.φ x.val ≠ d := fun h ↦
          hx ((faceOf_φ D.M x.val).symm.trans (by rw [h, hmem_d]))
        have hstep := hsw.2.2.1 x.val (hx_ne x).1 (hx_ne x).2
        simp only [hne_d, ↓reduceIte] at hstep; exact hstep
      let D' : ThetaDiagram P :=
        { M := C₂, hiso := M₁.restrictComp_isEmpty_iso _, hconn := M₁.restrictComp_numComps _
          hpl := hrc.2.1, fExt := fExt', dStart := b₀, dStart_mem := rfl
          lbl := fun x ↦ D.lbl x.val, lbl_α := fun x ↦ D.lbl_α x.val
          rel := fun f hf ↦ D.rel (projF f) (hproj_ne f hf)
          vMap := fun f hf x hx ↦ D.vMap (projF f) (hproj_ne f hf) x.val (by rw [← hx]; rfl)
          vMap_adj := fun f hf x hx ↦ by
            have hx' : faceOf D.M x.val = projF f := by rw [← hx]; rfl
            change P.adj _ _ (D.vMap _ _ (C₂.φ x).val _)
            rw [vMap_congr D (hproj_ne f hf) (hφ_int x (hx'.symm ▸ hproj_ne f hf)) _
              ((faceOf_φ D.M x.val).trans hx')]
            exact D.vMap_adj (projF f) (hproj_ne f hf) x.val hx'
          vMap_lbl := fun f hf x hx ↦ by
            have hx' : faceOf D.M x.val = projF f := by rw [← hx]; rfl
            change P.lbl _ _ (D.vMap _ _ (C₂.φ x).val _) = D.lbl x.val
            rw [vMap_congr D (hproj_ne f hf) (hφ_int x (hx'.symm ▸ hproj_ne f hf)) _
              ((faceOf_φ D.M x.val).trans hx')]
            exact D.vMap_lbl (projF f) (hproj_ne f hf) x.val hx' }
      have hd2_pow' : D.M.φ (D.M.φ d) = (D.M.φ ^ (i + 2)) D.dStart := hd2_pow
      have hsk := skipTwo_orbit D.M.φ C₂.φ Subtype.val Subtype.val_injective D.dStart hi hL3
        (fun x h1 h2 ↦ by
          have hstep := hsw.2.2.1 x.val h1 (fun heq ↦ h2 (heq.trans hd'_pow))
          exact hstep.trans (by simp only [hd2_pow']; rfl)) b₀ rfl
      have hbd : D'.boundaryWord = D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) :=
        word_eq_take_drop_of_skipTwo D C₂.φ Subtype.val b₀ hi hsk.1 hsk.2.1 hsk.2.2
      have hF_le : D'.numInteriorFaces ≤ D.numInteriorFaces := by
        have hltF : C₂.numFaces < M₁.numFaces := hlt.2
        change C₂.numFaces - 1 ≤ D.M.numFaces - 1; omega
      exact ⟨D', hlt.1, hF_le, by rw [hbd, hev_td]⟩
    · have hconn_sw := swapBacktrack_connected D.M D.hiso D.hconn D.hpl d h2 hσ
      let fExt₁ := faceOf M₁ bVal
      have hfExt_ne : fExt₁ ≠ faceOf M₁ d := fun h ↦
        hsw.2.2.2.1 bVal hb_ne.1 hb_ne.2 ((faceOf_eq_iff M₁ d bVal).mp h.symm)
      have hface_d' : faceOf M₁ d' = faceOf M₁ d := by
        have h1 : M₁.φ d = d' := hsw.1; rw [← h1]; exact faceOf_φ M₁ d
      have hne_dd' : ∀ f : Quotient (orbitSetoid M₁.φ), f ≠ faceOf M₁ d →
          ∀ x : M₁.Dart, faceOf M₁ x = f → x ≠ d ∧ x ≠ d' := fun f hb x hx ↦
        ⟨fun h ↦ hb (hx.symm.trans (by rw [h])),
         fun h ↦ hb (hx.symm.trans (by rw [h]; exact hface_d'))⟩
      let projF : Quotient (orbitSetoid M₁.φ) → Quotient (orbitSetoid D.M.φ) :=
        Quotient.lift (fun x : M₁.Dart ↦ faceOf D.M x)
          (fun x y h ↦ Quotient.sound (hsw.2.2.2.2.2 x y h))
      have hproj_ne : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d), projF f ≠ D.fExt :=
        fun f hf hb heq ↦ Quotient.inductionOn f (fun x hfx hbx heqx ↦ hfx (Quotient.sound
          ((hsw.2.2.2.2.1 x bVal (hne_dd' _ hbx x rfl).1 (hne_dd' _ hbx x rfl).2
            hb_ne.1 hb_ne.2).mpr
            ((faceOf_eq_iff D.M x bVal).mp (heqx.trans hb_mem.symm))))) hf hb heq
      have hv_step_M₁ : ∀ f (hf : f ≠ fExt₁) (hb : f ≠ faceOf M₁ d) (x : M₁.Dart)
          (hx : faceOf M₁ x = f), M₁.φ x = D.M.φ x := fun f hf hb x hx ↦ by
        have hne_ext : faceOf D.M x ≠ D.fExt := by
          have : faceOf D.M x = projF f := by rw [← hx]; rfl
          rw [this]; exact hproj_ne f hf hb
        have hne_d : D.M.φ x ≠ d := fun h ↦
          hne_ext ((faceOf_φ D.M x).symm.trans (by rw [h, hmem_d]))
        have hstep := hsw.2.2.1 x (hne_dd' f hb x hx).1 (hne_dd' f hb x hx).2
        simp only [hne_d, ↓reduceIte] at hstep; exact hstep
      obtain ⟨D₂, hcard₂, hF₂, hbd₂⟩ := collapseBigon (P := P) M₁ hconn_sw.1
        hconn_sw.2.1 hconn_sw.2.2.1 d d' hsw.1 hsw.2.1 hdd' hα fExt₁ hfExt_ne bVal rfl
        D.lbl D.lbl_α hbt
        (fun f hf hb ↦ D.rel (projF f) (hproj_ne f hf hb))
        (fun f hf hb x hx ↦ D.vMap (projF f) (hproj_ne f hf hb) x (by rw [← hx]; rfl))
        (fun f hf hb x hx ↦ by
          rw [vMap_congr D (hproj_ne f hf hb) (hv_step_M₁ f hf hb x hx) _
            ((faceOf_φ D.M x).trans (by rw [← hx]; rfl))]
          exact D.vMap_adj _ _ x (by rw [← hx]; rfl))
        (fun f hf hb x hx ↦ by
          rw [vMap_congr D (hproj_ne f hf hb) (hv_step_M₁ f hf hb x hx) _
            ((faceOf_φ D.M x).trans (by rw [← hx]; rfl))]
          exact D.vMap_lbl _ _ x (by rw [← hx]; rfl))
      have hd2_pow' : D.M.φ (D.M.φ d) = (D.M.φ ^ (i + 2)) D.dStart := hd2_pow
      have hsk := skipTwo_orbit D.M.φ M₁.φ id Function.injective_id D.dStart hi hL3
        (fun x h1 h2 ↦ by
          have hstep := hsw.2.2.1 x h1 (fun heq ↦ h2 (heq.trans hd'_pow))
          exact hstep.trans (by simp only [hd2_pow', id_eq]; rfl)) bVal rfl
      have hbd1 := word_eq_take_drop_of_skipTwo D M₁.φ id bVal hi hsk.1 hsk.2.1 hsk.2.2
      simp only [id_eq] at hbd1
      have hcard : Fintype.card D₂.M.Dart < Fintype.card D.M.Dart := by
        change Fintype.card D₂.M.Dart + 2 = Fintype.card D.M.Dart at hcard₂; omega
      have hF_le : D₂.numInteriorFaces ≤ D.numInteriorFaces := by
        have hF₁ : M₁.numFaces = D.M.numFaces + 1 := hconn_sw.2.2.2
        change D₂.M.numFaces - 1 ≤ D.M.numFaces - 1; omega
      exact ⟨D₂, hcard, hF_le, by rw [hbd₂, hbd1, hev_td]⟩

/-- Interior backtrack folding: if `D` has a label backtrack inside an interior face, there exists
a strictly smaller diagram with the exact same `boundaryWord` and no more interior faces. -/
theorem exists_fold_interior_backtrack (D : ThetaDiagram P) (hnot : ¬ D.NoBacktracks) :
    ∃ D' : ThetaDiagram P, Fintype.card D'.M.Dart < Fintype.card D.M.Dart ∧
      D'.numInteriorFaces ≤ D.numInteriorFaces ∧ D'.boundaryWord = D.boundaryWord := by
  classical
  have hnot' : ¬ ∀ d : D.M.Dart, faceOf D.M d ≠ D.fExt →
      D.lbl (D.M.φ d) ≠ flipLetter (D.lbl d) := hnot
  push Not at hnot'
  rcases hnot' with ⟨d, hf, hbt⟩
  set d' := D.M.φ d
  have hdd' : d' ≠ d := fun h ↦ ne_flipLetter (D.lbl d) (h ▸ hbt)
  have hstart_ne : D.dStart ≠ d ∧ D.dStart ≠ d' :=
    ⟨fun h ↦ hf (by rw [← h]; exact D.dStart_mem),
     fun h ↦ hf ((faceOf_φ D.M d).symm.trans
       (by rw [show D.M.φ d = d' from rfl, ← h]; exact D.dStart_mem))⟩
  have hvm_bt := vMap_eq_of_backtrack D hf rfl hbt
  by_cases hα : d' = D.M.α d
  · have hσd : D.M.σ d ≠ d := fun h ↦ by
      have hα' : D.M.φ d = D.M.α d := hα
      have hσad : D.M.σ (D.M.α d) = D.M.α d := by rwa [CombMap.φ_apply] at hα'
      rcases dart_eq_or_α_of_closed D.M D.hiso D.hconn d (Or.inl h) (Or.inr hσad) D.dStart with
        heq | heq
      · exact hstart_ne.1 heq
      · exact hstart_ne.2 (heq.trans hα.symm)
    have hcore := deleteSpur_core D.M D.hiso D.hconn D.hpl d hα hσd
    set M' := (D.M.deleteEdge d).dropIso
    let dStart' : M'.Dart :=
      ⟨⟨D.dStart, hstart_ne.1⟩, fun h ↦ hstart_ne.2 (h.trans hα.symm)⟩
    let fExt' := faceOf M' dStart'
    let projF : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
      Quotient.lift (fun x : M'.Dart ↦ faceOf D.M x.val.val)
        (fun x y h ↦ Quotient.sound ((hcore.2.2.2.2.2.2 x y).mp h))
    have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ D.fExt := fun f hf' heq ↦
      Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound
        ((hcore.2.2.2.2.2.2 x dStart').mpr
          ((faceOf_eq_iff D.M x.val.val D.dStart).mp (heqx.trans D.dStart_mem.symm))))) hf' heq
    have hv_step : ∀ (g : Quotient (orbitSetoid D.M.φ)) (hg : g ≠ D.fExt) (x : M'.Dart)
        (hx : faceOf D.M x.val.val = g) (hx' : faceOf D.M (M'.φ x).val.val = g),
        D.vMap g hg (M'.φ x).val.val hx' =
          D.vMap g hg (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx) := by
      intro g hg x hx hx'
      have hval := hcore.2.2.2.2.2.1 x
      by_cases hdx : D.M.φ x.val.val = d
      · simp only [hdx, ↓reduceIte] at hval
        have hfg : g = faceOf D.M d :=
          hx.symm.trans ((faceOf_φ D.M x.val.val).symm.trans (by rw [hdx]))
        subst hfg
        have hv1 : D.vMap (faceOf D.M d) hg (M'.φ x).val.val hx' =
            D.vMap (faceOf D.M d) hg (D.M.φ d') ((faceOf_φ D.M d').trans (faceOf_φ D.M d)) :=
          vMap_congr D hg (hval.trans (by rw [← hα])) _ _
        have hv2 : D.vMap (faceOf D.M d) hg d rfl =
            D.vMap (faceOf D.M d) hg (D.M.φ x.val.val) ((faceOf_φ D.M x.val.val).trans hx) :=
          vMap_congr D hg hdx.symm _ _
        rw [hv1, hvm_bt, hv2]
      · simp only [hdx, ↓reduceIte] at hval; exact vMap_congr D hg hval _ _
    let D' : ThetaDiagram P :=
      { M := M', hiso := hcore.1, hconn := hcore.2.1, hpl := hcore.2.2.1
        fExt := fExt', dStart := dStart', dStart_mem := rfl
        lbl := fun x ↦ D.lbl x.val.val, lbl_α := fun x ↦ D.lbl_α x.val.val
        rel := fun f hf' ↦ D.rel (projF f) (hproj_ne f hf')
        vMap := fun f hf' x hx ↦ D.vMap (projF f) (hproj_ne f hf') x.val.val (by rw [← hx]; rfl)
        vMap_adj := fun f hf' x hx ↦ by
          rw [hv_step _ (hproj_ne f hf') x (by rw [← hx]; rfl)
            (by rw [← (faceOf_φ M' x).trans hx]; rfl)]
          exact D.vMap_adj _ _ x.val.val (by rw [← hx]; rfl)
        vMap_lbl := fun f hf' x hx ↦ by
          rw [hv_step _ (hproj_ne f hf') x (by rw [← hx]; rfl)
            (by rw [← (faceOf_φ M' x).trans hx]; rfl)]
          exact D.vMap_lbl _ _ x.val.val (by rw [← hx]; rfl) }
    have horb := same_orbit_of_agree D.M.φ M'.φ (fun x : M'.Dart ↦ x.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) D.dStart dStart' rfl (fun k ih ↦ by
        have hne_d : D.M.φ (((M'.φ ^ k) dStart').val.val) ≠ d := fun h ↦
          hf (by rw [← h, faceOf_φ, ih, faceOf_pow_φ, D.dStart_mem])
        rw [hcore.2.2.2.2.2.1]; simp only [hne_d, ↓reduceIte])
    have hcard : Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
      have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := hcore.2.2.2.1
      change Fintype.card M'.Dart < _; omega
    have hF_le : D'.numInteriorFaces ≤ D.numInteriorFaces := by
      have h : M'.numFaces ≤ D.M.numFaces := hcore.2.2.2.2.1
      change M'.numFaces - 1 ≤ D.M.numFaces - 1; omega
    refine ⟨D', hcard, hF_le, List.ext_getElem ?_ fun i h1 _ ↦ ?_⟩
    · rw [D'.boundaryWord_length, D.boundaryWord_length]; exact horb.2
    · rw [D'.boundaryWord_getElem h1, D.boundaryWord_getElem]; exact congrArg D.lbl (horb.1 i)
  · by_cases h2 : D.M.φ d' = d
    · obtain ⟨D₂, hcard₂, hF₂, hbd₂⟩ := collapseBigon (P := P) D.M D.hiso D.hconn D.hpl
        d d' rfl h2 hdd' hα D.fExt hf.symm D.dStart D.dStart_mem D.lbl D.lbl_α hbt
        (fun f hf' _ ↦ D.rel f hf') (fun f hf' _ x hx ↦ D.vMap f hf' x hx)
        (fun f hf' _ x hx ↦ D.vMap_adj f hf' x hx) (fun f hf' _ x hx ↦ D.vMap_lbl f hf' x hx)
      exact ⟨D₂, by omega, by change D₂.M.numFaces - 1 ≤ D.M.numFaces - 1; omega, hbd₂⟩
    · have hsw := swapBacktrack_core D.M d hdd' h2
      set M₁ := D.M.swapSigma d (D.M.φ d')
      have hφ_ext_eq : ∀ x : D.M.Dart,
          faceOf D.M x = D.fExt → M₁.φ x = D.M.φ x := fun x hx ↦ by
        have hx1 : x ≠ d := fun h ↦ hf (by rw [← h]; exact hx)
        have hx2 : x ≠ d' := fun h ↦
          hf ((faceOf_φ D.M d).symm.trans (by rw [show D.M.φ d = d' from rfl, ← h]; exact hx))
        have hne_d : D.M.φ x ≠ d := fun h ↦
          hf (by rw [← h]; exact (faceOf_φ D.M x).trans hx)
        have hstep := hsw.2.2.1 x hx1 hx2
        simp only [hne_d, ↓reduceIte] at hstep; exact hstep
      have hsc_old : ∀ x y : M₁.Dart, M₁.φ.SameCycle x y → faceOf D.M x = faceOf D.M y :=
        fun x y hxy ↦ Quotient.sound (hsw.2.2.2.2.2 x y hxy)
      have hv_M₁ : ∀ (g : Quotient (orbitSetoid D.M.φ)) (hg : g ≠ D.fExt) (x : D.M.Dart)
          (hx : faceOf D.M x = g) (hx' : faceOf D.M (M₁.φ x) = g),
          D.vMap g hg (M₁.φ x) hx' = D.vMap g hg (D.M.φ x) ((faceOf_φ D.M x).trans hx) := by
        intro g hg x hx hx'
        by_cases hx1 : x = d
        · exact vMap_congr D hg (by rw [hx1]; exact hsw.1) _ _
        · by_cases hx2 : x = d'
          · have hgf : g = faceOf D.M d :=
              hx.symm.trans (by rw [hx2]; exact faceOf_φ D.M d)
            subst hgf
            have hv1 : D.vMap (faceOf D.M d) hg (M₁.φ x) hx' = D.vMap (faceOf D.M d) hg d rfl :=
              vMap_congr D hg (by rw [hx2]; exact hsw.2.1) _ _
            have hv2 : D.vMap (faceOf D.M d) hg (D.M.φ d')
                ((faceOf_φ D.M d').trans (faceOf_φ D.M d)) =
                D.vMap (faceOf D.M d) hg (D.M.φ x) ((faceOf_φ D.M x).trans hx) :=
              vMap_congr D hg (by rw [hx2]) _ _
            rw [hv1, ← hvm_bt, hv2]
          · have hval := hsw.2.2.1 x hx1 hx2
            by_cases hdx : D.M.φ x = d
            · simp only [hdx, ↓reduceIte] at hval
              have hgf : g = faceOf D.M d :=
                hx.symm.trans ((faceOf_φ D.M x).symm.trans (by rw [hdx]))
              subst hgf
              have hv1 : D.vMap (faceOf D.M d) hg (M₁.φ x) hx' =
                  D.vMap (faceOf D.M d) hg (D.M.φ d')
                    ((faceOf_φ D.M d').trans (faceOf_φ D.M d)) :=
                vMap_congr D hg hval _ _
              have hv2 : D.vMap (faceOf D.M d) hg d rfl =
                  D.vMap (faceOf D.M d) hg (D.M.φ x) ((faceOf_φ D.M x).trans hx) :=
                vMap_congr D hg hdx.symm _ _
              rw [hv1, hvm_bt, hv2]
            · simp only [hdx, ↓reduceIte] at hval; exact vMap_congr D hg hval _ _
      by_cases hσ : D.M.σ.SameCycle d (D.M.φ d')
      · have hscφ : D.M.φ.SameCycle d (D.M.φ d') :=
          (sameCycle_iff_exists_nat_pow D.M.φ d (D.M.φ d')).mpr
            ⟨2, by rw [pow_succ', pow_one, Equiv.Perm.mul_apply]⟩
        have h2c := D.M.swapSigma_two_comps D.hiso D.hconn D.hpl hσ hscφ (Ne.symm h2)
        have hrc := M₁.restrictComp_eulerChar_of_two_comps D.hiso h2c.1 h2c.2.1 h2c.2.2
        have hF₁ : M₁.numFaces = D.M.numFaces + 1 :=
          D.M.swapSigma_numFaces_of_sameCycle hscφ (Ne.symm h2)
        have mkComp : ∀ (c₀ c₁ : M₁.Dart), M₁.compSetoid.r D.dStart c₀ →
            ¬ M₁.compSetoid.r c₁ c₀ → (M₁.restrictComp c₀).eulerChar = 2 →
            ∃ D' : ThetaDiagram P, Fintype.card D'.M.Dart < Fintype.card D.M.Dart ∧
              D'.numInteriorFaces ≤ D.numInteriorFaces ∧ D'.boundaryWord = D.boundaryWord := by
          intro c₀ c₁ hc_start hc_sep hc_pl
          set C := M₁.restrictComp c₀
          have hlt := restrictComp_card_lt M₁ D.hiso hc_sep
          let dStart' : C.Dart := ⟨D.dStart, hc_start⟩
          let fExt' := faceOf C dStart'
          let projF : Quotient (orbitSetoid C.φ) → Quotient (orbitSetoid D.M.φ) :=
            Quotient.lift (fun x : C.Dart ↦ faceOf D.M x.val)
              (fun x y h ↦ hsc_old x.val y.val ((M₁.restrictComp_φ_sameCycle c₀ x y).mp h))
          have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ D.fExt := fun f hf' heq ↦
            Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound
              ((M₁.restrictComp_φ_sameCycle c₀ x dStart').mpr
                ((hsw.2.2.2.2.1 x.val D.dStart (fun h ↦ hf (by rw [← h]; exact heqx))
                  (fun h ↦ hf ((faceOf_φ D.M d).symm.trans (by rw [← h]; exact heqx)))
                  hstart_ne.1 hstart_ne.2).mpr
                  ((faceOf_eq_iff D.M x.val D.dStart).mp (heqx.trans D.dStart_mem.symm)))))) hf' heq
          let D' : ThetaDiagram P :=
            { M := C, hiso := M₁.restrictComp_isEmpty_iso c₀
              hconn := M₁.restrictComp_numComps c₀, hpl := hc_pl
              fExt := fExt', dStart := dStart', dStart_mem := rfl
              lbl := fun x ↦ D.lbl x.val, lbl_α := fun x ↦ D.lbl_α x.val
              rel := fun f hf' ↦ D.rel (projF f) (hproj_ne f hf')
              vMap := fun f hf' x hx ↦ D.vMap (projF f) (hproj_ne f hf') x.val (by rw [← hx]; rfl)
              vMap_adj := fun f hf' x hx ↦ by
                change P.adj _ _ (D.vMap _ _ (M₁.φ x.val) _)
                rw [hv_M₁ (projF f) (hproj_ne f hf') x.val (by rw [← hx]; rfl)
                  (by rw [← (faceOf_φ C x).trans hx]; rfl)]
                exact D.vMap_adj _ _ x.val (by rw [← hx]; rfl)
              vMap_lbl := fun f hf' x hx ↦ by
                change P.lbl _ _ (D.vMap _ _ (M₁.φ x.val) _) = D.lbl x.val
                rw [hv_M₁ (projF f) (hproj_ne f hf') x.val (by rw [← hx]; rfl)
                  (by rw [← (faceOf_φ C x).trans hx]; rfl)]
                exact D.vMap_lbl _ _ x.val (by rw [← hx]; rfl) }
          have horb := same_orbit_of_agree D.M.φ C.φ Subtype.val Subtype.val_injective D.dStart
            dStart' rfl (fun k ih ↦ hφ_ext_eq _ (by rw [ih, faceOf_pow_φ]; exact D.dStart_mem))
          have hF_le : D'.numInteriorFaces ≤ D.numInteriorFaces := by
            have hltF : C.numFaces < M₁.numFaces := hlt.2
            change C.numFaces - 1 ≤ D.M.numFaces - 1; omega
          refine ⟨D', hlt.1, hF_le, List.ext_getElem ?_ fun i h1 _ ↦ ?_⟩
          · rw [D'.boundaryWord_length, D.boundaryWord_length]; exact horb.2
          · rw [D'.boundaryWord_getElem h1, D.boundaryWord_getElem]
            exact congrArg D.lbl (horb.1 i)
        by_cases hsd : M₁.compSetoid.r D.dStart d
        · exact mkComp d (D.M.φ d') hsd (fun h ↦ h2c.2.2 (Relation.EqvGen.symm _ _ h)) hrc.1
        · exact mkComp (D.M.φ d') d ((hrc.2.2 D.dStart).resolve_left hsd) h2c.2.2 hrc.2.1
      · have hconn_sw := swapBacktrack_connected D.M D.hiso D.hconn D.hpl d h2 hσ
        let fExt₁ := faceOf M₁ D.dStart
        have hfExt_ne : fExt₁ ≠ faceOf M₁ d := fun h ↦
          hsw.2.2.2.1 D.dStart hstart_ne.1 hstart_ne.2 ((faceOf_eq_iff M₁ d D.dStart).mp h.symm)
        let projF : Quotient (orbitSetoid M₁.φ) → Quotient (orbitSetoid D.M.φ) :=
          Quotient.lift (fun x : M₁.Dart ↦ faceOf D.M x) hsc_old
        have hproj_ne : ∀ f, f ≠ fExt₁ → projF f ≠ D.fExt := fun f hf' heq ↦
          Quotient.inductionOn f (fun x hfx heqx ↦ hfx (Quotient.sound
            ((hsw.2.2.2.2.1 x D.dStart (fun h ↦ hf (by rw [← h]; exact heqx))
              (fun h ↦ hf ((faceOf_φ D.M d).symm.trans (by rw [← h]; exact heqx)))
              hstart_ne.1 hstart_ne.2).mpr
              ((faceOf_eq_iff D.M x D.dStart).mp (heqx.trans D.dStart_mem.symm))))) hf' heq
        obtain ⟨D₂, hcard₂, hF₂, hbd₂⟩ := collapseBigon (P := P) M₁ hconn_sw.1
          hconn_sw.2.1 hconn_sw.2.2.1 d d' hsw.1 hsw.2.1 hdd' hα fExt₁ hfExt_ne
          D.dStart rfl D.lbl D.lbl_α hbt (fun f hf' _ ↦ D.rel (projF f) (hproj_ne f hf'))
          (fun f hf' _ x hx ↦ D.vMap (projF f) (hproj_ne f hf') x (by rw [← hx]; rfl))
          (fun f hf' _ x hx ↦ by
            rw [hv_M₁ (projF f) (hproj_ne f hf') x (by rw [← hx]; rfl)
              (by rw [← (faceOf_φ M₁ x).trans hx]; rfl)]
            exact D.vMap_adj _ _ x (by rw [← hx]; rfl))
          (fun f hf' _ x hx ↦ by
            rw [hv_M₁ (projF f) (hproj_ne f hf') x (by rw [← hx]; rfl)
              (by rw [← (faceOf_φ M₁ x).trans hx]; rfl)]
            exact D.vMap_lbl _ _ x (by rw [← hx]; rfl))
        have horb := same_orbit_of_agree D.M.φ M₁.φ id Function.injective_id
          D.dStart D.dStart rfl (fun k ih ↦ hφ_ext_eq _
            (by simp only [id_eq] at ih; rw [ih, faceOf_pow_φ]; exact D.dStart_mem))
        have hcard : Fintype.card D₂.M.Dart < Fintype.card D.M.Dart := by
          change Fintype.card D₂.M.Dart + 2 = Fintype.card D.M.Dart at hcard₂; omega
        have hF_le : D₂.numInteriorFaces ≤ D.numInteriorFaces := by
          have hF₁ : M₁.numFaces = D.M.numFaces + 1 := hconn_sw.2.2.2
          change D₂.M.numFaces - 1 ≤ D.M.numFaces - 1; omega
        refine ⟨D₂, hcard, hF_le, hbd₂.trans (List.ext_getElem ?_ fun i h1 _ ↦ ?_)⟩
        · rw [List.length_map, List.length_finRange, D.boundaryWord_length]; exact horb.2
        · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [D.boundaryWord_getElem]; exact congrArg D.lbl (horb.1 i)

/-- Reduces any combinatorial disc diagram whose boundary evaluates to a non-identity element of
`FreeGroup S`, yielding a freely reduced boundary word with the same evaluation, no interior
backtracks, no internal deck matches, and at most as many interior faces. -/
theorem reduce_thetaDiagram (D : ThetaDiagram P) (hne1 : evalWord D.boundaryWord ≠ 1) :
    ∃ D' : ThetaDiagram P, IsReducedWord D'.boundaryWord ∧
      evalWord D'.boundaryWord = evalWord D.boundaryWord ∧
      D'.NoBacktracks ∧ D'.NoInternalMatch ∧ D'.numInteriorFaces ≤ D.numInteriorFaces := by
  suffices h : ∀ (n : ℕ) (D : ThetaDiagram P), Fintype.card D.M.Dart = n →
      evalWord D.boundaryWord ≠ 1 →
      ∃ D' : ThetaDiagram P, IsReducedWord D'.boundaryWord ∧
        evalWord D'.boundaryWord = evalWord D.boundaryWord ∧
        D'.NoBacktracks ∧ D'.NoInternalMatch ∧ D'.numInteriorFaces ≤ D.numInteriorFaces from
    h _ D rfl hne1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hne
    by_cases hred : IsReducedWord D.boundaryWord
    · by_cases hnb : D.NoBacktracks
      · by_cases hnm : D.NoInternalMatch
        · exact ⟨D, hred, rfl, hnb, hnm, le_rfl⟩
        · obtain ⟨D₁, hlt, hF₁, hbd₁⟩ := exists_merge_internal_match D hnm
          obtain ⟨D', h1, h2, h3, h4, h5⟩ := ih _ (hcard ▸ hlt) D₁ rfl (hbd₁.symm ▸ hne)
          exact ⟨D', h1, h2.trans (congrArg evalWord hbd₁), h3, h4, h5.trans hF₁⟩
      · obtain ⟨D₁, hlt, hF₁, hbd₁⟩ := exists_fold_interior_backtrack D hnb
        obtain ⟨D', h1, h2, h3, h4, h5⟩ := ih _ (hcard ▸ hlt) D₁ rfl (hbd₁.symm ▸ hne)
        exact ⟨D', h1, h2.trans (congrArg evalWord hbd₁), h3, h4, h5.trans hF₁⟩
    · obtain ⟨D₁, hlt, hF₁, hev₁⟩ := exists_fold_exterior_backtrack D hred hne
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := ih _ (hcard ▸ hlt) D₁ rfl (hev₁.symm ▸ hne)
      exact ⟨D', h1, h2.trans hev₁, h3, h4, h5.trans hF₁⟩

/-- Any nonempty freely reduced null-homotopic word bounds a reduced disc diagram with exact
boundary word `w`. -/
theorem exists_reduced_thetaDiagram_of_isReducedWord (P : GraphicalPresentation S)
    {w : List (S × Bool)} (hne : w ≠ []) (hred : IsReducedWord w) (hnull : P.evalGroup w = 1) :
    ∃ D : ThetaDiagram P, D.boundaryWord = w ∧ D.IsReduced := by
  have hmem : evalWord w ∈ Subgroup.normalClosure P.relatorWords :=
    (QuotientGroup.eq_one_iff (evalWord w)).mp hnull
  have hne1 : evalWord w ≠ 1 := evalWord_ne_one_of_isReducedWord hne hred
  obtain ⟨D₀, hev₀⟩ := (exists_thetaDiagram_of_mem_normalClosure P hmem).resolve_left hne1
  obtain ⟨D, hredD, hevD, hnb, hnm, _⟩ := reduce_thetaDiagram D₀ (hev₀.symm ▸ hne1)
  exact ⟨D, eq_of_isReducedWord_evalWord_eq hredD hred (hevD.trans hev₀), ⟨hnb, hnm⟩⟩

/-- Van Kampen reduction theorem for graphical presentations: every nonempty cyclically reduced
null-homotopic word bounds a reduced, spur-free `ThetaDiagram P` with exact boundary word `w`. -/
theorem exists_reduced_thetaDiagram (P : GraphicalPresentation S) {w : List (S × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReducedWord w) (hnull : P.evalGroup w = 1) :
    ∃ D : ThetaDiagram P, D.boundaryWord = w ∧ D.IsReduced ∧ D.NoSpurs := by
  obtain ⟨D, hbd, hred⟩ := exists_reduced_thetaDiagram_of_isReducedWord P hne hcr.1 hnull
  exact ⟨D, hbd, hred, D.noSpurs_of_isCyclicallyReducedWord (hbd.symm ▸ hcr)⟩

end MainSurgeries

end Group

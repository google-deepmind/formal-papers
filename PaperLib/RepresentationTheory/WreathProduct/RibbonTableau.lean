module

public import PaperLib.Combinatorics.Partition.MultiPartition
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Ribbon Tableaux, Fiber Decomposition, and the Murnaghan–Nakayama Sum Formula

This module develops single-diagram and $r$-partite ribbon tableaux together with their canonical
step-index fiber decomposition and the weighted Murnaghan–Nakayama character sum factorization
for wreath products:

1. **Single-diagram ribbon tableaux (`YoungDiagram.RibbonTableau`)**: chains
   `⊥ = D₀ ⊂ D₁ ⊂ ⋯ ⊂ Dₜ = lam` of Young diagrams whose consecutive skew shapes are rim hooks
   (`YoungDiagram.IsRimHook`), equipped with step lengths `stepLen`, step heights `stepHeight`,
   step-peeling equivalences `ribbonTableauZeroEquiv` and `ribbonTableauSuccEquiv`, and
   constructive `DecidableEq` and `Fintype` instances.
2. **Murnaghan–Nakayama ribbon-tableau sum (`YoungDiagram.spechtCharValue_eq_sum_ribbonTableau`)**:
   expresses `TauCeti.spechtCharValue lam ν` for any ordered part tuple `μ : Fin t → ℕ` of `ν` (and
   in particular `c.blocksFun` for `c : Composition n`) as the signed sum
   `∑ T, ∏ i, (-1) ^ T.1.stepHeight i` over ribbon tableaux of shape `lam` with `T.stepLen = μ`.
3. **$r$-partite ribbon tableaux (`MultiPartition.RibbonTableau`)**: chains from
   `MultiPartition.empty r` to `lam : MultiPartition r` modifying a unique active component
   `stepIndex` by a rim hook at each step, with constructive `DecidableEq` and `Fintype` instances,
   fiber size identities, and the `r = 1` equivalence `MultiPartition.ribbonTableauFinOneEquiv`.
4. **Canonical fiber decomposition & weighted sum factorization
   (`MultiPartition.ribbonTableauStepLenEquiv`, `MultiPartition.sum_ribbonTableau_prod_eq`,
   `MultiPartition.sum_ribbonTableau_eq_sum_spechtCharValue`)**: decomposes $r$-partite ribbon
   tableaux of prescribed step lengths `μ` by their step-index map `f : Fin t → Fin r` and
   componentwise single-diagram ribbon tableaux along `MultiPartition.fiberOrderEmb`, factoring
   any step-weighted signed sum into products of symmetric-group Specht character values.
5. **Domain-authentic witness (`MultiPartition.exists_ribbonTableau_r3_t4`)**: explicit $3$-partite
   ribbon tableau of shape `((4, 3), (2), (1, 1))` and length `t = 4` with step indices
   `(0, 2, 0, 1)`, step lengths `(3, 2, 4, 2)`, and step heights `(1, 1, 1, 0)`.

## Main declarations

* `YoungDiagram.RibbonTableau`, `YoungDiagram.RibbonTableau.stepLen`,
  `YoungDiagram.RibbonTableau.stepHeight`, `YoungDiagram.ribbonTableauZeroEquiv`,
  `YoungDiagram.ribbonTableauSuccEquiv`.
* `YoungDiagram.spechtCharValue_eq_sum_ribbonTableau`,
  `YoungDiagram.spechtCharValue_ofComposition_eq_sum_ribbonTableau`,
  `YoungDiagram.spechtCharValue_eq_sum_ribbonTableau_blocksFun`,
  `YoungDiagram.spechtCharValue_shapePartition_eq_sum_ribbonTableau`.
* `MultiPartition.RibbonTableau`, `MultiPartition.RibbonTableau.stepIndex`,
  `MultiPartition.RibbonTableau.stepLen`, `MultiPartition.RibbonTableau.stepHeight`,
  `MultiPartition.ribbonTableauFinOneEquiv`.
* `MultiPartition.fiberOrderEmb`, `MultiPartition.stepIndexFiberEquiv`,
  `MultiPartition.ribbonTableauEquivSigma`, `MultiPartition.ribbonTableauStepLenEquiv`,
  `MultiPartition.fiberPartition`, `MultiPartition.sum_ribbonTableau_prod_eq`,
  `MultiPartition.sum_ribbonTableau_eq_sum_spechtCharValue`.
* `MultiPartition.exists_ribbonTableau_r3_t4`.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

private theorem add_sum_fin_eq {t : ℕ} (g : Fin (t + 1) → ℕ) (d : Fin t → ℕ)
    (hstep : ∀ i : Fin t, g i.succ = g i.castSucc + d i) :
    g 0 + ∑ i : Fin t, d i = g (Fin.last t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
    rw [h0, ih (fun j ↦ g j.castSucc) (fun j ↦ d j.castSucc) fun j ↦ hstep j.castSucc]
    exact (hstep (Fin.last t)).symm

/-! ### Single-Diagram Ribbon Tableaux -/

namespace YoungDiagram

/-- A **ribbon tableau** (rim-hook chain) of shape `lam` and length `t`: a sequence
`⊥ = D₀ ⊂ D₁ ⊂ ⋯ ⊂ Dₜ = lam` of Young diagrams in which each consecutive skew shape
`D_{i+1} / D_i` is a rim hook (`YoungDiagram.IsRimHook`). -/
@[ext]
structure RibbonTableau (lam : YoungDiagram) (t : ℕ) where
  /-- The sequence `D₀, D₁, …, Dₜ` of Young diagrams in the chain. -/
  chain : Fin (t + 1) → YoungDiagram
  /-- The chain begins at the empty Young diagram `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain terminates at `lam`. -/
  chain_last : chain (Fin.last t) = lam
  /-- Each consecutive skew shape `chain i.succ / chain i.castSucc` is a rim hook. -/
  isRimHook_step : ∀ i : Fin t, (chain i.succ).IsRimHook (chain i.castSucc)

attribute [simp, grind =] RibbonTableau.chain_zero RibbonTableau.chain_last

/-- Decidable equality on `YoungDiagram.RibbonTableau lam t` via its underlying chain. -/
instance instDecidableEqRibbonTableau (lam : YoungDiagram) (t : ℕ) :
    DecidableEq (lam.RibbonTableau t) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.chain = T₂.chain) RibbonTableau.ext_iff.symm

namespace RibbonTableau

section Basic

variable {lam : YoungDiagram} {t : ℕ} (T : lam.RibbonTableau t)

/-- Number of cells `(T.chain i.succ).card - (T.chain i.castSucc).card` added at step `i`. -/
def stepLen (i : Fin t) : ℕ := (T.chain i.succ).card - (T.chain i.castSucc).card

/-- Defining equation for `YoungDiagram.RibbonTableau.stepLen`. -/
theorem stepLen_def (i : Fin t) : T.stepLen i = (T.chain i.succ).card - (T.chain i.castSucc).card :=
  (rfl)

/-- Height `(T.chain i.succ).rimHookHeight (T.chain i.castSucc)` of the rim hook at step `i`. -/
def stepHeight (i : Fin t) : ℕ := (T.chain i.succ).rimHookHeight (T.chain i.castSucc)

/-- Defining equation for `YoungDiagram.RibbonTableau.stepHeight`. -/
theorem stepHeight_def (i : Fin t) :
    T.stepHeight i = (T.chain i.succ).rimHookHeight (T.chain i.castSucc) := (rfl)

/-- Every step of a ribbon tableau adds a positive number of cells. -/
theorem stepLen_pos (i : Fin t) : 0 < T.stepLen i := by
  have hlt := (T.isRimHook_step i).card_lt; rw [stepLen_def]; omega

/-- Additive step-cardinality recurrence
`(T.chain i.succ).card = (T.chain i.castSucc).card + T.stepLen i`. -/
@[simp, grind =]
theorem card_chain_succ (i : Fin t) :
    (T.chain i.succ).card = (T.chain i.castSucc).card + T.stepLen i := by
  have hlt := (T.isRimHook_step i).card_lt; rw [stepLen_def]; omega

/-- The step lengths of any ribbon tableau `T : lam.RibbonTableau t` sum to `lam.card`. -/
@[simp, grind =]
theorem sum_stepLen : ∑ i : Fin t, T.stepLen i = lam.card := by
  have h := add_sum_fin_eq (fun k ↦ (T.chain k).card) T.stepLen T.card_chain_succ
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rw [T.chain_zero, hbot, zero_add, T.chain_last] at h; exact h

end Basic

/-- Transport a ribbon tableau along an equality of target shapes without altering its chain. -/
def castShape {lam₁ lam₂ : YoungDiagram} {t : ℕ} (h : lam₁ = lam₂) (T : lam₁.RibbonTableau t) :
    lam₂.RibbonTableau t :=
  ⟨T.chain, T.chain_zero, T.chain_last.trans h, T.isRimHook_step⟩

/-- Defining equation for `YoungDiagram.RibbonTableau.castShape`. -/
theorem castShape_def {lam₁ lam₂ : YoungDiagram} {t : ℕ} (h : lam₁ = lam₂)
    (T : lam₁.RibbonTableau t) :
    T.castShape h = ⟨T.chain, T.chain_zero, T.chain_last.trans h, T.isRimHook_step⟩ := (rfl)

@[simp, grind =]
theorem chain_castShape {lam₁ lam₂ : YoungDiagram} {t : ℕ} (h : lam₁ = lam₂)
    (T : lam₁.RibbonTableau t) : (T.castShape h).chain = T.chain := (rfl)

@[simp, grind =]
theorem stepLen_castShape {lam₁ lam₂ : YoungDiagram} {t : ℕ} (h : lam₁ = lam₂)
    (T : lam₁.RibbonTableau t) : (T.castShape h).stepLen = T.stepLen := (rfl)

@[simp, grind =]
theorem stepHeight_castShape {lam₁ lam₂ : YoungDiagram} {t : ℕ} (h : lam₁ = lam₂)
    (T : lam₁.RibbonTableau t) : (T.castShape h).stepHeight = T.stepHeight := (rfl)

end RibbonTableau

private theorem heq_ribbonTableau_of_chain_eq {lam₁ lam₂ : YoungDiagram} {t : ℕ}
    (hlam : lam₁ = lam₂) {T₁ : lam₁.RibbonTableau t} {T₂ : lam₂.RibbonTableau t}
    (hchain : T₁.chain = T₂.chain) : HEq T₁ T₂ := by
  subst hlam; exact heq_of_eq (RibbonTableau.ext hchain)

/-- Equivalence between length-`0` ribbon tableaux of shape `lam` and proofs `PLift (lam = ⊥)`. -/
def ribbonTableauZeroEquiv (lam : YoungDiagram) : lam.RibbonTableau 0 ≃ PLift (lam = ⊥) where
  toFun T := ⟨T.chain_last.symm.trans T.chain_zero⟩
  invFun h := ⟨fun _ ↦ ⊥, rfl, h.down.symm, fun i ↦ Fin.elim0 i⟩
  left_inv T := RibbonTableau.ext <| funext fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; exact T.chain_zero.symm
  right_inv _ := Subsingleton.elim _ _

@[simp, grind =]
theorem ribbonTableauZeroEquiv_symm_chain (lam : YoungDiagram) (h : PLift (lam = ⊥)) (k : Fin 1) :
    ((ribbonTableauZeroEquiv lam).symm h).chain k = ⊥ := (rfl)

/-- **Step-peeling equivalence for single-diagram ribbon tableaux**: splits a ribbon tableau
`T : lam.RibbonTableau (t + 1)` into its penultimate rim-hook subdiagram
`ν = T.chain (Fin.last t).castSucc ∈ lam.rimHookSubdiagrams` and the prefix ribbon tableau
`T' : ν.RibbonTableau t`. -/
def ribbonTableauSuccEquiv (lam : YoungDiagram) (t : ℕ) :
    lam.RibbonTableau (t + 1) ≃ Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t where
  toFun T :=
    ⟨⟨T.chain (Fin.last t).castSucc, mem_rimHookSubdiagrams.mpr <| by
        have hstep := T.isRimHook_step (Fin.last t); rwa [Fin.succ_last, T.chain_last] at hstep⟩,
      ⟨fun j ↦ T.chain j.castSucc, T.chain_zero, rfl, fun j ↦ T.isRimHook_step j.castSucc⟩⟩
  invFun p :=
    { chain := Fin.lastCases lam p.2.chain
      chain_zero := by
        have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
        rw [h0, Fin.lastCases_castSucc, p.2.chain_zero]
      chain_last := Fin.lastCases_last
      isRimHook_step := by
        intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, p.2.chain_last]
          exact mem_rimHookSubdiagrams.mp p.1.property
        · rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact p.2.isRimHook_step j }
  left_inv T := RibbonTableau.ext <| funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k
  right_inv p := by
    rcases p with ⟨ν, T'⟩
    have hν : Fin.lastCases lam T'.chain (Fin.last t).castSucc = ν.val := by simp
    exact Sigma.ext (Subtype.ext hν) (heq_ribbonTableau_of_chain_eq hν (funext fun j ↦ by simp))

@[simp, grind =]
theorem ribbonTableauSuccEquiv_fst_coe (lam : YoungDiagram) (t : ℕ)
    (T : lam.RibbonTableau (t + 1)) :
    ((ribbonTableauSuccEquiv lam t T).1 : YoungDiagram) = T.chain (Fin.last t).castSucc := (rfl)

@[simp, grind =]
theorem ribbonTableauSuccEquiv_snd_chain (lam : YoungDiagram) (t : ℕ)
    (T : lam.RibbonTableau (t + 1)) (j : Fin (t + 1)) :
    (ribbonTableauSuccEquiv lam t T).2.chain j = T.chain j.castSucc := (rfl)

@[simp, grind =]
theorem stepLen_ribbonTableauSuccEquiv_snd (lam : YoungDiagram) (t : ℕ)
    (T : lam.RibbonTableau (t + 1)) (j : Fin t) :
    (ribbonTableauSuccEquiv lam t T).2.stepLen j = T.stepLen j.castSucc := by
  rw [RibbonTableau.stepLen_def, RibbonTableau.stepLen_def, ribbonTableauSuccEquiv_snd_chain,
    ribbonTableauSuccEquiv_snd_chain, Fin.castSucc_succ]

@[simp, grind =]
theorem stepHeight_ribbonTableauSuccEquiv_snd (lam : YoungDiagram) (t : ℕ)
    (T : lam.RibbonTableau (t + 1)) (j : Fin t) :
    (ribbonTableauSuccEquiv lam t T).2.stepHeight j = T.stepHeight j.castSucc := by
  rw [RibbonTableau.stepHeight_def, RibbonTableau.stepHeight_def, ribbonTableauSuccEquiv_snd_chain,
    ribbonTableauSuccEquiv_snd_chain, Fin.castSucc_succ]

@[grind =]
theorem ribbonTableauSuccEquiv_symm_chain_last (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) :
    ((ribbonTableauSuccEquiv lam t).symm p).chain (Fin.last (t + 1)) = lam := by
  simp [ribbonTableauSuccEquiv]

@[simp, grind =]
theorem ribbonTableauSuccEquiv_symm_chain_castSucc (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) (j : Fin (t + 1)) :
    ((ribbonTableauSuccEquiv lam t).symm p).chain j.castSucc = p.2.chain j := by
  simp [ribbonTableauSuccEquiv]

@[simp, grind =]
theorem stepLen_ribbonTableauSuccEquiv_symm_castSucc (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) (j : Fin t) :
    ((ribbonTableauSuccEquiv lam t).symm p).stepLen j.castSucc = p.2.stepLen j := by
  rw [RibbonTableau.stepLen_def, RibbonTableau.stepLen_def, ← Fin.castSucc_succ,
    ribbonTableauSuccEquiv_symm_chain_castSucc, ribbonTableauSuccEquiv_symm_chain_castSucc]

@[simp, grind =]
theorem stepLen_ribbonTableauSuccEquiv_symm_last (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) :
    ((ribbonTableauSuccEquiv lam t).symm p).stepLen (Fin.last t) = lam.card - p.1.val.card := by
  rw [RibbonTableau.stepLen_def, Fin.succ_last, ribbonTableauSuccEquiv_symm_chain_last,
    ribbonTableauSuccEquiv_symm_chain_castSucc, p.2.chain_last]

@[simp, grind =]
theorem stepHeight_ribbonTableauSuccEquiv_symm_castSucc (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) (j : Fin t) :
    ((ribbonTableauSuccEquiv lam t).symm p).stepHeight j.castSucc = p.2.stepHeight j := by
  rw [RibbonTableau.stepHeight_def, RibbonTableau.stepHeight_def, ← Fin.castSucc_succ,
    ribbonTableauSuccEquiv_symm_chain_castSucc, ribbonTableauSuccEquiv_symm_chain_castSucc]

@[simp, grind =]
theorem stepHeight_ribbonTableauSuccEquiv_symm_last (lam : YoungDiagram) (t : ℕ)
    (p : Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t) :
    ((ribbonTableauSuccEquiv lam t).symm p).stepHeight (Fin.last t) =
        lam.rimHookHeight p.1.val := by
  rw [RibbonTableau.stepHeight_def, Fin.succ_last, ribbonTableauSuccEquiv_symm_chain_last,
    ribbonTableauSuccEquiv_symm_chain_castSucc, p.2.chain_last]

/-- Constructive `Fintype` instance on `YoungDiagram.RibbonTableau lam t` by induction on `t`
along `YoungDiagram.rimHookSubdiagrams`. -/
instance instFintypeRibbonTableau (lam : YoungDiagram) (t : ℕ) :
    Fintype (lam.RibbonTableau t) := by
  induction t generalizing lam with
  | zero => exact Fintype.ofEquiv (PLift (lam = ⊥)) (ribbonTableauZeroEquiv lam).symm
  | succ t ih =>
    let _ : ∀ ν : lam.rimHookSubdiagrams, Fintype (ν.val.RibbonTableau t) := fun ν ↦ ih ν.val
    exact Fintype.ofEquiv (Σ ν : lam.rimHookSubdiagrams, ν.val.RibbonTableau t)
      (ribbonTableauSuccEquiv lam t).symm

end YoungDiagram

/-! ### Single-Partition Murnaghan–Nakayama Ribbon-Tableau Sum Formula -/

namespace YoungDiagram

open TauCeti

private theorem sigma_stepPeel_ext {n m t : ℕ} {lam : n.Partition} {μ' : Fin t → ℕ}
    {a b : Σ τ : {τ : m.Partition // (ofPartition lam).IsRimHook (ofPartition τ)},
      {T' : (ofPartition τ.val).RibbonTableau t // T'.stepLen = μ'}}
    (hτ : a.1.val = b.1.val) (hchain : a.2.val.chain = b.2.val.chain) : a = b := by
  rcases a with ⟨⟨τ₁, _⟩, ⟨T₁, _⟩⟩; rcases b with ⟨⟨τ₂, _⟩, ⟨T₂, _⟩⟩
  dsimp only at hτ hchain; subst hτ
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext (RibbonTableau.ext hchain)))

private def stepPeelPartitionEquiv {n m t : ℕ} (lam : n.Partition) (μ : Fin (t + 1) → ℕ)
    (hn : n = μ (Fin.last t) + m) (hm : (List.ofFn fun j : Fin t ↦ μ j.castSucc).sum = m) :
    (Σ τ : {τ : m.Partition // (ofPartition lam).IsRimHook (ofPartition τ)},
        {T' : (ofPartition τ.val).RibbonTableau t // T'.stepLen = fun j ↦ μ j.castSucc}) ≃
      {T : (ofPartition lam).RibbonTableau (t + 1) // T.stepLen = μ} where
  toFun x :=
    ⟨(ribbonTableauSuccEquiv (ofPartition lam) t).symm
        ⟨⟨ofPartition x.1.val, mem_rimHookSubdiagrams.mpr x.1.property⟩, x.2.val⟩,
      funext fun i ↦ Fin.lastCases
        (by
          rw [stepLen_ribbonTableauSuccEquiv_symm_last, card_ofPartition, card_ofPartition]
          omega)
        (fun j ↦ (stepLen_ribbonTableauSuccEquiv_symm_castSucc _ _ _ j).trans
            (congrFun x.2.property j))
        i⟩
  invFun T :=
    let p := ribbonTableauSuccEquiv (ofPartition lam) t T.val
    have hp_len : p.2.stepLen = fun j ↦ μ j.castSucc :=
      funext fun j ↦ (stepLen_ribbonTableauSuccEquiv_snd _ _ _ j).trans
          (congrFun T.property j.castSucc)
    have hp_card : p.1.val.card = m := by rw [← p.2.sum_stepLen, hp_len, ← List.sum_ofFn, hm]
    let τ : m.Partition := p.1.val.toPartition hp_card
    have hτ_diag : ofPartition τ = p.1.val := ofPartition_toPartition hp_card
    ⟨⟨τ, hτ_diag.symm ▸ mem_rimHookSubdiagrams.mp p.1.property⟩,
      ⟨p.2.castShape hτ_diag.symm, (RibbonTableau.stepLen_castShape _ _).trans hp_len⟩⟩
  left_inv x := sigma_stepPeel_ext
    (by
      apply ofPartition_injective
      rw [ofPartition_toPartition, ribbonTableauSuccEquiv_fst_coe,
        ribbonTableauSuccEquiv_symm_chain_castSucc, x.2.val.chain_last])
    (funext fun j ↦ by
      rw [RibbonTableau.chain_castShape, ribbonTableauSuccEquiv_snd_chain,
        ribbonTableauSuccEquiv_symm_chain_castSucc])
  right_inv T := Subtype.ext <| RibbonTableau.ext <| funext fun k ↦
    Fin.lastCases (by simp) (fun j ↦ by simp) k

/-- **Single-partition Murnaghan–Nakayama ribbon-tableau sum formula**: for any partitions
`lam ν : n.Partition` and any ordered part tuple `μ : Fin t → ℕ` whose multiset of entries equals
`ν.parts`, the Specht character value `TauCeti.spechtCharValue lam ν` equals the signed sum
`∑ T, ∏ i, (-1) ^ T.1.stepHeight i` over all ribbon tableaux `T` of shape `lam` with
`T.stepLen = μ`. -/
theorem spechtCharValue_eq_sum_ribbonTableau {n t : ℕ} (lam ν : n.Partition) (μ : Fin t → ℕ)
    (hμ : Multiset.ofList (List.ofFn μ) = ν.parts) :
    spechtCharValue lam ν =
      ∑ T : {T : (ofPartition lam).RibbonTableau t // T.stepLen = μ},
        ∏ i : Fin t, (-1 : ℤ) ^ T.val.stepHeight i := by
  classical
  induction t generalizing n lam ν with
  | zero =>
    have hparts : ν.parts = 0 := by simpa using hμ.symm
    have hn : n = 0 := by rw [← ν.parts_sum, hparts, Multiset.sum_zero]
    subst hn
    obtain rfl : lam = _root_.Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    rw [spechtCharValue_indiscrete]
    have hbot : ofPartition (_root_.Nat.Partition.indiscrete 0) = ⊥ :=
      YoungDiagram.ext (Finset.card_eq_zero.mp (card_ofPartition _))
    let T₀ : {T : (ofPartition (_root_.Nat.Partition.indiscrete 0)).RibbonTableau 0 //
        T.stepLen = μ} := ⟨(ribbonTableauZeroEquiv _).symm ⟨hbot⟩, Subsingleton.elim _ _⟩
    rw [Finset.sum_eq_single T₀]
    · simp
    · intro S _ hne
      exact absurd (Subtype.ext ((ribbonTableauZeroEquiv _).injective (Subsingleton.elim _ _))) hne
    · exact fun habs ↦ absurd (Finset.mem_univ T₀) habs
  | succ t ih =>
    set r := μ (Fin.last t)
    set μ' : Fin t → ℕ := fun j ↦ μ j.castSucc
    have hlist : List.ofFn μ = List.ofFn μ' ++ [r] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have hν_parts : ν.parts = r ::ₘ Multiset.ofList (List.ofFn μ') := by
      rw [← hμ, hlist]; simp
    set s : Multiset ℕ := Multiset.ofList (List.ofFn μ')
    set m : ℕ := s.sum
    let ν' : m.Partition :=
      ⟨s, fun hx ↦ ν.parts_pos (hν_parts ▸ Multiset.mem_cons_of_mem hx), rfl⟩
    have hn : n = r + m := by
      have hs := congrArg Multiset.sum hν_parts; simpa [ν.parts_sum, m] using hs
    have hm_list : (List.ofFn μ').sum = m := by
      change (List.ofFn μ').sum = (List.ofFn μ' : Multiset ℕ).sum; rw [Multiset.sum_coe]
    rw [spechtCharValue_eq_sum_rimHook lam ν ν' hν_parts]
    simp_rw [ih _ ν' μ' rfl, Finset.mul_sum]
    rw [Finset.sum_subtype (p := fun τ : m.Partition ↦ (ofPartition lam).IsRimHook (ofPartition τ))
      _ (fun _ ↦ by simp)]
    refine (Fintype.sum_sigma (f := fun x :
        (Σ τ : {τ : m.Partition // (ofPartition lam).IsRimHook (ofPartition τ)},
          {T' : (ofPartition τ.val).RibbonTableau t // T'.stepLen = μ'}) ↦
        (-1 : ℤ) ^ (ofPartition lam).rimHookHeight (ofPartition x.1.val) *
          ∏ j : Fin t, (-1 : ℤ) ^ x.2.val.stepHeight j)).symm.trans ?_
    refine Fintype.sum_equiv (stepPeelPartitionEquiv lam μ hn hm_list) _ _ fun x ↦ ?_
    rw [Fin.prod_univ_castSucc]
    dsimp only [stepPeelPartitionEquiv, Equiv.coe_fn_mk]
    rw [stepHeight_ribbonTableauSuccEquiv_symm_last, mul_comm]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [stepHeight_ribbonTableauSuccEquiv_symm_castSucc]

/-- **Composition-indexed Murnaghan–Nakayama ribbon-tableau sum formula**: for any partition
`lam : n.Partition` and composition `c : Composition n`, the Specht character value at
`Nat.Partition.ofComposition n c` is the signed sum over ribbon tableaux of shape `lam` with
`T.stepLen = c.blocksFun`. -/
theorem spechtCharValue_ofComposition_eq_sum_ribbonTableau {n : ℕ} (lam : n.Partition)
    (c : Composition n) :
    spechtCharValue lam (_root_.Nat.Partition.ofComposition n c) =
      ∑ T : {T : (ofPartition lam).RibbonTableau c.length // T.stepLen = c.blocksFun},
        ∏ i : Fin c.length, (-1 : ℤ) ^ T.val.stepHeight i :=
  spechtCharValue_eq_sum_ribbonTableau lam (_root_.Nat.Partition.ofComposition n c) c.blocksFun
    (by simp [c.ofFn_blocksFun])

/-- Variant of `YoungDiagram.spechtCharValue_ofComposition_eq_sum_ribbonTableau` for a given
partition `ν : n.Partition` and composition `c : Composition n` refining `ν`. -/
theorem spechtCharValue_eq_sum_ribbonTableau_blocksFun {n : ℕ} (lam ν : n.Partition)
    (c : Composition n) (hc : _root_.Nat.Partition.ofComposition n c = ν) :
    spechtCharValue lam ν =
      ∑ T : {T : (ofPartition lam).RibbonTableau c.length // T.stepLen = c.blocksFun},
        ∏ i : Fin c.length, (-1 : ℤ) ^ T.val.stepHeight i := by
  subst hc; exact spechtCharValue_ofComposition_eq_sum_ribbonTableau lam c

/-- **Diagram-indexed Murnaghan–Nakayama ribbon-tableau sum formula**: for any Young diagram `D`,
partition `ν : D.card.Partition`, and `μ : Fin t → ℕ` with `Multiset.ofList (List.ofFn μ) =
ν.parts`, `TauCeti.spechtCharValue (TauCeti.shapePartition D) ν` equals the signed height sum over
`{T : D.RibbonTableau t // T.stepLen = μ}`. -/
theorem spechtCharValue_shapePartition_eq_sum_ribbonTableau {t : ℕ} (D : YoungDiagram)
    (ν : D.card.Partition) (μ : Fin t → ℕ) (hμ : Multiset.ofList (List.ofFn μ) = ν.parts) :
    spechtCharValue (shapePartition D) ν =
      ∑ T : {T : D.RibbonTableau t // T.stepLen = μ},
        ∏ i : Fin t, (-1 : ℤ) ^ T.val.stepHeight i := by
  rw [spechtCharValue_eq_sum_ribbonTableau (shapePartition D) ν μ hμ]
  have hD : ofPartition (shapePartition D) = D := ofPartition_shapePartition D
  let e : {T : (ofPartition (shapePartition D)).RibbonTableau t // T.stepLen = μ} ≃
      {T : D.RibbonTableau t // T.stepLen = μ} :=
    { toFun := fun T ↦ ⟨T.val.castShape hD, (RibbonTableau.stepLen_castShape _ _).trans T.property⟩
      invFun := fun T ↦ ⟨T.val.castShape hD.symm,
          (RibbonTableau.stepLen_castShape _ _).trans T.property⟩
      left_inv := fun T ↦ Subtype.ext (RibbonTableau.ext rfl)
      right_inv := fun T ↦ Subtype.ext (RibbonTableau.ext rfl) }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end YoungDiagram

/-! ### $r$-Partite Ribbon Tableaux -/

namespace MultiPartition

/-- An **$r$-partite ribbon tableau** of shape `lam : MultiPartition r` and length `t`: a chain of
$r$-partitions from `MultiPartition.empty r` to `lam` such that at each step `i : Fin t`, some
component changes by adding a rim hook while all other components remain unchanged. -/
@[ext]
structure RibbonTableau {r : ℕ} (lam : MultiPartition r) (t : ℕ) where
  /-- The sequence of $r$-partitions along the chain. -/
  chain : Fin (t + 1) → MultiPartition r
  /-- The chain begins at the empty $r$-partition `MultiPartition.empty r`. -/
  chain_zero : chain 0 = empty r
  /-- The chain terminates at `lam`. -/
  chain_last : chain (Fin.last t) = lam
  /-- At each step `i`, there is an active component `j` where `chain i.succ j / chain i.castSucc j`
  is a rim hook and all other components `k ≠ j` are fixed. -/
  exists_isRimHook_step : ∀ i : Fin t,
    ∃ j : Fin r, (chain i.succ j).IsRimHook (chain i.castSucc j) ∧
      ∀ k ≠ j, chain i.succ k = chain i.castSucc k

attribute [simp, grind =] RibbonTableau.chain_zero RibbonTableau.chain_last

/-- Decidable equality on `MultiPartition.RibbonTableau lam t` via its underlying chain. -/
instance instDecidableEqRibbonTableau {r : ℕ} (lam : MultiPartition r) (t : ℕ) :
    DecidableEq (RibbonTableau lam t) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.chain = T₂.chain) RibbonTableau.ext_iff.symm

namespace RibbonTableau

section Basic

variable {r : ℕ} {lam : MultiPartition r} {t : ℕ} (T : RibbonTableau lam t)

/-- Uniqueness of the active component modified at step `i : Fin t`. -/
theorem existsUnique_chain_succ_ne (i : Fin t) :
    ∃! j : Fin r, T.chain i.succ j ≠ T.chain i.castSucc j := by
  obtain ⟨j, hj, hrest⟩ := T.exists_isRimHook_step i
  exact ⟨j, hj.ne.symm, fun k hk ↦ by by_contra hkj; exact hk (hrest k hkj)⟩

/-- Uniqueness of the component carrying a rim hook at step `i : Fin t`. -/
theorem existsUnique_isRimHook_step (i : Fin t) :
    ∃! j : Fin r, (T.chain i.succ j).IsRimHook (T.chain i.castSucc j) := by
  obtain ⟨j, hj, hrest⟩ := T.exists_isRimHook_step i
  exact ⟨j, hj, fun k hk ↦ by by_contra hkj; exact hk.ne.symm (hrest k hkj)⟩

/-- Active component index $f_{\mathbf{T}}(i) \in \mathrm{Fin}\, r$ modified at step `i`. -/
def stepIndex (i : Fin t) : Fin r :=
  Fintype.choose (fun j : Fin r ↦ T.chain i.succ j ≠ T.chain i.castSucc j)
    (T.existsUnique_chain_succ_ne i)

/-- Defining equation for `MultiPartition.RibbonTableau.stepIndex`. -/
theorem stepIndex_def (i : Fin t) :
    T.stepIndex i =
      Fintype.choose (fun j : Fin r ↦ T.chain i.succ j ≠ T.chain i.castSucc j)
        (T.existsUnique_chain_succ_ne i) := (rfl)

/-- At step `i`, the active component `T.stepIndex i` changes by a rim hook. -/
@[simp]
theorem isRimHook_stepIndex (i : Fin t) :
    (T.chain i.succ (T.stepIndex i)).IsRimHook (T.chain i.castSucc (T.stepIndex i)) := by
  obtain ⟨j, hj, hrest⟩ := T.exists_isRimHook_step i
  have hne : T.chain i.succ (T.stepIndex i) ≠ T.chain i.castSucc (T.stepIndex i) :=
    Fintype.choose_spec (fun j : Fin r ↦ T.chain i.succ j ≠ T.chain i.castSucc j)
      (T.existsUnique_chain_succ_ne i)
  have heq : T.stepIndex i = j := by by_contra hkj; exact hne (hrest (T.stepIndex i) hkj)
  rwa [heq]

/-- Every component `k ≠ T.stepIndex i` is unchanged at step `i`. -/
@[simp, grind =]
theorem chain_succ_eq_of_ne_stepIndex (i : Fin t) {k : Fin r} (hk : k ≠ T.stepIndex i) :
    T.chain i.succ k = T.chain i.castSucc k := by
  by_contra hne
  exact hk ((T.existsUnique_chain_succ_ne i).unique hne (T.isRimHook_stepIndex i).ne.symm)

/-- Characterization of `T.stepIndex i = j` by the rim-hook condition in component `j`. -/
@[simp]
theorem stepIndex_eq_iff (i : Fin t) (j : Fin r) :
    T.stepIndex i = j ↔ (T.chain i.succ j).IsRimHook (T.chain i.castSucc j) :=
  ⟨fun h ↦ h ▸ T.isRimHook_stepIndex i,
    fun hj ↦ (T.existsUnique_isRimHook_step i).unique (T.isRimHook_stepIndex i) hj⟩

/-- Number of cells $\ell_{\mathbf{T}}(i)$ of the rim hook added at step `i`. -/
def stepLen (i : Fin t) : ℕ :=
  (T.chain i.succ (T.stepIndex i)).card - (T.chain i.castSucc (T.stepIndex i)).card

/-- Defining equation for `MultiPartition.RibbonTableau.stepLen`. -/
theorem stepLen_def (i : Fin t) :
    T.stepLen i =
      (T.chain i.succ (T.stepIndex i)).card - (T.chain i.castSucc (T.stepIndex i)).card := (rfl)

/-- Height $\mathrm{ht}_{\mathbf{T}}(i)$ of the rim hook added at step `i`. -/
def stepHeight (i : Fin t) : ℕ :=
  (T.chain i.succ (T.stepIndex i)).rimHookHeight (T.chain i.castSucc (T.stepIndex i))

/-- Defining equation for `MultiPartition.RibbonTableau.stepHeight`. -/
theorem stepHeight_def (i : Fin t) :
    T.stepHeight i =
      (T.chain i.succ (T.stepIndex i)).rimHookHeight (T.chain i.castSucc (T.stepIndex i)) := (rfl)

/-- Every step of an $r$-partite ribbon tableau adds a positive number of cells. -/
theorem stepLen_pos (i : Fin t) : 0 < T.stepLen i := by
  have hlt := (T.isRimHook_stepIndex i).card_lt; rw [stepLen_def]; omega

/-- Componentwise cardinality increment at step `i`: component `j` gains `T.stepLen i` cells if
`T.stepIndex i = j` and `0` cells otherwise. -/
theorem card_chain_succ_apply (i : Fin t) (j : Fin r) :
    (T.chain i.succ j).card =
      (T.chain i.castSucc j).card + if T.stepIndex i = j then T.stepLen i else 0 := by
  by_cases hj : T.stepIndex i = j
  · subst hj
    have hlt := (T.isRimHook_stepIndex i).card_lt; rw [ite_eq_left rfl, stepLen_def]; omega
  · rw [ite_eq_right hj, T.chain_succ_eq_of_ne_stepIndex i (Ne.symm hj), add_zero]

/-- Total size increment at step `i`: `size (T.chain i.succ) = size (T.chain i.castSucc) +
T.stepLen i`. -/
@[simp, grind =]
theorem size_chain_succ (i : Fin t) :
    size (T.chain i.succ) = size (T.chain i.castSucc) + T.stepLen i := by
  rw [size_def, size_def]; simp_rw [T.card_chain_succ_apply i, Finset.sum_add_distrib]; simp

/-- The step lengths of any $r$-partite ribbon tableau `T : RibbonTableau lam t` sum to
`size lam`. -/
@[simp, grind =]
theorem sum_stepLen : ∑ i : Fin t, T.stepLen i = size lam := by
  have h := add_sum_fin_eq (fun k ↦ size (T.chain k)) T.stepLen T.size_chain_succ
  simpa using h

/-- **Fiber size identity**: for each component `j : Fin r`, the step lengths of the steps acting
on component `j` sum to `(lam j).card`. -/
theorem sum_stepLen_filter_stepIndex (j : Fin r) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ T.stepIndex i = j), T.stepLen i) = (lam j).card := by
  have h := add_sum_fin_eq (fun k ↦ (T.chain k j).card)
    (fun i ↦ if T.stepIndex i = j then T.stepLen i else 0)
    (fun i ↦ T.card_chain_succ_apply i j)
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rw [T.chain_zero, empty_apply, hbot, zero_add, T.chain_last, ← Finset.sum_filter] at h; exact h

end Basic

end RibbonTableau

/-- **The `r = 1` equivalence**: $1$-partite ribbon tableaux of shape `fun _ : Fin 1 ↦ D` identify
canonically with single-diagram ribbon tableaux `D.RibbonTableau t`, preserving step lengths and
step heights. -/
def ribbonTableauFinOneEquiv (D : YoungDiagram) (t : ℕ) :
    RibbonTableau (fun _ : Fin 1 ↦ D) t ≃ D.RibbonTableau t where
  toFun T :=
    { chain := fun k ↦ T.chain k 0
      chain_zero := by simp
      chain_last := congrFun T.chain_last 0
      isRimHook_step := fun i ↦ by
        obtain ⟨j, hj, _⟩ := T.exists_isRimHook_step i; rwa [Subsingleton.elim j 0] at hj }
  invFun S :=
    { chain := fun k _ ↦ S.chain k
      chain_zero := funext fun _ ↦ S.chain_zero
      chain_last := funext fun _ ↦ S.chain_last
      exists_isRimHook_step := fun i ↦
        ⟨0, S.isRimHook_step i, fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩ }
  left_inv T := RibbonTableau.ext <| funext fun k ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]
  right_inv S := YoungDiagram.RibbonTableau.ext <| funext fun _ ↦ rfl

@[simp, grind =]
theorem ribbonTableauFinOneEquiv_chain (D : YoungDiagram) (t : ℕ)
    (T : RibbonTableau (fun _ : Fin 1 ↦ D) t) (k : Fin (t + 1)) :
    (ribbonTableauFinOneEquiv D t T).chain k = T.chain k 0 := (rfl)

@[simp, grind =]
theorem ribbonTableauFinOneEquiv_symm_chain (D : YoungDiagram) (t : ℕ) (S : D.RibbonTableau t)
    (k : Fin (t + 1)) (j : Fin 1) :
    ((ribbonTableauFinOneEquiv D t).symm S).chain k j = S.chain k := (rfl)

@[simp, grind =]
theorem stepLen_ribbonTableauFinOneEquiv (D : YoungDiagram) (t : ℕ)
    (T : RibbonTableau (fun _ : Fin 1 ↦ D) t) (i : Fin t) :
    (ribbonTableauFinOneEquiv D t T).stepLen i = T.stepLen i := by
  rw [YoungDiagram.RibbonTableau.stepLen_def, RibbonTableau.stepLen_def,
    Subsingleton.elim (T.stepIndex i) 0]; rfl

@[simp, grind =]
theorem stepHeight_ribbonTableauFinOneEquiv (D : YoungDiagram) (t : ℕ)
    (T : RibbonTableau (fun _ : Fin 1 ↦ D) t) (i : Fin t) :
    (ribbonTableauFinOneEquiv D t T).stepHeight i = T.stepHeight i := by
  rw [YoungDiagram.RibbonTableau.stepHeight_def, RibbonTableau.stepHeight_def,
    Subsingleton.elim (T.stepIndex i) 0]; rfl

@[simp, grind =]
theorem stepLen_ribbonTableauFinOneEquiv_symm (D : YoungDiagram) (t : ℕ)
    (S : D.RibbonTableau t) (i : Fin t) :
    ((ribbonTableauFinOneEquiv D t).symm S).stepLen i = S.stepLen i := by
  rw [← stepLen_ribbonTableauFinOneEquiv D t ((ribbonTableauFinOneEquiv D t).symm S) i,
    Equiv.apply_symm_apply]

@[simp, grind =]
theorem stepHeight_ribbonTableauFinOneEquiv_symm (D : YoungDiagram) (t : ℕ)
    (S : D.RibbonTableau t) (i : Fin t) :
    ((ribbonTableauFinOneEquiv D t).symm S).stepHeight i = S.stepHeight i := by
  rw [← stepHeight_ribbonTableauFinOneEquiv D t ((ribbonTableauFinOneEquiv D t).symm S) i,
    Equiv.apply_symm_apply]

/-! ### Canonical Fiber Decomposition and Weighted Murnaghan–Nakayama Factorization -/

/-- Order-preserving embedding enumerating the fiber `{i : Fin t | f i = j}` in strictly increasing
order of step index. -/
def fiberOrderEmb {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    Fin (Finset.univ.filter fun i ↦ f i = j).card ↪o Fin t :=
  (Finset.univ.filter fun i ↦ f i = j).orderEmbOfFin rfl

/-- Defining equation for `MultiPartition.fiberOrderEmb`. -/
theorem fiberOrderEmb_def {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    fiberOrderEmb f j = (Finset.univ.filter fun i ↦ f i = j).orderEmbOfFin rfl := (rfl)

/-- Evaluating `f` at any index in the image of `fiberOrderEmb f j` returns `j`. -/
theorem apply_fiberOrderEmb {r t : ℕ} (f : Fin t → Fin r) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    f (fiberOrderEmb f j m) = j :=
  (Finset.mem_filter.mp ((Finset.univ.filter fun i ↦ f i = j).orderEmbOfFin_mem rfl m)).2

@[simp, grind =]
theorem map_fiberOrderEmb_univ {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    Finset.map (fiberOrderEmb f j).toEmbedding Finset.univ =
      Finset.univ.filter (fun i ↦ f i = j) :=
  Finset.map_orderEmbOfFin_univ _ rfl

private theorem exists_fiberOrderEmb_eq {r t : ℕ} (f : Fin t → Fin r) {i : Fin t} {j : Fin r}
    (hij : f i = j) :
    ∃ m : Fin (Finset.univ.filter fun x ↦ f x = j).card, fiberOrderEmb f j m = i := by
  have hi : i ∈ Set.range (fiberOrderEmb f j) := by
    rw [fiberOrderEmb_def, Finset.range_orderEmbOfFin]; simp [hij]
  exact hi

private def fiberCountBefore {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) (k : Fin (t + 1)) :
    Fin ((Finset.univ.filter fun i ↦ f i = j).card + 1) :=
  ⟨((Finset.univ.filter fun i ↦ f i = j).filter fun i ↦ i.castSucc < k).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

private theorem fiberCountBefore_zero {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    fiberCountBefore f j 0 = 0 := by apply Fin.ext; simp [fiberCountBefore]

private theorem fiberCountBefore_last {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    fiberCountBefore f j (Fin.last t) =
      Fin.last (Finset.univ.filter fun i ↦ f i = j).card := by
  apply Fin.ext; dsimp only [fiberCountBefore, Fin.val_last]; congr 1
  exact Finset.filter_true_of_mem fun i _ ↦ Fin.castSucc_lt_last i

private theorem fiberCountBefore_succ_of_ne {r t : ℕ} (f : Fin t → Fin r) {i : Fin t} {j : Fin r}
    (hij : f i ≠ j) :
    fiberCountBefore f j i.succ = fiberCountBefore f j i.castSucc := by
  apply Fin.ext; dsimp only [fiberCountBefore]; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hfx ↦ ?_
  have hval_ne : x.val ≠ i.val := fun h ↦ hij ((Fin.ext h) ▸ hfx)
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega

private theorem fiberCountBefore_castSucc_fiberOrderEmb {r t : ℕ} (f : Fin t → Fin r) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    fiberCountBefore f j (fiberOrderEmb f j m).castSucc = m.castSucc := by
  apply Fin.ext; dsimp only [fiberCountBefore, Fin.val_castSucc]
  rw [← Fin.card_Iio m]; symm
  refine Finset.card_bij (fun p _ ↦ fiberOrderEmb f j p) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, apply_fiberOrderEmb f j p⟩,
        Fin.castSucc_lt_castSucc_iff.mpr
          ((fiberOrderEmb f j).lt_iff_lt.mpr (Finset.mem_Iio.mp hp))⟩
  · exact fun _ _ _ _ h ↦ (fiberOrderEmb f j).injective h
  · intro x hx
    obtain ⟨hxf, hlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨m', rfl⟩ := exists_fiberOrderEmb_eq f (Finset.mem_filter.mp hxf).2
    exact ⟨m', Finset.mem_Iio.mpr
      ((fiberOrderEmb f j).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp hlt)), rfl⟩

private theorem fiberCountBefore_succ_fiberOrderEmb {r t : ℕ} (f : Fin t → Fin r) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    fiberCountBefore f j (fiberOrderEmb f j m).succ = m.succ := by
  apply Fin.ext
  have hcast := congrArg Fin.val (fiberCountBefore_castSucc_fiberOrderEmb f j m)
  dsimp only [fiberCountBefore, Fin.val_castSucc, Fin.val_succ] at hcast ⊢
  have hsplit : ((Finset.univ.filter fun i ↦ f i = j).filter
        fun x ↦ x.castSucc < (fiberOrderEmb f j m).succ) =
      insert (fiberOrderEmb f j m)
        ((Finset.univ.filter fun i ↦ f i = j).filter
          fun x ↦ x.castSucc < (fiberOrderEmb f j m).castSucc) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    refine ⟨fun ⟨hxs, hlt⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hval | hlt'
      · exact Or.inl (Fin.ext hval)
      · exact Or.inr ⟨hxs, hlt'⟩
    · rintro (rfl | ⟨hxs, hlt'⟩)
      · exact ⟨⟨Finset.mem_univ _, apply_fiberOrderEmb f j m⟩, Nat.lt_succ_self _⟩
      · exact ⟨hxs, Nat.lt_succ_of_lt hlt'⟩
  have hnotMem : fiberOrderEmb f j m ∉
      (Finset.univ.filter fun i ↦ f i = j).filter
        fun x ↦ x.castSucc < (fiberOrderEmb f j m).castSucc := by simp
  rw [hsplit, Finset.card_insert_of_notMem hnotMem, hcast]

private def fiberTime {r t : ℕ} (f : Fin t → Fin r) (j : Fin r) :
    Fin ((Finset.univ.filter fun i ↦ f i = j).card + 1) → Fin (t + 1) :=
  Fin.cases 0 fun m ↦ (fiberOrderEmb f j m).succ

private theorem fiberCountBefore_fiberTime {r t : ℕ} (f : Fin t → Fin r) (j : Fin r)
    (p : Fin ((Finset.univ.filter fun i ↦ f i = j).card + 1)) :
    fiberCountBefore f j (fiberTime f j p) = p :=
  Fin.cases (fiberCountBefore_zero f j) (fiberCountBefore_succ_fiberOrderEmb f j) p

private theorem chain_eq_of_le_of_forall_ne {r t : ℕ} {lam : MultiPartition r}
    (T : RibbonTableau lam t) (j : Fin r) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < t + 1),
      (∀ i : Fin t, a ≤ i.val → i.val < b → T.stepIndex i ≠ j) →
      T.chain ⟨a, lt_of_le_of_lt hab hb⟩ j = T.chain ⟨b, hb⟩ j := by
  intro a b; induction b with
  | zero =>
    intro hab _ _
    obtain rfl : a = 0 := by omega
    rfl
  | succ b ih =>
    intro hab hb hne
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · rw [ih (by omega) (by omega) fun i hai hib ↦ hne i hai (by omega)]
      let i : Fin t := ⟨b, by omega⟩
      have hne_i : j ≠ T.stepIndex i := Ne.symm (hne i (by dsimp [i]; omega) (Nat.lt_succ_self b))
      exact (T.chain_succ_eq_of_ne_stepIndex i hne_i).symm

private theorem chain_eq_of_fiberCountBefore_eq {r t : ℕ} {lam : MultiPartition r}
    {f : Fin t → Fin r} (T : RibbonTableau lam t) (hT : T.stepIndex = f) (j : Fin r)
    {k₁ k₂ : Fin (t + 1)} (hcount : fiberCountBefore f j k₁ = fiberCountBefore f j k₂) :
    T.chain k₁ j = T.chain k₂ j := by
  suffices hle_case : ∀ {u v : Fin (t + 1)}, u ≤ v →
      fiberCountBefore f j u = fiberCountBefore f j v → T.chain u j = T.chain v j by
    rcases le_total k₁ k₂ with hle | hle
    · exact hle_case hle hcount
    · exact (hle_case hle hcount.symm).symm
  intro u v huv hc
  refine chain_eq_of_le_of_forall_ne T j huv v.isLt fun i hui hiv hidx ↦ ?_
  rw [hT] at hidx
  have hsub : ((Finset.univ.filter fun x : Fin t ↦ f x = j).filter fun x ↦ x.castSucc < u) ⊂
      ((Finset.univ.filter fun x : Fin t ↦ f x = j).filter fun x ↦ x.castSucc < v) := by
    rw [Finset.ssubset_iff_of_subset (fun x hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 huv⟩)]
    refine ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hidx⟩, hiv⟩, ?_⟩
    simp only [Finset.mem_filter, Fin.lt_def, Fin.val_castSucc]; omega
  have hlt_card := Finset.card_lt_card hsub
  have heq_card := congrArg Fin.val hc; dsimp only [fiberCountBefore] at heq_card; omega

private theorem chain_fiberTime_castSucc {r t : ℕ} {lam : MultiPartition r} {f : Fin t → Fin r}
    (T : {T : RibbonTableau lam t // T.stepIndex = f}) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    T.val.chain (fiberTime f j m.castSucc) j = T.val.chain (fiberOrderEmb f j m).castSucc j :=
  chain_eq_of_fiberCountBefore_eq T.val T.property j
    ((fiberCountBefore_fiberTime f j m.castSucc).trans
      (fiberCountBefore_castSucc_fiberOrderEmb f j m).symm)

private theorem isRimHook_fiberCountBefore {r t : ℕ} {lam : MultiPartition r} (f : Fin t → Fin r)
    (F : ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card)
    (i : Fin t) :
    ((F (f i)).chain (fiberCountBefore f (f i) i.succ)).IsRimHook
      ((F (f i)).chain (fiberCountBefore f (f i) i.castSucc)) := by
  obtain ⟨m, hm⟩ := exists_fiberOrderEmb_eq f (i := i) (j := f i) rfl
  have h1 := fiberCountBefore_succ_fiberOrderEmb f (f i) m
  have h2 := fiberCountBefore_castSucc_fiberOrderEmb f (f i) m
  rw [hm] at h1 h2; rw [h1, h2]; exact (F (f i)).isRimHook_step m

/-- **Fixed-step-index fiber equivalence**: $r$-partite ribbon tableaux `T : RibbonTableau lam t`
with `T.stepIndex = f` correspond bijectively to $r$-tuples of single-diagram ribbon tableaux
`∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card`. -/
def stepIndexFiberEquiv {r : ℕ} (lam : MultiPartition r) (t : ℕ) (f : Fin t → Fin r) :
    {T : RibbonTableau lam t // T.stepIndex = f} ≃
      ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card where
  toFun T j :=
    { chain := fun p ↦ T.val.chain (fiberTime f j p) j
      chain_zero := by dsimp only [fiberTime, Fin.cases_zero]; rw [T.val.chain_zero, empty_apply]
      chain_last := by
        rw [chain_eq_of_fiberCountBefore_eq T.val T.property j
          ((fiberCountBefore_fiberTime f j _).trans (fiberCountBefore_last f j).symm)]
        exact congrFun T.val.chain_last j
      isRimHook_step := fun m ↦ by
        change (T.val.chain (fiberOrderEmb f j m).succ j).IsRimHook _
        rw [chain_fiberTime_castSucc T j m]
        exact (T.val.stepIndex_eq_iff (fiberOrderEmb f j m) j).mp
          ((congrFun T.property _).trans (apply_fiberOrderEmb f j m)) }
  invFun F :=
    ⟨{ chain := fun k j ↦ (F j).chain (fiberCountBefore f j k)
       chain_zero := funext fun j ↦ by rw [fiberCountBefore_zero, (F j).chain_zero, empty_apply]
       chain_last := funext fun j ↦ by rw [fiberCountBefore_last, (F j).chain_last]
       exists_isRimHook_step := fun i ↦
         ⟨f i, isRimHook_fiberCountBefore f F i,
           fun _ hk ↦ by rw [fiberCountBefore_succ_of_ne f (Ne.symm hk)]⟩ },
      funext fun i ↦ (RibbonTableau.stepIndex_eq_iff _ i (f i)).mpr
        (isRimHook_fiberCountBefore f F i)⟩
  left_inv T := Subtype.ext <| RibbonTableau.ext <| funext fun k ↦ funext fun j ↦
    chain_eq_of_fiberCountBefore_eq T.val T.property j (fiberCountBefore_fiberTime f j _)
  right_inv F := funext fun j ↦ YoungDiagram.RibbonTableau.ext <| funext fun p ↦ by
    dsimp only; rw [fiberCountBefore_fiberTime]

@[simp, grind =]
theorem stepIndexFiberEquiv_chain_succ {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (f : Fin t → Fin r) (T : {T : RibbonTableau lam t // T.stepIndex = f}) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    (stepIndexFiberEquiv lam t f T j).chain m.succ = T.val.chain (fiberOrderEmb f j m).succ j :=
  (rfl)

@[simp, grind =]
theorem stepIndex_stepIndexFiberEquiv_symm {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (f : Fin t → Fin r)
    (F : ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card) :
    ((stepIndexFiberEquiv lam t f).symm F).val.stepIndex = f :=
  ((stepIndexFiberEquiv lam t f).symm F).property

/-- Unfiltered fiber decomposition of `MultiPartition.RibbonTableau lam t` by `stepIndex`. -/
def ribbonTableauEquivSigma {r : ℕ} (lam : MultiPartition r) (t : ℕ) :
    RibbonTableau lam t ≃
      Σ f : Fin t → Fin r,
        ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card :=
  (Equiv.sigmaFiberEquiv RibbonTableau.stepIndex).symm.trans
    (Equiv.sigmaCongrRight (stepIndexFiberEquiv lam t))

@[simp, grind =]
theorem ribbonTableauEquivSigma_fst {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (T : RibbonTableau lam t) :
    (ribbonTableauEquivSigma lam t T).1 = T.stepIndex := (rfl)

@[simp, grind =]
theorem stepIndex_ribbonTableauEquivSigma_symm {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (p : Σ f : Fin t → Fin r,
      ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card) :
    ((ribbonTableauEquivSigma lam t).symm p).stepIndex = p.1 :=
  ((stepIndexFiberEquiv lam t p.1).symm p.2).property

/-- Constructive `Fintype` instance on `MultiPartition.RibbonTableau lam t` via its canonical
fiber decomposition into single-diagram ribbon tableaux. -/
instance instFintypeRibbonTableau {r : ℕ} (lam : MultiPartition r) (t : ℕ) :
    Fintype (RibbonTableau lam t) :=
  Fintype.ofEquiv _ (ribbonTableauEquivSigma lam t).symm

/-- Under `stepIndexFiberEquiv`, step lengths in component `j` pull back `T.1.stepLen` along
`fiberOrderEmb f j`. -/
@[simp, grind =]
theorem stepLen_stepIndexFiberEquiv {r : ℕ} (lam : MultiPartition r) (t : ℕ) (f : Fin t → Fin r)
    (T : {T : RibbonTableau lam t // T.stepIndex = f}) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    (stepIndexFiberEquiv lam t f T j).stepLen m = T.val.stepLen (fiberOrderEmb f j m) := by
  have hidx : T.val.stepIndex (fiberOrderEmb f j m) = j :=
    (congrFun T.property _).trans (apply_fiberOrderEmb f j m)
  rw [YoungDiagram.RibbonTableau.stepLen_def, RibbonTableau.stepLen_def, hidx]
  change (T.val.chain (fiberOrderEmb f j m).succ j).card -
      (T.val.chain (fiberTime f j m.castSucc) j).card = _
  rw [chain_fiberTime_castSucc T j m]

/-- Under `stepIndexFiberEquiv`, step heights in component `j` pull back `T.1.stepHeight` along
`fiberOrderEmb f j`. -/
@[simp, grind =]
theorem stepHeight_stepIndexFiberEquiv {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (f : Fin t → Fin r) (T : {T : RibbonTableau lam t // T.stepIndex = f}) (j : Fin r)
    (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    (stepIndexFiberEquiv lam t f T j).stepHeight m = T.val.stepHeight (fiberOrderEmb f j m) := by
  have hidx : T.val.stepIndex (fiberOrderEmb f j m) = j :=
    (congrFun T.property _).trans (apply_fiberOrderEmb f j m)
  rw [YoungDiagram.RibbonTableau.stepHeight_def, RibbonTableau.stepHeight_def, hidx]
  change (T.val.chain (fiberOrderEmb f j m).succ j).rimHookHeight
      (T.val.chain (fiberTime f j m.castSucc) j) = _
  rw [chain_fiberTime_castSucc T j m]

@[simp, grind =]
theorem stepLen_stepIndexFiberEquiv_symm {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (f : Fin t → Fin r)
    (F : ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card)
    (j : Fin r) (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    ((stepIndexFiberEquiv lam t f).symm F).val.stepLen (fiberOrderEmb f j m) =
      (F j).stepLen m := by
  rw [← stepLen_stepIndexFiberEquiv lam t f ((stepIndexFiberEquiv lam t f).symm F) j m,
    Equiv.apply_symm_apply]

@[simp, grind =]
theorem stepHeight_stepIndexFiberEquiv_symm {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (f : Fin t → Fin r)
    (F : ∀ j : Fin r, (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card)
    (j : Fin r) (m : Fin (Finset.univ.filter fun i ↦ f i = j).card) :
    ((stepIndexFiberEquiv lam t f).symm F).val.stepHeight (fiberOrderEmb f j m) =
      (F j).stepHeight m := by
  rw [← stepHeight_stepIndexFiberEquiv lam t f ((stepIndexFiberEquiv lam t f).symm F) j m,
    Equiv.apply_symm_apply]

private theorem sigma_fiber_ext {r t : ℕ} {lam : MultiPartition r} {μ : Fin t → ℕ}
    {a b : Σ f : {f : Fin t → Fin r //
        ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
      ∀ j : Fin r,
        {T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f.val i = j).card //
          T_j.stepLen = μ ∘ fiberOrderEmb f.val j}}
    (hf : a.1.val = b.1.val)
    (hchain : ∀ (j : Fin r) (p : Fin ((Finset.univ.filter fun i ↦ b.1.val i = j).card + 1)),
      (a.2 j).val.chain (Fin.cast (by rw [hf]) p) = (b.2 j).val.chain p) :
    a = b := by
  rcases a with ⟨⟨f₁, _⟩, F₁⟩; rcases b with ⟨⟨f₂, _⟩, F₂⟩
  dsimp only at hf hchain; subst hf
  exact Sigma.ext (Subtype.ext rfl)
    (heq_of_eq (funext fun j ↦ Subtype.ext (YoungDiagram.RibbonTableau.ext (funext (hchain j)))))

/-- **Canonical step-length-filtered fiber decomposition**: $r$-partite ribbon tableaux
`T : RibbonTableau lam t` with `T.stepLen = μ` decompose canonically by their size-compatible
step-index map `f : Fin t → Fin r` and $r$-tuples of single-diagram ribbon tableaux
`T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f i = j).card` with
`T_j.stepLen = μ ∘ fiberOrderEmb f j`. -/
def ribbonTableauStepLenEquiv {r : ℕ} (lam : MultiPartition r) (t : ℕ) (μ : Fin t → ℕ) :
    {T : RibbonTableau lam t // T.stepLen = μ} ≃
      Σ f : {f : Fin t → Fin r //
          ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
        ∀ j : Fin r,
          {T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f.val i = j).card //
            T_j.stepLen = μ ∘ fiberOrderEmb f.val j} where
  toFun T :=
    ⟨⟨T.val.stepIndex, fun j ↦
        (Finset.sum_congr rfl fun i _ ↦ (congrFun T.property i).symm).trans
          (T.val.sum_stepLen_filter_stepIndex j)⟩,
      fun j ↦
        ⟨stepIndexFiberEquiv lam t T.val.stepIndex ⟨T.val, rfl⟩ j,
          funext fun m ↦
            (stepLen_stepIndexFiberEquiv lam t T.val.stepIndex ⟨T.val, rfl⟩ j m).trans
              (congrFun T.property (fiberOrderEmb T.val.stepIndex j m))⟩⟩
  invFun p :=
    ⟨((stepIndexFiberEquiv lam t p.1.val).symm fun j ↦ (p.2 j).val).val,
      funext fun i ↦ by
        obtain ⟨m, hm⟩ := exists_fiberOrderEmb_eq p.1.val (i := i) (j := p.1.val i) rfl
        have hlen := stepLen_stepIndexFiberEquiv_symm lam t p.1.val (fun k ↦ (p.2 k).val)
            (p.1.val i) m
        rw [hm] at hlen; rw [hlen, congrFun (p.2 (p.1.val i)).property m, Function.comp_apply, hm]⟩
  left_inv T := Subtype.ext <| RibbonTableau.ext <| funext fun k ↦ funext fun j ↦
    chain_eq_of_fiberCountBefore_eq T.val rfl j (fiberCountBefore_fiberTime T.val.stepIndex j _)
  right_inv p := by
    have hf : ((stepIndexFiberEquiv lam t p.1.val).symm fun j ↦ (p.2 j).val).val.stepIndex =
        p.1.val :=
      ((stepIndexFiberEquiv lam t p.1.val).symm fun j ↦ (p.2 j).val).property
    refine sigma_fiber_ext hf fun j q ↦ ?_
    change ((p.2 j).val.chain (fiberCountBefore p.1.val j
      (fiberTime ((stepIndexFiberEquiv lam t p.1.val).symm fun k ↦ (p.2 k).val).val.stepIndex j
        (Fin.cast _ q)))) = (p.2 j).val.chain q
    have htime : fiberTime ((stepIndexFiberEquiv lam t p.1.val).symm fun k ↦
        (p.2 k).val).val.stepIndex j
        (Fin.cast (by rw [hf]) q) = fiberTime p.1.val j q := by
      generalize ((stepIndexFiberEquiv lam t p.1.val).symm fun k ↦ (p.2 k).val).val.stepIndex =
          g at hf ⊢
      subst hf; rfl
    rw [htime, fiberCountBefore_fiberTime]

@[simp, grind =]
theorem ribbonTableauStepLenEquiv_fst_coe {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (μ : Fin t → ℕ) (T : {T : RibbonTableau lam t // T.stepLen = μ}) :
    ((ribbonTableauStepLenEquiv lam t μ T).1 : Fin t → Fin r) = T.val.stepIndex := (rfl)

@[simp, grind =]
theorem ribbonTableauStepLenEquiv_symm_stepIndex {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (μ : Fin t → ℕ)
    (p : Σ f : {f : Fin t → Fin r //
        ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
      ∀ j : Fin r,
        {T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f.val i = j).card //
          T_j.stepLen = μ ∘ fiberOrderEmb f.val j}) :
    ((ribbonTableauStepLenEquiv lam t μ).symm p).val.stepIndex = p.1.val :=
  ((stepIndexFiberEquiv lam t p.1.val).symm fun j ↦ (p.2 j).val).property

@[simp, grind =]
theorem ribbonTableauStepLenEquiv_symm_stepHeight {r : ℕ} (lam : MultiPartition r) (t : ℕ)
    (μ : Fin t → ℕ)
    (p : Σ f : {f : Fin t → Fin r //
        ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
      ∀ j : Fin r,
        {T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f.val i = j).card //
          T_j.stepLen = μ ∘ fiberOrderEmb f.val j})
    (j : Fin r) (m : Fin (Finset.univ.filter fun i ↦ p.1.val i = j).card) :
    ((ribbonTableauStepLenEquiv lam t μ).symm p).val.stepHeight (fiberOrderEmb p.1.val j m) =
      (p.2 j).val.stepHeight m :=
  stepHeight_stepIndexFiberEquiv_symm lam t p.1.val (fun k ↦ (p.2 k).val) j m

/-- **Weighted ribbon-tableau sum factorization theorem**: over any commutative ring `R`, for any
`lam : MultiPartition r`, `t : ℕ`, `μ : Fin t → ℕ`, and step weights `w : Fin r → Fin t → R`, the
signed step-weighted sum over `{T : RibbonTableau lam t // T.stepLen = μ}` factors by step-index
fibers into `(∏ i, w (f.1 i) i)` times the product over `j : Fin r` of the single-diagram signed
height sums. -/
theorem sum_ribbonTableau_prod_eq {R : Type*} [CommRing R] {r : ℕ} (lam : MultiPartition r)
    (t : ℕ) (μ : Fin t → ℕ) (w : Fin r → Fin t → R) :
    (∑ T : {T : RibbonTableau lam t // T.stepLen = μ},
        ∏ i : Fin t, w (T.val.stepIndex i) i * (-1 : R) ^ T.val.stepHeight i) =
      ∑ f : {f : Fin t → Fin r //
          ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
        (∏ i : Fin t, w (f.val i) i) *
          ∏ j : Fin r,
            ∑ T_j : {T_j : (lam j).RibbonTableau (Finset.univ.filter fun i ↦ f.val i = j).card //
                T_j.stepLen = μ ∘ fiberOrderEmb f.val j},
              ∏ m : Fin (Finset.univ.filter fun i ↦ f.val i = j).card,
                (-1 : R) ^ T_j.val.stepHeight m := by
  rw [← Fintype.sum_equiv (ribbonTableauStepLenEquiv lam t μ).symm _ _ (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have hw : (∏ i : Fin t, w (((ribbonTableauStepLenEquiv lam t μ).symm ⟨f, F⟩).val.stepIndex i) i) =
      ∏ i : Fin t, w (f.val i) i := by rw [ribbonTableauStepLenEquiv_symm_stepIndex]
  rw [hw]; congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (g := f.val) (fun i _ ↦ Finset.mem_univ (f.val i))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hprod := Finset.prod_map Finset.univ (fiberOrderEmb f.val j).toEmbedding
    (fun i ↦ (-1 : R) ^ (((ribbonTableauStepLenEquiv lam t μ).symm ⟨f, F⟩).val.stepHeight i))
  rw [map_fiberOrderEmb_univ] at hprod; rw [hprod]
  exact Finset.prod_congr rfl fun m _ ↦
    congrArg ((-1 : R) ^ ·) (ribbonTableauStepLenEquiv_symm_stepHeight lam t μ ⟨f, F⟩ j m)

/-- Partition of `(lam j).card` formed by the step lengths `μ i` over the `j`-th fiber of a
size-compatible step-index map `f`. -/
def fiberPartition {r t : ℕ} {lam : MultiPartition r} {μ : Fin t → ℕ}
    (f : {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card})
    (j : Fin r) : (lam j).card.Partition :=
  Nat.Partition.ofSums (lam j).card
    (Multiset.ofList (List.ofFn (μ ∘ fiberOrderEmb f.val j)))
    (by
      have hsum := Finset.sum_map Finset.univ (fiberOrderEmb f.val j).toEmbedding μ
      rw [map_fiberOrderEmb_univ] at hsum
      change (List.ofFn (μ ∘ fiberOrderEmb f.val j) : Multiset ℕ).sum = (lam j).card
      rw [Multiset.sum_coe, List.sum_ofFn]
      exact hsum.symm.trans (f.property j))

/-- Defining equation for `MultiPartition.fiberPartition`. -/
theorem fiberPartition_def {r t : ℕ} {lam : MultiPartition r} {μ : Fin t → ℕ}
    (f : {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card})
    (j : Fin r) :
    fiberPartition f j =
      Nat.Partition.ofSums (lam j).card
        (Multiset.ofList (List.ofFn (μ ∘ fiberOrderEmb f.val j)))
        (by
          have hsum := Finset.sum_map Finset.univ (fiberOrderEmb f.val j).toEmbedding μ
          rw [map_fiberOrderEmb_univ] at hsum
          change (List.ofFn (μ ∘ fiberOrderEmb f.val j) : Multiset ℕ).sum = (lam j).card
          rw [Multiset.sum_coe, List.sum_ofFn]
          exact hsum.symm.trans (f.property j)) := (rfl)

/-- When all entries of `μ` are positive, the parts multiset of `fiberPartition f j` is
`Multiset.ofList (List.ofFn (μ ∘ fiberOrderEmb f.1 j))`. -/
@[simp, grind =]
theorem parts_fiberPartition {r t : ℕ} {lam : MultiPartition r} {μ : Fin t → ℕ}
    (hμ : ∀ i : Fin t, 0 < μ i)
    (f : {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card})
    (j : Fin r) :
    (fiberPartition f j).parts = Multiset.ofList (List.ofFn (μ ∘ fiberOrderEmb f.val j)) := by
  rw [fiberPartition_def, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx; rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨m, rfl⟩; exact (hμ _).ne'

/-- **Wreath-product Murnaghan–Nakayama ribbon-tableau factorization**: when `∀ i, 0 < μ i`, the
step-weighted signed sum over `{T : RibbonTableau lam t // T.stepLen = μ}` equals the sum over
size-compatible assignments `f : Fin t → Fin r` of `(∏ i, w (f.1 i) i)` multiplied by the product
of symmetric-group Specht character values
`∏ j, TauCeti.spechtCharValue (TauCeti.shapePartition (lam j)) (fiberPartition f j)`. -/
theorem sum_ribbonTableau_eq_sum_spechtCharValue {R : Type*} [CommRing R] {r : ℕ}
    (lam : MultiPartition r) (t : ℕ) (μ : Fin t → ℕ) (hμ : ∀ i : Fin t, 0 < μ i)
    (w : Fin r → Fin t → R) :
    (∑ T : {T : RibbonTableau lam t // T.stepLen = μ},
        ∏ i : Fin t, w (T.val.stepIndex i) i * (-1 : R) ^ T.val.stepHeight i) =
      ∑ f : {f : Fin t → Fin r //
          ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), μ i) = (lam j).card},
        (∏ i : Fin t, w (f.val i) i) *
          ∏ j : Fin r,
            (TauCeti.spechtCharValue (TauCeti.shapePartition (lam j))
              (fiberPartition f j) : R) := by
  rw [sum_ribbonTableau_prod_eq lam t μ w]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hchar := congrArg (Int.cast : ℤ → R)
    (YoungDiagram.spechtCharValue_shapePartition_eq_sum_ribbonTableau (lam j) (fiberPartition f j)
      (μ ∘ fiberOrderEmb f.val j) (parts_fiberPartition hμ f j).symm)
  push_cast at hchar; exact hchar.symm

/-! ### Domain-Authentic Witness (`r = 3`, `t = 4`, Shape `((4, 3), (2), (1, 1))`) -/

section Witness

private theorem antitone_pair {a b : ℕ} (hab : b ≤ a) : Antitone ![a, b] :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private def diagTwoRows (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b] (antitone_pair hab)

private theorem rowLen_diagTwoRows_zero {a b : ℕ} (hab : b ≤ a) :
    (diagTwoRows a b hab).rowLen 0 = a := by
  simpa [diagTwoRows] using YoungDiagram.rowLen_ofRowLensFin ![a, b] (antitone_pair hab) 0

private theorem rowLen_diagTwoRows_one {a b : ℕ} (hab : b ≤ a) :
    (diagTwoRows a b hab).rowLen 1 = b := by
  simpa [diagTwoRows] using YoungDiagram.rowLen_ofRowLensFin ![a, b] (antitone_pair hab) 1

private theorem rowLen_diagTwoRows_of_two_le {a b : ℕ} (hab : b ≤ a) {i : ℕ} (hi : 2 ≤ i) :
    (diagTwoRows a b hab).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![a, b] (antitone_pair hab) hi

private theorem card_diagTwoRows {a b : ℕ} (hab : b ≤ a) :
    (diagTwoRows a b hab).card = a + b := by
  rw [diagTwoRows, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]; rfl

private theorem isRimHook_diagTwoRows {a₁ b₁ a₂ b₂ : ℕ} (h₁ : b₁ ≤ a₁) (h₂ : b₂ ≤ a₂)
    (ha : a₁ < a₂) (hstep : b₂ = a₁ + 1) :
    (diagTwoRows a₂ b₂ h₂).IsRimHook (diagTwoRows a₁ b₁ h₁) ∧
      (diagTwoRows a₂ b₂ h₂).rimHookHeight (diagTwoRows a₁ b₁ h₁) = 1 := by
  set D₁ := diagTwoRows a₁ b₁ h₁; set D₂ := diagTwoRows a₂ b₂ h₂
  have hlt_iff : ∀ i : ℕ, D₁.rowLen i < D₂.rowLen i ↔ i ≤ 1 := by
    rintro (_ | _ | i)
    · rw [rowLen_diagTwoRows_zero, rowLen_diagTwoRows_zero]; omega
    · rw [rowLen_diagTwoRows_one, rowLen_diagTwoRows_one]; omega
    · rw [rowLen_diagTwoRows_of_two_le _ (by omega),
        rowLen_diagTwoRows_of_two_le _ (by omega)]; omega
  have hle : D₁ ≤ D₂ := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    rcases i with _ | _ | i
    · rw [rowLen_diagTwoRows_zero, rowLen_diagTwoRows_zero]; omega
    · rw [rowLen_diagTwoRows_one, rowLen_diagTwoRows_one]; omega
    · rw [rowLen_diagTwoRows_of_two_le _ (by omega)]; exact Nat.zero_le _
  have hrows : D₂.rimHookRows D₁ = Finset.Icc 0 1 := by
    ext i; rw [YoungDiagram.mem_rimHookRows, hlt_iff, Finset.mem_Icc]; omega
  refine ⟨⟨hle, fun h ↦ ?_, ?_, fun i hi hi' ↦ ?_⟩, YoungDiagram.rimHookHeight_eq_sub hrows⟩
  · have h0 := congrArg (fun d ↦ d.rowLen 0) h
    rw [rowLen_diagTwoRows_zero, rowLen_diagTwoRows_zero] at h0; omega
  · have hset : {i | D₁.rowLen i < D₂.rowLen i} = Set.Icc 0 1 := by
      ext i; simp only [Set.mem_ofPred_eq, hlt_iff, Set.mem_Icc]; omega
    rw [hset]; exact Set.ordConnected_Icc
  · obtain rfl : i = 0 := by rw [hlt_iff] at hi hi'; omega
    rw [rowLen_diagTwoRows_one, rowLen_diagTwoRows_zero, hstep]

private theorem isRimHook_diagTwoRows_bot {a b : ℕ} (hab : b ≤ a) (ha : 0 < a)
    (hb : b = 0 ∨ b = 1) :
    (diagTwoRows a b hab).IsRimHook ⊥ ∧ (diagTwoRows a b hab).rimHookHeight ⊥ = b := by
  set D := diagTwoRows a b hab
  rcases hb with rfl | rfl
  · have hlt_iff : ∀ i : ℕ, (⊥ : YoungDiagram).rowLen i < D.rowLen i ↔ i = 0 := by
      rintro (_ | _ | i)
      · rw [YoungDiagram.rowLen_bot, rowLen_diagTwoRows_zero]; omega
      · rw [YoungDiagram.rowLen_bot, rowLen_diagTwoRows_one]; omega
      · rw [YoungDiagram.rowLen_bot, rowLen_diagTwoRows_of_two_le _ (by omega)]; omega
    have hrows : D.rimHookRows ⊥ = Finset.Icc 0 0 := by
      ext i; rw [YoungDiagram.mem_rimHookRows, hlt_iff, Finset.mem_Icc]; omega
    refine ⟨⟨bot_le, fun h ↦ ?_, ?_, fun i hi hi' ↦ ?_⟩, YoungDiagram.rimHookHeight_eq_sub hrows⟩
    · have h0 := congrArg (fun d ↦ d.rowLen 0) h
      rw [YoungDiagram.rowLen_bot, rowLen_diagTwoRows_zero] at h0; omega
    · have hset : {i | (⊥ : YoungDiagram).rowLen i < D.rowLen i} = Set.Icc 0 0 := by
        ext i; simp only [Set.mem_ofPred_eq, hlt_iff, Set.mem_Icc]; omega
      rw [hset]; exact Set.ordConnected_Icc
    · rw [hlt_iff] at hi hi'; omega
  · have hbot_eq : diagTwoRows 0 0 le_rfl = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rcases i with _ | _ | i
      · rw [rowLen_diagTwoRows_zero, YoungDiagram.rowLen_bot]
      · rw [rowLen_diagTwoRows_one, YoungDiagram.rowLen_bot]
      · rw [rowLen_diagTwoRows_of_two_le _ (by omega), YoungDiagram.rowLen_bot])
    simpa only [hbot_eq] using isRimHook_diagTwoRows le_rfl hab ha rfl

/-- **Domain-authentic $3$-partite ribbon-tableau witness**: there exists a $3$-partition
$\boldsymbol{\lambda} = ((4, 3), (2), (1, 1))$ of total size $11$ and a length-$4$ ribbon tableau
$\mathbf{T}$ of shape $\boldsymbol{\lambda}$ with step indices `![0, 2, 0, 1]`, step lengths
`![3, 2, 4, 2]`, and step heights `![1, 1, 1, 0]` passing through `((2, 1), ⊥, ⊥)`,
`((2, 1), ⊥, (1, 1))`, and `((4, 3), ⊥, (1, 1))`. -/
theorem exists_ribbonTableau_r3_t4 :
    ∃ (lam : MultiPartition 3) (T : RibbonTableau lam 4),
      size lam = 11 ∧
      (lam 0).rowLen 0 = 4 ∧ (lam 0).rowLen 1 = 3 ∧ (lam 0).rowLen 2 = 0 ∧
      (lam 1).rowLen 0 = 2 ∧ (lam 1).rowLen 1 = 0 ∧
      (lam 2).rowLen 0 = 1 ∧ (lam 2).rowLen 1 = 1 ∧ (lam 2).rowLen 2 = 0 ∧
      T.stepIndex = ![0, 2, 0, 1] ∧
      T.stepLen = ![3, 2, 4, 2] ∧
      T.stepHeight = ![1, 1, 1, 0] := by
  have h43 : 3 ≤ 4 := by omega
  have h21 : 1 ≤ 2 := by omega
  have h20 : 0 ≤ 2 := by omega
  let d43 := diagTwoRows 4 3 h43
  let d21 := diagTwoRows 2 1 h21
  let d20 := diagTwoRows 2 0 h20
  let d11 := diagTwoRows 1 1 le_rfl
  let lam : MultiPartition 3 := ![d43, d20, d11]
  obtain ⟨hrim0, hht0⟩ := isRimHook_diagTwoRows_bot h21 (by omega) (Or.inr rfl)
  obtain ⟨hrim1, hht1⟩ := isRimHook_diagTwoRows_bot le_rfl (by omega) (Or.inr rfl)
  obtain ⟨hrim2, hht2⟩ := isRimHook_diagTwoRows h21 h43 (by omega) rfl
  obtain ⟨hrim3, hht3⟩ := isRimHook_diagTwoRows_bot h20 (by omega) (Or.inl rfl)
  let c : Fin 5 → MultiPartition 3 :=
    ![empty 3, ![d21, ⊥, ⊥], ![d21, ⊥, d11], ![d43, ⊥, d11], lam]
  let T : RibbonTableau lam 4 :=
    { chain := c
      chain_zero := rfl
      chain_last := rfl
      exists_isRimHook_step := fun i ↦ by
        fin_cases i
        · refine ⟨0, hrim0, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [c]
        · refine ⟨2, hrim1, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [c]
        · refine ⟨0, hrim2, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [c]
        · refine ⟨1, hrim3, fun k hk ↦ ?_⟩; fin_cases k <;> simp_all [c, lam] }
  have hidx : T.stepIndex = ![0, 2, 0, 1] := funext fun i ↦ by
    rw [RibbonTableau.stepIndex_eq_iff]; fin_cases i
    · exact hrim0
    · exact hrim1
    · exact hrim2
    · exact hrim3
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hlen : T.stepLen = ![3, 2, 4, 2] := funext fun i ↦ by
    rw [RibbonTableau.stepLen_def, hidx]
    fin_cases i <;> simp [T, c, lam, d43, d21, d20, d11, card_diagTwoRows, hbot]
  have hht : T.stepHeight = ![1, 1, 1, 0] := funext fun i ↦ by
    rw [RibbonTableau.stepHeight_def, hidx]; fin_cases i
    · exact hht0
    · exact hht1
    · exact hht2
    · exact hht3
  refine ⟨lam, T, ?_,
    rowLen_diagTwoRows_zero h43, rowLen_diagTwoRows_one h43,
    rowLen_diagTwoRows_of_two_le h43 le_rfl,
    rowLen_diagTwoRows_zero h20, rowLen_diagTwoRows_one h20,
    rowLen_diagTwoRows_zero le_rfl, rowLen_diagTwoRows_one le_rfl,
    rowLen_diagTwoRows_of_two_le le_rfl le_rfl,
    hidx, hlen, hht⟩
  rw [← T.sum_stepLen, hlen]; decide

end Witness

end MultiPartition

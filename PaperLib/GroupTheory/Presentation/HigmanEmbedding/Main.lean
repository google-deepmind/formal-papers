module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Arithmetic
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.RegisterMachine

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Higman's Embedding Theorem (1961)

Complete proof under standard Lean axioms of Higman's Embedding Theorem: a finitely generated
group embeds into a
finitely presented group if and only if it is recursively presented.

The proof proceeds in four stages building on `Benign`, `RegisterMachine`, and `Arithmetic`:
1. **Register-machine halting sets are benign**: every zero-register halting set `haltSet M` is
   realized as a partial-automorphism closure (`isBenignSet_haltsAtZero`), whence every recursively
   enumerable subset of `ℕ` defines a benign subset of `Fin 1 → ℤ` (`isBenignSet_of_rePred`).
2. **Base-`(2n + 1)` word coding & scaling HNN extension**: signed words over `Fin n × Bool` are
   encoded injectively into `ℕ` (`wordCode`), and an HNN extension `wordScaleHNN n` of
   `HigmanBase 1` realizes the affine map `m ↦ (2n + 1) * m + d` on `conjC 1 ![m]` by conjugation.
3. **Word-code graph & benign r.e. subgroups**: a second application of `isBenign_partialAutClosure`
   inside `(FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n` constructs the benign graph
   pairing words with their codes, proving that every recursively enumerable subgroup of
   `FreeGroup (Fin n)` is benign (`isBenign_of_rePred`, `isBenign_normalClosure_of_rePred`).
4. **Higman's Embedding Theorem & concrete witness**: combining benignness with Higman's Rope Trick
   yields `exists_fp_embedding_of_rePred_relators` and
   `exists_fp_embedding_iff_recursivelyPresented`, illustrated by an explicit 2-generator nontrivial
   non-finitely-presented lamplighter group embedding into a finitely presented group.

## Main declarations

* `HigmanEmbedding.configVec`, `configVec_def`, `configVec_injective`, `haltSet`, `haltSet_def`,
  `isBenignSet_haltsAtZero`, `isBenignSet_of_rePred`: benignness of register-machine halting sets
  and recursively enumerable subsets of `ℕ`.
* `HigmanEmbedding.wordBase`, `letterDigit`, `wordCode`, `wordCode_injective`, `primrec_wordCode`,
  `wordScaleHNN`: base-`(2n + 1)` word coding and scaling HNN extension.
* `Subgroup.IsBenign.prod`, `HigmanEmbedding.isBenign_of_rePred`,
  `HigmanEmbedding.isBenign_normalClosure_of_rePred`: every r.e. subgroup (and normal closure of an
  r.e. relator set) of `FreeGroup (Fin n)` is benign.
* `HigmanEmbedding.exists_fp_embedding_of_rePred_relators`,
  `HigmanEmbedding.exists_fp_embedding_iff_recursivelyPresented`: Higman's Embedding Theorem (1961).
* `HigmanEmbedding.lamplighterRelator`, `lamplighterRelators`,
  `not_isFinitelyPresented_lamplighter`, `exists_nontrivial_not_fp_embeds_fp`: concrete witness in
  standard Lean axioms of a nontrivial, non-finitely-presented recursively presented group
  embedding into a
  finitely presented group.

## References

* Igor Dolinka, Robert D. Gray, *Prefix monoids of groups and right units of special inverse
  monoids*, arXiv:2304.08084 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u
open scoped Monoid.Coprod

namespace Subgroup

/-- The direct product `H₁.prod H₂` of benign subgroups of finitely presented groups is benign. -/
theorem IsBenign.prod {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (h₁ : H₁.IsBenign) (h₂ : H₂.IsBenign) :
    (H₁.prod H₂).IsBenign := by
  have hEq : H₁.prod H₂ = H₁.map (MonoidHom.inl G₁ G₂) ⊔ H₂.map (MonoidHom.inr G₁ G₂) := by
    refine le_antisymm ?_ (sup_le (by rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, H₂.one_mem⟩)
      (by rintro _ ⟨b, hb, rfl⟩; exact ⟨H₁.one_mem, hb⟩))
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [show (a, b) = (a, 1) * (1, b) by simp]
    exact mul_mem (Subgroup.mem_sup_left ⟨a, ha, rfl⟩) (Subgroup.mem_sup_right ⟨b, hb, rfl⟩)
  rw [hEq]
  exact (h₁.map_of_injective (Prod.mk_left_injective 1)).sup
    (h₂.map_of_injective (Prod.mk_right_injective 1))

end Subgroup

namespace HigmanEmbedding

open RegisterMachine RegisterMachine.Program

/-! ### 1. Register-Machine Halting Sets and Recursively Enumerable Sets Are Benign -/

section HaltingBenign

/-- Encode a register-machine configuration `(q, reg)` as a vector in `Fin (r + 1) → ℤ`, placing
register `j` at coordinate `j.castSucc` and control state `q` at `Fin.last r`. -/
def configVec {m r : ℕ} (c : Config m r) : Fin (r + 1) → ℤ :=
  Fin.snoc (fun j : Fin r ↦ (c.2 j : ℤ)) (c.1.val : ℤ)

/-- Definitional unfolding of `configVec`. -/
theorem configVec_def {m r : ℕ} (c : Config m r) :
    configVec c = Fin.snoc (fun j : Fin r ↦ (c.2 j : ℤ)) (c.1.val : ℤ) := rfl

@[simp, grind =] theorem configVec_castSucc {m r : ℕ} (c : Config m r) (j : Fin r) :
    configVec c j.castSucc = (c.2 j : ℤ) := by
  simp [configVec_def]

@[simp, grind =] theorem configVec_last {m r : ℕ} (c : Config m r) :
    configVec c (Fin.last r) = (c.1.val : ℤ) := by
  simp [configVec_def]

/-- The configuration encoding `configVec` is injective. -/
theorem configVec_injective {m r : ℕ} : Function.Injective (configVec (m := m) (r := r)) := by
  intro c₁ c₂ h
  refine Prod.ext (Fin.ext ?_) (funext fun j ↦ ?_)
  · have hlast := congrFun h (Fin.last r)
    simp only [configVec_last] at hlast
    exact Int.ofNat.inj hlast
  · have hreg := congrFun h j.castSucc
    simp only [configVec_castSucc] at hreg
    exact Int.ofNat.inj hreg

/-- Integer-vector image of the zero-register halting set of a deterministic register machine
`M : RegisterMachine.Program m r`. -/
def haltSet {m r : ℕ} (M : Program m r) : Set (Fin (r + 1) → ℤ) :=
  {v | ∃ c : Config m r, M.HaltsAtZero c ∧ configVec c = v}

/-- Definitional unfolding of `haltSet`. -/
theorem haltSet_def {m r : ℕ} (M : Program m r) :
    haltSet M = {v | ∃ c : Config m r, M.HaltsAtZero c ∧ configVec c = v} := rfl

/-- Membership characterization for `haltSet M`. -/
theorem mem_haltSet_iff {m r : ℕ} (M : Program m r) (v : Fin (r + 1) → ℤ) :
    v ∈ haltSet M ↔ ∃ c : Config m r, M.HaltsAtZero c ∧ configVec c = v := Iff.rfl

/-- A configuration vector lies in `haltSet M` if and only if the configuration halts at zero. -/
@[simp, grind =] theorem configVec_mem_haltSet_iff {m r : ℕ} (M : Program m r) (c : Config m r) :
    configVec c ∈ haltSet M ↔ M.HaltsAtZero c :=
  ⟨fun ⟨_, hc', hEq⟩ ↦ (configVec_injective hEq) ▸ hc', fun hc ↦ ⟨c, hc, rfl⟩⟩

private lemma translateAut_inv_conjC (m : ℕ) (v₀ v : Fin m → ℤ) :
    (translateAut m v₀)⁻¹ (conjC m v) = conjC m (v - v₀) :=
  (translateAut m v₀).injective (by simp)

private lemma map_translateAut_conjSubgroup (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀).toMonoidHom = conjSubgroup m ((· + v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ translateAut_conjC m v₀ v

private lemma map_translateAut_inv_conjSubgroup (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀)⁻¹.toMonoidHom =
      conjSubgroup m ((· - v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ translateAut_inv_conjC m v₀ v

private lemma isBenignSet_forall_lt_nonneg (m : ℕ) :
    ∀ k : ℕ, IsBenignSet {v : Fin m → ℤ | ∀ i : Fin m, i.val < k → 0 ≤ v i}
  | 0 => by
    rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.val < 0 → 0 ≤ v i} = Set.univ by ext; simp]
    exact IsBenignSet.univ m
  | k + 1 => by
    by_cases hk : k < m
    · rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.val < k + 1 → 0 ≤ v i} =
          {v : Fin m → ℤ | ∀ i : Fin m, i.val < k → 0 ≤ v i} ∩
            {v : Fin m → ℤ | 0 ≤ v ⟨k, hk⟩} by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
        · intro h; exact ⟨fun i hi ↦ h i (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · exact h1 i hlt
          · exact (show i = ⟨k, hk⟩ from Fin.ext heq) ▸ h2]
      exact (isBenignSet_forall_lt_nonneg m k).inter (IsBenignSet.coord_nonneg m ⟨k, hk⟩)
    · rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.val < k + 1 → 0 ≤ v i} =
          {v : Fin m → ℤ | ∀ i : Fin m, i.val < k → 0 ≤ v i} by
        ext v; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h i hi ↦ h i (by omega), fun h i _ ↦ h i (by have := i.isLt; omega)⟩]
      exact isBenignSet_forall_lt_nonneg m k

private lemma isBenignSet_allRegsNonneg (r : ℕ) :
    IsBenignSet {v : Fin (r + 1) → ℤ | ∀ j : Fin r, 0 ≤ v j.castSucc} := by
  rw [show {v : Fin (r + 1) → ℤ | ∀ j : Fin r, 0 ≤ v j.castSucc} =
      {v : Fin (r + 1) → ℤ | ∀ i : Fin (r + 1), i.val < r → 0 ≤ v i} by
    ext v; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h ⟨i.val, hi⟩, fun h j ↦ h j.castSucc j.isLt⟩]
  exact isBenignSet_forall_lt_nonneg (r + 1) r

private def ruleDomain {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Set (Fin (r + 1) → ℤ) :=
  let allNN : Set (Fin (r + 1) → ℤ) := {v | ∀ j : Fin r, 0 ≤ v j.castSucc}
  Fin.addCases
    (fun i ↦ match M i with
      | .inc _ _ => {v | v (Fin.last r) = (i.val : ℤ)} ∩ allNN
      | .jzdec j _ _ =>
        {v | v (Fin.last r) = (i.val : ℤ)} ∩ ({v | v j.castSucc = 0} ∩ allNN))
    (fun i ↦ match M i with
      | .inc _ _ => {v | v (Fin.last r) = (i.val : ℤ)} ∩ allNN
      | .jzdec j _ _ =>
        {v | v (Fin.last r) = (i.val : ℤ)} ∩ ({v | 1 ≤ v j.castSucc} ∩ allNN))
    idx

private def ruleShift {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Fin (r + 1) → ℤ :=
  Fin.addCases
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)
      | .jzdec _ q₀ _ => Pi.single (Fin.last r) ((q₀.val : ℤ) - i.val))
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)
      | .jzdec j _ q₁ => Pi.single j.castSucc (-1 : ℤ) +
          Pi.single (Fin.last r) ((q₁.val : ℤ) - i.val))
    idx

private lemma isBenignSet_ruleDomain {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) :
    IsBenignSet (ruleDomain M idx) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
  · simp only [ruleDomain, Fin.addCases_left]
    cases M i with
    | inc j q' =>
      exact (IsBenignSet.coord_eq (r + 1) (Fin.last r) (i.val : ℤ)).inter
        (isBenignSet_allRegsNonneg r)
    | jzdec j q₀ q₁ =>
      exact (IsBenignSet.coord_eq (r + 1) (Fin.last r) (i.val : ℤ)).inter
        ((IsBenignSet.coord_eq (r + 1) j.castSucc 0).inter (isBenignSet_allRegsNonneg r))
  · simp only [ruleDomain, Fin.addCases_right]
    cases M i with
    | inc j q' =>
      exact (IsBenignSet.coord_eq (r + 1) (Fin.last r) (i.val : ℤ)).inter
        (isBenignSet_allRegsNonneg r)
    | jzdec j q₀ q₁ =>
      exact (IsBenignSet.coord_eq (r + 1) (Fin.last r) (i.val : ℤ)).inter
        ((IsBenignSet.coord_pos (r + 1) j.castSucc).inter (isBenignSet_allRegsNonneg r))

private lemma configVec_add_inc {m r : ℕ} (i : Fin m) (j : Fin r) (q' : Fin (m + 1))
    (reg : Fin r → ℕ) :
    configVec (i.castSucc, reg) +
        (Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)) =
      configVec (q', Function.update reg j (reg j + 1)) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j
  · subst haj; simp
  · simp [haj]

private lemma configVec_add_jzdec_zero {m r : ℕ} (i : Fin m) (q₀ : Fin (m + 1))
    (reg : Fin r → ℕ) :
    configVec (i.castSucc, reg) + Pi.single (Fin.last r) ((q₀.val : ℤ) - i.val) =
      configVec (q₀, reg) := by
  ext l; refine Fin.lastCases (by simp) (fun _ ↦ by simp) l

private lemma configVec_add_jzdec_pos {m r : ℕ} (i : Fin m) (j : Fin r) (q₁ : Fin (m + 1))
    {reg : Fin r → ℕ} {k : ℕ} (hj : reg j = k + 1) :
    configVec (i.castSucc, reg) +
        (Pi.single j.castSucc (-1 : ℤ) + Pi.single (Fin.last r) ((q₁.val : ℤ) - i.val)) =
      configVec (q₁, Function.update reg j k) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j
  · subst haj
    simp only [Pi.add_apply, configVec_castSucc, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last a), add_zero, Function.update_self, hj]
    omega
  · simp [haj]

private lemma exists_reg_of_allRegsNonneg {r : ℕ} {v : Fin (r + 1) → ℤ}
    (hv : ∀ j : Fin r, 0 ≤ v j.castSucc) :
    ∃ reg : Fin r → ℕ, ∀ j : Fin r, (reg j : ℤ) = v j.castSucc :=
  ⟨fun j ↦ (v j.castSucc).toNat, fun j ↦ Int.toNat_of_nonneg (hv j)⟩

private lemma rule_sound {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) (v : Fin (r + 1) → ℤ)
    (hv : v ∈ ruleDomain M idx) :
    ∃ c c' : Config m r, configVec c = v ∧ M.step c = some c' ∧
      v + ruleShift M idx = configVec c' := by
  refine Fin.addCases (fun i hv ↦ ?_) (fun i hv ↦ ?_) idx hv
  · simp only [ruleDomain, ruleShift, Fin.addCases_left] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      exact ⟨(i.castSucc, reg), (q', Function.update reg j (reg j + 1)), hcv,
        step_castSucc_inc M hMi reg, by rw [← hcv]; exact configVec_add_inc i j q' reg⟩
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hj0, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      have hregj : reg j = 0 := Int.ofNat.inj ((hreg j).trans hj0)
      exact ⟨(i.castSucc, reg), (q₀, reg), hcv,
        step_castSucc_jzdec_zero M hMi hregj,
        by rw [← hcv]; exact configVec_add_jzdec_zero i q₀ reg⟩
  · simp only [ruleDomain, ruleShift, Fin.addCases_right] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      exact ⟨(i.castSucc, reg), (q', Function.update reg j (reg j + 1)), hcv,
        step_castSucc_inc M hMi reg, by rw [← hcv]; exact configVec_add_inc i j q' reg⟩
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hjpos, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      have hreg_pos : 1 ≤ reg j := by have := hreg j; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show reg j ≠ 0 by omega)
      exact ⟨(i.castSucc, reg), (q₁, Function.update reg j k), hcv,
        step_castSucc_jzdec_pos M hMi hk,
        by rw [← hcv]; exact configVec_add_jzdec_pos i j q₁ hk⟩

private lemma rule_complete {m r : ℕ} (M : Program m r) (c c' : Config m r)
    (hstep : M.step c = some c') :
    ∃ idx : Fin (m + m), configVec c ∈ ruleDomain M idx ∧
      configVec c + ruleShift M idx = configVec c' := by
  rcases c with ⟨q, reg⟩
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q hstep
  cases hMi : M i with
  | inc j q' =>
    rw [step_castSucc_inc M hMi] at h; obtain rfl := Option.some.inj h
    refine ⟨Fin.castAdd m i, ?_, ?_⟩
    · simp only [ruleDomain, Fin.addCases_left, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨by simp, fun _ ↦ by simp⟩
    · simp only [ruleShift, Fin.addCases_left, hMi]; exact configVec_add_inc i j q' reg
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero =>
      rw [step_castSucc_jzdec_zero M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.castAdd m i, ?_, ?_⟩
      · simp only [ruleDomain, Fin.addCases_left, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨by simp, by simp [hj], fun _ ↦ by simp⟩
      · simp only [ruleShift, Fin.addCases_left, hMi]; exact configVec_add_jzdec_zero i q₀ reg
    | succ k =>
      rw [step_castSucc_jzdec_pos M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.natAdd m i, ?_, ?_⟩
      · simp only [ruleDomain, Fin.addCases_right, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨by simp, by simp [hj], fun _ ↦ by simp⟩
      · simp only [ruleShift, Fin.addCases_right, hMi]; exact configVec_add_jzdec_pos i j q₁ hj

/-- The zero-register halting set of every deterministic register machine `M` is benign in
`Fin (r + 1) → ℤ`. -/
theorem isBenignSet_haltsAtZero {m r : ℕ} (M : Program m r) : IsBenignSet (haltSet M) := by
  let haltVec : Fin (r + 1) → ℤ := configVec (Fin.last m, fun _ ↦ 0)
  let S₀ : Subgroup (HigmanBase (r + 1)) := conjSubgroup (r + 1) {haltVec}
  have hS₀_fg : Group.FG S₀ := by
    change Group.FG (conjSubgroup (r + 1) {haltVec})
    rw [conjSubgroup_def, Set.image_singleton]
    infer_instance
  let A : Fin (m + m) → Subgroup (HigmanBase (r + 1)) :=
    fun idx ↦ conjSubgroup (r + 1) (ruleDomain M idx)
  let θ : Fin (m + m) → MulAut (HigmanBase (r + 1)) :=
    fun idx ↦ translateAut (r + 1) (ruleShift M idx)
  let B : Fin (m + m) → Subgroup (HigmanBase (r + 1)) :=
    fun idx ↦ (A idx).map (θ idx).toMonoidHom
  have hA : ∀ idx, (A idx).IsBenign := fun idx ↦ isBenignSet_ruleDomain M idx
  have hB : ∀ idx, (B idx).IsBenign := fun idx ↦ (hA idx).of_mulEquiv (θ idx)
  have hP_benign : (partialAutClosure S₀ A B θ).IsBenign :=
    isBenign_partialAutClosure A B θ hA hB (fun _ ↦ rfl)
  have hEq : conjSubgroup (r + 1) (haltSet M) = partialAutClosure S₀ A B θ := by
    refine le_antisymm ?_ ?_
    · rw [conjSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨v, ⟨c, hc, rfl⟩, rfl⟩
      refine M.haltsAtZero_least (S := {c | conjC (r + 1) (configVec c) ∈
          partialAutClosure S₀ A B θ}) ?_ ?_ c hc
      · exact le_partialAutClosure S₀ A B θ (Subgroup.subset_closure ⟨haltVec, rfl, rfl⟩)
      · intro c₁ c₂ hstep hc₂
        obtain ⟨idx, hdom, hshift⟩ := rule_complete M c₁ c₂ hstep
        have hc₂B : conjC (r + 1) (configVec c₂) ∈ B idx := by
          refine ⟨conjC (r + 1) (configVec c₁), (conjC_mem_conjSubgroup_iff _ _ _).mpr hdom, ?_⟩
          change translateAut (r + 1) (ruleShift M idx) (conjC (r + 1) (configVec c₁)) = _
          rw [translateAut_conjC, hshift]
        have hback := partialAutClosure_map_inv_le S₀ A B θ idx
          ⟨conjC (r + 1) (configVec c₂), ⟨hc₂, hc₂B⟩, rfl⟩
        change (translateAut (r + 1) (ruleShift M idx))⁻¹ (conjC (r + 1) (configVec c₂)) ∈ _
          at hback
        rwa [translateAut_inv_conjC, ← hshift, add_sub_cancel_right] at hback
    · rw [partialAutClosure_def]
      refine sInf_le ⟨?_, fun idx ↦ ⟨?_, ?_⟩⟩
      · dsimp only [S₀]; rw [conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨v, rfl, rfl⟩
        exact (conjC_mem_conjSubgroup_iff _ _ _).mpr ⟨(Fin.last m, fun _ ↦ 0), M.haltsAtZero_halt,
          rfl⟩
      · rw [show conjSubgroup (r + 1) (haltSet M) ⊓ A idx =
            conjSubgroup (r + 1) (haltSet M ∩ ruleDomain M idx) from
              (conjSubgroup_inter _ _ _).symm,
          map_translateAut_conjSubgroup, conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨w, ⟨v, ⟨hvH, hvD⟩, rfl⟩, rfl⟩
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound M idx v hvD
        have hc : M.HaltsAtZero c := (configVec_mem_haltSet_iff M c).mp (hcv.symm ▸ hvH)
        change conjC (r + 1) (v + ruleShift M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, hvshift, configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mp hc
      · have hB_eq : B idx = conjSubgroup (r + 1) ((· + ruleShift M idx) '' ruleDomain M idx) :=
          map_translateAut_conjSubgroup (r + 1) (ruleShift M idx) (ruleDomain M idx)
        rw [hB_eq, ← conjSubgroup_inter, map_translateAut_inv_conjSubgroup, conjSubgroup_def,
          Subgroup.closure_le]
        rintro _ ⟨u, ⟨w, ⟨hwH, ⟨v, hvD, hvEq⟩⟩, rfl⟩, rfl⟩
        change v + ruleShift M idx = w at hvEq
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound M idx v hvD
        have hc' : M.HaltsAtZero c' :=
          (configVec_mem_haltSet_iff M c').mp (by rw [← hvshift, hvEq]; exact hwH)
        change conjC (r + 1) (w - ruleShift M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, ← hvEq, add_sub_cancel_right, ← hcv,
          configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mpr hc'
  rw [isBenignSet_iff, hEq]; exact hP_benign

private def padZero : ∀ k : ℕ, (Fin 1 → ℤ) → (Fin (k + 1) → ℤ)
  | 0, v => v
  | k + 1, v => Fin.snoc (padZero k v) 0

private lemma padZero_zero (v : Fin 1 → ℤ) : ∀ k : ℕ, padZero k v 0 = v 0
  | 0 => rfl
  | k + 1 => by
    change Fin.snoc (α := fun _ ↦ ℤ) (padZero k v) 0 (0 : Fin (k + 1)).castSucc = v 0
    rw [Fin.snoc_castSucc]; exact padZero_zero v k

private lemma padZero_ne_zero (v : Fin 1 → ℤ) :
    ∀ (k : ℕ) (i : Fin (k + 1)), i ≠ 0 → padZero k v i = 0
  | 0, i, hi => (hi (Fin.ext (by omega))).elim
  | k + 1, i, hi => by
    refine Fin.lastCases (by simp [padZero]) (fun j hj ↦ ?_) i hi
    simp only [padZero, Fin.snoc_castSucc]
    exact padZero_ne_zero v k j (fun h0 ↦ hj (by rw [h0]; rfl))

private lemma isBenignSet_of_padZero :
    ∀ (k : ℕ) (X : Set (Fin (k + 1) → ℤ)), IsBenignSet X →
      IsBenignSet {v : Fin 1 → ℤ | padZero k v ∈ X}
  | 0, _, hX => hX
  | k + 1, X, hX => by
    have hSnoc := hX.of_snoc_zero
    have hih := isBenignSet_of_padZero k _ hSnoc
    convert hih using 1; ext v; rfl

/-- Every recursively enumerable predicate `P : ℕ → Prop` yields a benign subset
`{v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n}` of `Fin 1 → ℤ`. -/
theorem isBenignSet_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    IsBenignSet {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n} := by
  obtain ⟨m, r, M, hM⟩ := hP.exists_registerMachine_haltsAtZero
  have hlast_ne : Fin.last (r + 1) ≠ 0 := (Fin.last_pos (n := r)).ne'
  have hEq : {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n} =
      {v : Fin 1 → ℤ | padZero (r + 1) v ∈ haltSet M} := by
    ext v; simp only [Set.mem_ofPred_eq, mem_haltSet_iff]; constructor
    · rintro ⟨n, hv0, hPn⟩
      refine ⟨(0, Fin.cons n (fun _ ↦ 0)), (hM n).mp hPn, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [configVec_last, padZero_ne_zero v (r + 1) (Fin.last (r + 1)) hlast_ne]; rfl
      · refine Fin.cases ?_ (fun l ↦ ?_) j
        · rw [configVec_castSucc]; dsimp only
          rw [Fin.cons_zero, ← hv0,
            show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) from rfl, padZero_zero]
        · rw [configVec_castSucc]; dsimp only
          rw [Fin.cons_succ, padZero_ne_zero v (r + 1) l.succ.castSucc]
          · rfl
          · intro h0; have := congrArg Fin.val h0; simp at this
    · rintro ⟨⟨q, reg⟩, hhalt, hcv⟩
      have hq : q = 0 := Fin.ext <| by
        have hlast := congrFun hcv (Fin.last (r + 1))
        rw [configVec_last, padZero_ne_zero v (r + 1) (Fin.last (r + 1)) hlast_ne] at hlast
        exact Int.ofNat.inj hlast
      have hreg_succ : ∀ l : Fin r, reg l.succ = 0 := fun l ↦ by
        have hl := congrFun hcv l.succ.castSucc
        rw [configVec_castSucc, padZero_ne_zero v (r + 1) l.succ.castSucc
          (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)] at hl
        exact Int.ofNat.inj hl
      have hreg_eq : reg = Fin.cons (reg 0) (fun _ ↦ 0) := by
        ext j; refine Fin.cases (by simp) (fun l ↦ by simp [hreg_succ l]) j
      have hv0 : v 0 = (reg 0 : ℤ) := by
        have h0 := congrFun hcv (0 : Fin (r + 1)).castSucc
        rw [configVec_castSucc, show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) from rfl,
          padZero_zero] at h0
        exact h0.symm
      refine ⟨reg 0, hv0, (hM (reg 0)).mpr ?_⟩
      rwa [hq, hreg_eq] at hhalt
  rw [hEq]
  exact isBenignSet_of_padZero (r + 1) (haltSet M) (isBenignSet_haltsAtZero M)

end HaltingBenign

/-! ### 2. Base-`(2n + 1)` Word Coding and Scaling HNN Extension -/

section WordCoding

/-- Base `2 * n + 1` used to encode signed words over `Fin n × Bool` as natural numbers. -/
def wordBase (n : ℕ) : ℕ := 2 * n + 1

/-- Nonzero digit in `{1, ..., 2n}` assigned to a signed letter `ℓ : Fin n × Bool`. -/
def letterDigit {n : ℕ} (ℓ : Fin n × Bool) : ℕ :=
  if ℓ.2 then 2 * ℓ.1.val + 1 else 2 * ℓ.1.val + 2

/-- Every letter digit is at least `1`. -/
lemma letterDigit_pos {n : ℕ} (ℓ : Fin n × Bool) : 1 ≤ letterDigit ℓ := by
  unfold letterDigit; split_ifs <;> omega

/-- Every letter digit is strictly less than `wordBase n = 2 * n + 1`. -/
lemma letterDigit_lt_wordBase {n : ℕ} (ℓ : Fin n × Bool) : letterDigit ℓ < wordBase n := by
  have := ℓ.1.isLt; unfold letterDigit wordBase; split_ifs <;> omega

/-- Distinct signed letters receive distinct digits in `{1, ..., 2n}`. -/
lemma letterDigit_injective {n : ℕ} : Function.Injective (letterDigit (n := n)) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  cases b₁ <;> cases b₂
  · change 2 * i₁.val + 2 = 2 * i₂.val + 2 at h
    exact Prod.ext (Fin.ext (show i₁.val = i₂.val by omega)) rfl
  · change 2 * i₁.val + 2 = 2 * i₂.val + 1 at h; omega
  · change 2 * i₁.val + 1 = 2 * i₂.val + 2 at h; omega
  · change 2 * i₁.val + 1 = 2 * i₂.val + 1 at h
    exact Prod.ext (Fin.ext (show i₁.val = i₂.val by omega)) rfl

/-- Injective base-`(2n + 1)` Gödel code of a signed word `w : List (Fin n × Bool)`. -/
def wordCode {n : ℕ} : List (Fin n × Bool) → ℕ
  | [] => 0
  | ℓ :: ws => wordBase n * wordCode ws + letterDigit ℓ

@[simp, grind =] lemma wordCode_nil (n : ℕ) : wordCode ([] : List (Fin n × Bool)) = 0 := rfl

@[simp, grind =] lemma wordCode_cons {n : ℕ} (ℓ : Fin n × Bool) (ws : List (Fin n × Bool)) :
    wordCode (ℓ :: ws) = wordBase n * wordCode ws + letterDigit ℓ := rfl

/-- Unique base-`(2n + 1)` decomposition of a nonzero word code into leading letter and tail. -/
lemma wordCode_eq_add_iff {n : ℕ} (w : List (Fin n × Bool)) (m : ℕ) (ℓ : Fin n × Bool) :
    wordCode w = wordBase n * m + letterDigit ℓ ↔ ∃ ws, w = ℓ :: ws ∧ wordCode ws = m := by
  constructor
  · intro h
    cases w with
    | nil => have := letterDigit_pos ℓ; simp only [wordCode_nil] at h; omega
    | cons ℓ' ws =>
      simp only [wordCode_cons] at h
      have hmod := congrArg (· % wordBase n) h
      have hdiv := congrArg (· / wordBase n) h
      have hB : 0 < wordBase n := by unfold wordBase; omega
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (letterDigit_lt_wordBase ℓ'),
        Nat.mod_eq_of_lt (letterDigit_lt_wordBase ℓ)] at hmod
      rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt (letterDigit_lt_wordBase ℓ'),
        Nat.div_eq_of_lt (letterDigit_lt_wordBase ℓ), Nat.add_zero, Nat.add_zero] at hdiv
      exact ⟨ws, by rw [letterDigit_injective hmod], hdiv⟩
  · rintro ⟨ws, rfl, rfl⟩; rfl

/-- `wordCode` is injective on `List (Fin n × Bool)`. -/
theorem wordCode_injective {n : ℕ} : Function.Injective (wordCode (n := n)) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons ℓ ws => have := letterDigit_pos ℓ; simp only [wordCode_nil, wordCode_cons] at h; omega
  | cons ℓ₁ ws₁ ih =>
    intro w₂ h
    obtain ⟨ws₂, rfl, hws⟩ := (wordCode_eq_add_iff w₂ (wordCode ws₁) ℓ₁).mp h.symm
    rw [ih hws.symm]

/-- `wordCode` is primitive recursive on `List (Fin n × Bool)`. -/
theorem primrec_wordCode (n : ℕ) : Primrec (wordCode (n := n)) := by
  have hfold : ∀ w : List (Fin n × Bool),
      w.foldr (fun ℓ acc ↦ wordBase n * acc + letterDigit ℓ) 0 = wordCode w := fun w ↦ by
    induction w with
    | nil => rfl
    | cons ℓ ws ih => simp [wordCode_cons, ih]
  have hdig : Primrec (letterDigit (n := n)) := Primrec.dom_finite _
  have hstep : Primrec₂ (fun (_ : List (Fin n × Bool)) (p : (Fin n × Bool) × ℕ) ↦
      wordBase n * p.2 + letterDigit p.1) :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const (wordBase n)) (Primrec.snd.comp Primrec.snd))
      (hdig.comp (Primrec.fst.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq hfold

private lemma coprod_map_injective {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁]
    [Group H₂] {f₁ : G₁ →* H₁} {f₂ : G₂ →* H₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (Monoid.Coprod.map f₁ f₂) := by
  let u₁ : Unit →* G₁ := 1; let u₂ : Unit →* G₂ := 1
  let v₁ : Unit →* H₁ := 1; let v₂ : Unit →* H₂ := 1
  have hu₁ : Function.Injective u₁ := fun _ _ _ ↦ rfl
  have hu₂ : Function.Injective u₂ := fun _ _ _ ↦ rfl
  have hv₁ : Function.Injective v₁ := fun _ _ _ ↦ rfl
  have hv₂ : Function.Injective v₂ := fun _ _ _ ↦ rfl
  let pG : G₁ ∗ G₂ →* Group.AmalgProd u₁ u₂ :=
    Monoid.Coprod.lift (Group.AmalgProd.inl u₁ u₂) (Group.AmalgProd.inr u₁ u₂)
  let qG : Group.AmalgProd u₁ u₂ →* G₁ ∗ G₂ :=
    Group.AmalgProd.lift Monoid.Coprod.inl Monoid.Coprod.inr (by ext ⟨⟩; simp [u₁, u₂])
  have hqp : qG.comp pG = MonoidHom.id (G₁ ∗ G₂) :=
    Monoid.Coprod.hom_ext (by ext; simp [qG, pG]) (by ext; simp [qG, pG])
  let pH : H₁ ∗ H₂ →* Group.AmalgProd v₁ v₂ :=
    Monoid.Coprod.lift (Group.AmalgProd.inl v₁ v₂) (Group.AmalgProd.inr v₁ v₂)
  rw [injective_iff_map_eq_one]; intro x hx; by_contra hx1
  obtain ⟨⟨⟩, l, hred, hl⟩ := Group.AmalgProd.exists_base_mul_alternatingReduced hu₁ hu₂ (pG x)
  have hx_eq : x = (l.map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod := by
    have h1 := congrArg qG hl.symm
    rw [show qG (pG x) = x from DFunLike.congr_fun hqp x] at h1
    rw [h1, map_mul, show u₁ () = 1 from rfl, map_one, map_one, one_mul, Group.AmalgProd.eval_def,
      map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun z _ ↦ by cases z <;> simp [qG])
  have hlne : l ≠ [] := fun h0 ↦ hx1 (by rw [hx_eq, h0]; rfl)
  let l' : List (H₁ ⊕ H₂) := l.map (Sum.map f₁ f₂)
  have hl'ne : l' ≠ [] := fun h0 ↦ hlne (List.map_eq_nil_iff.mp h0)
  have hl'red : Group.AmalgProd.IsAlternatingReduced v₁ v₂ l' := by
    refine ⟨List.isChain_map_of_isChain (Sum.map f₁ f₂) (fun a b hab ↦ ?_) hred.1, ?_⟩
    · cases a <;> cases b <;> simp_all
    · intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      cases z with
      | inl g =>
        rintro ⟨⟨⟩, hEq⟩
        exact hred.2 (Sum.inl g) hz ⟨(), hf₁ (by simpa [u₁, v₁] using hEq)⟩
      | inr g =>
        rintro ⟨⟨⟩, hEq⟩
        exact hred.2 (Sum.inr g) hz ⟨(), hf₂ (by simpa [u₂, v₂] using hEq)⟩
  refine Group.AmalgProd.eval_not_mem_base_range hv₁ hv₂ hl'ne hl'red ⟨(), ?_⟩
  rw [MonoidHom.comp_apply, map_one, map_one, Group.AmalgProd.eval_def]
  have hmap := congrArg pH hx; rw [hx_eq, map_one, map_list_prod, map_list_prod, List.map_map,
    List.map_map] at hmap
  simpa only [l', List.map_map] using
    (congrArg List.prod (List.map_congr_left fun z _ ↦ by cases z <;> rfl)).trans hmap |>.symm

/-- Endomorphism of `HigmanBase 1` fixing `baseC 1` and scaling the vector coordinate by `B`. -/
def wordScaleHom (B : ℕ) : HigmanBase 1 →* HigmanBase 1 :=
  Monoid.Coprod.map (MonoidHom.id (Multiplicative ℤ))
    { toFun := fun f i ↦ (f i) ^ B
      map_one' := by ext i; simp
      map_mul' := fun f g ↦ by ext i; simp [mul_pow] }

/-- `wordScaleHom B` is injective whenever `B ≠ 0`. -/
theorem wordScaleHom_injective (B : ℕ) (hB : B ≠ 0) : Function.Injective (wordScaleHom B) := by
  refine coprod_map_injective Function.injective_id fun f g h ↦ ?_
  ext i
  have hi := congrArg Multiplicative.toAdd (congrFun h i)
  change (B : ℤ) * Multiplicative.toAdd (f i) = (B : ℤ) * Multiplicative.toAdd (g i) at hi
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hB) hi)

private lemma wordScaleHom_baseC (B : ℕ) : wordScaleHom B (baseC 1) = baseC 1 := rfl

private lemma wordScaleHom_baseVec (B : ℕ) (v : Fin 1 → ℤ) :
    wordScaleHom B (baseVec 1 v) = baseVec 1 (fun i ↦ (B : ℤ) * v i) := by
  simp only [wordScaleHom, baseVec_def, Monoid.Coprod.map_apply_inr, MonoidHom.coe_mk,
    OneHom.coe_mk]
  exact congrArg Monoid.Coprod.inr (funext fun i ↦ by rw [← ofAdd_nsmul, nsmul_eq_mul])

private lemma wordScaleHom_conjC (B : ℕ) (v : Fin 1 → ℤ) :
    wordScaleHom B (conjC 1 v) = conjC 1 (fun i ↦ (B : ℤ) * v i) := by
  simp [conjC_def, wordScaleHom_baseC, wordScaleHom_baseVec]

/-- Associated subgroup isomorphism `⊤ ≃* (wordScaleHom (wordBase n)).range` on `HigmanBase 1`. -/
noncomputable def wordScaleEquiv (n : ℕ) :
    (⊤ : Subgroup (HigmanBase 1)) ≃* (wordScaleHom (wordBase n)).range :=
  Subgroup.topEquiv.trans
    (MonoidHom.ofInjective (wordScaleHom_injective (wordBase n) (by unfold wordBase; omega)))

/-- Finitely presented HNN extension of `HigmanBase 1` realizing `conjC 1 ![m] ↦ conjC 1 ![B * m]`
(with `B = wordBase n = 2 * n + 1`) by conjugation. -/
noncomputable abbrev wordScaleHNN (n : ℕ) : Type :=
  HNNExtension (HigmanBase 1) ⊤ (wordScaleHom (wordBase n)).range (wordScaleEquiv n)

/-- `wordScaleHNN n` is finitely presented for every `n : ℕ`. -/
instance instIsFinitelyPresentedWordScaleHNN (n : ℕ) :
    Group.IsFinitelyPresented (wordScaleHNN n) := by
  let eTop : HigmanBase 1 ≃* (⊤ : Subgroup (HigmanBase 1)) := Subgroup.topEquiv.symm
  have hfg : Group.FG (⊤ : Subgroup (HigmanBase 1)) :=
    Group.fg_of_surjective (f := eTop.toMonoidHom) eTop.surjective
  exact Group.IsFinitelyPresented.hnnExtension (wordScaleEquiv n)

private noncomputable def scaleConjAut {n : ℕ} (ℓ : Fin n × Bool) : MulAut (wordScaleHNN n) :=
  MulAut.conj ((HNNExtension.of (φ := wordScaleEquiv n)
    (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * HNNExtension.t (φ := wordScaleEquiv n))

private lemma scaleConjAut_of_conjC {n : ℕ} (ℓ : Fin n × Bool) (m : ℤ) :
    scaleConjAut ℓ (HNNExtension.of (φ := wordScaleEquiv n) (conjC 1 ![m])) =
      HNNExtension.of (φ := wordScaleEquiv n)
        (conjC 1 ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)]) := by
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let tE : wordScaleHNN n := HNNExtension.t (φ := wordScaleEquiv n)
  have ht : tE * ofE (conjC 1 ![m]) * tE⁻¹ =
      ofE (conjC 1 ![(wordBase n : ℤ) * m]) := by
    have hc := (HNNExtension.equiv_eq_conj (φ := wordScaleEquiv n)
      ⟨conjC 1 ![m], Subgroup.mem_top _⟩).symm
    have hsc : ((wordScaleEquiv n ⟨conjC 1 ![m], Subgroup.mem_top _⟩ : _) : HigmanBase 1) =
        conjC 1 ![(wordBase n : ℤ) * m] := by
      change wordScaleHom (wordBase n) (conjC 1 ![m]) = _
      rw [wordScaleHom_conjC]; congr 1; ext i; fin_cases i; simp
    rw [hsc] at hc; exact hc
  change ((ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE) * ofE (conjC 1 ![m]) *
      ((ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE)⁻¹ = _
  rw [mul_inv_rev, inv_inv, show (ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE *
        ofE (conjC 1 ![m]) * (tE⁻¹ * ofE (baseVec 1 ![(letterDigit ℓ : ℤ)])) =
      (ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * (tE * ofE (conjC 1 ![m]) * tE⁻¹) *
        ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]) by group, ht]
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1
  rw [conjC_def, conjC_def, show ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)] =
      ![(wordBase n : ℤ) * m] + ![(letterDigit ℓ : ℤ)] by ext i; fin_cases i; simp,
    baseVec_add, mul_inv_rev]
  group

end WordCoding

/-! ### 3. Word-Code Graph and Benignness of Recursively Enumerable Subgroups -/

section BenignRE

private lemma freeGroup_mk_cons {α : Type*} (a : α) (b : Bool) (l : List (α × Bool)) :
    FreeGroup.mk ((a, b) :: l) = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
      FreeGroup.mk l := by
  cases b
  · change FreeGroup.mk ([(a, false)] ++ l) = (FreeGroup.mk [(a, true)])⁻¹ * FreeGroup.mk l
    rw [← FreeGroup.mul_mk, FreeGroup.inv_mk]; rfl
  · change FreeGroup.mk ([(a, true)] ++ l) = FreeGroup.mk [(a, true)] * FreeGroup.mk l
    exact FreeGroup.mul_mk.symm

private lemma freeGroup_mem_closure_of_iff {α : Type*} [DecidableEq α] (S : Set α)
    (w : FreeGroup α) :
    w ∈ Subgroup.closure (FreeGroup.of '' S) ↔ ∀ p ∈ w.toWord, p.1 ∈ S := by
  constructor
  · intro hw
    let K : Subgroup (FreeGroup α) :=
      { carrier := {x | ∀ p ∈ x.toWord, p.1 ∈ S}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy p hp ↦
          (List.mem_append.mp ((FreeGroup.toWord_mul_sublist x y).subset hp)).elim (hx p) (hy p)
        inv_mem' := fun {x} hx p hp ↦ by
          rw [FreeGroup.toWord_inv] at hp
          simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp; exact hx q hq }
    have hle : Subgroup.closure (FreeGroup.of '' S) ≤ K := by
      rw [Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩ p hp
      simp only [FreeGroup.toWord_of, List.mem_singleton] at hp; exact hp ▸ ha
    exact hle hw
  · intro hw; rw [← FreeGroup.mk_toWord (x := w)]
    generalize w.toWord = l at hw; induction l with
    | nil => exact one_mem _
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      have ha : FreeGroup.of a ∈ Subgroup.closure (FreeGroup.of '' S) :=
        Subgroup.subset_closure ⟨a, hw (a, b) List.mem_cons_self, rfl⟩
      have hrest := ih (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
      rw [freeGroup_mk_cons]; cases b
      · exact mul_mem (inv_mem ha) hrest
      · exact mul_mem ha hrest

private lemma freeGroup_map_mk {α β : Type*} (f : α → β) :
    ∀ l : List (α × Bool), FreeGroup.map f (FreeGroup.mk l) = FreeGroup.mk (l.map (Prod.map f id))
  | [] => map_one _
  | (a, b) :: rest => by
    rw [freeGroup_mk_cons, map_mul, freeGroup_map_mk f rest, List.map_cons, freeGroup_mk_cons]
    cases b <;> simp

private lemma toWord_freeGroup_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) := by
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (Prod.map f id)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact freeGroup_map_mk f w.toWord
  rw [hmk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  rw [FreeGroup.IsReduced, List.isChain_map]
  exact FreeGroup.isReduced_toWord.imp fun {a b} hab hEq ↦ hab (hf hEq)

private def letterVal {n : ℕ} (ℓ : Fin n × Bool) : FreeGroup (Fin n) :=
  if ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹

private lemma freeGroup_mk_cons_letterVal {n : ℕ} (ℓ : Fin n × Bool) (ws : List (Fin n × Bool)) :
    FreeGroup.mk (ℓ :: ws) = letterVal ℓ * FreeGroup.mk ws :=
  freeGroup_mk_cons ℓ.1 ℓ.2 ws

private def letterAut {n : ℕ} (ℓ : Fin n × Bool) :
    MulAut (FreeGroup (Fin n) ∗ Multiplicative ℤ) :=
  let x : FreeGroup (Fin n) ∗ Multiplicative ℤ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let fwd : FreeGroup (Fin n) ∗ Multiplicative ℤ →* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
    Monoid.Coprod.lift Monoid.Coprod.inl (zpowersHom _ (x * Monoid.Coprod.inl (letterVal ℓ)))
  let bwd : FreeGroup (Fin n) ∗ Multiplicative ℤ →* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
    Monoid.Coprod.lift Monoid.Coprod.inl (zpowersHom _ (x * Monoid.Coprod.inl (letterVal ℓ)⁻¹))
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul
    left_inv := fun z ↦ DFunLike.congr_fun (show bwd.comp fwd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun g ↦ by simp [fwd, bwd])
        (MonoidHom.ext_mint (by
          change bwd (fwd x) = x
          have h1 : fwd x = x * Monoid.Coprod.inl (letterVal ℓ) := by
            simp [fwd, x, zpowersHom_apply]
          have h2 : bwd x = x * Monoid.Coprod.inl (letterVal ℓ)⁻¹ := by
            simp [bwd, x, zpowersHom_apply]
          have h3 : bwd (Monoid.Coprod.inl (letterVal ℓ)) = Monoid.Coprod.inl (letterVal ℓ) := by
            simp [bwd]
          rw [h1, map_mul, h2, h3, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]))) z
    right_inv := fun z ↦ DFunLike.congr_fun (show fwd.comp bwd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun g ↦ by simp [fwd, bwd])
        (MonoidHom.ext_mint (by
          change fwd (bwd x) = x
          have h1 : bwd x = x * Monoid.Coprod.inl (letterVal ℓ)⁻¹ := by
            simp [bwd, x, zpowersHom_apply]
          have h2 : fwd x = x * Monoid.Coprod.inl (letterVal ℓ) := by
            simp [fwd, x, zpowersHom_apply]
          have h3 : fwd (Monoid.Coprod.inl (letterVal ℓ)⁻¹) =
              Monoid.Coprod.inl (letterVal ℓ)⁻¹ := by simp [fwd]
          rw [h1, map_mul, h2, h3, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]))) z }

private lemma letterAut_apply {n : ℕ} (ℓ : Fin n × Bool) (w : FreeGroup (Fin n)) :
    letterAut ℓ (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl w) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (letterVal ℓ * w) := by
  rw [map_mul]
  have h1 : letterAut ℓ (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (letterVal ℓ) := by
    simp [letterAut, zpowersHom_apply]
  have h2 : letterAut ℓ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w := by simp [letterAut]
  rw [h1, h2, mul_assoc, ← map_mul]

private noncomputable def wordGraphGen (n : ℕ) (w : List (Fin n × Bool)) :
    (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n :=
  (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w),
    HNNExtension.of (φ := wordScaleEquiv n) (conjC 1 ![(wordCode w : ℤ)]))

private lemma wordGraph_inf_snd {n : ℕ} (X : Set (Fin 1 → ℤ)) :
    let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
    Subgroup.closure (Set.range (wordGraphGen n)) ⊓
        (⊤ : Subgroup (FreeGroup (Fin n) ∗ Multiplicative ℤ)).prod ((conjSubgroup 1 X).map ofE) =
      Subgroup.closure (wordGraphGen n '' {w | ![(wordCode w : ℤ)] ∈ X}) := by
  classical
  intro ofE
  refine le_antisymm ?_ (le_inf
    (Subgroup.closure_mono (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
    (by
      rw [Subgroup.closure_le]
      rintro _ ⟨w, hwX, rfl⟩
      exact ⟨Subgroup.mem_top _, conjC 1 ![(wordCode w : ℤ)],
        (conjC_mem_conjSubgroup_iff 1 X _).mpr hwX, rfl⟩))
  let γ : FreeGroup (List (Fin n × Bool)) →*
      (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n := FreeGroup.lift (wordGraphGen n)
  let enc : List (Fin n × Bool) → (Fin 1 → ℤ) := fun w ↦ ![(wordCode w : ℤ)]
  have henc_inj : Function.Injective enc := fun w₁ w₂ h ↦
    wordCode_injective (Int.ofNat.inj (congrFun h 0))
  have hW_range : Subgroup.closure (Set.range (wordGraphGen n)) = γ.range := by
    refine le_antisymm (by rw [Subgroup.closure_le]; rintro _ ⟨w, rfl⟩; exact ⟨FreeGroup.of w, by
        simp [γ]⟩) ?_
    rintro _ ⟨u, rfl⟩
    refine FreeGroup.induction_on u (by simp) (fun w ↦ by
        simp only [γ, FreeGroup.lift_apply_of]; exact Subgroup.subset_closure ⟨w, rfl⟩)
      (fun w ih ↦ by rw [map_inv]; exact inv_mem ih)
      (fun a b iha ihb ↦ by rw [map_mul]; exact mul_mem iha ihb)
  rintro z ⟨hzW, hzP⟩
  obtain ⟨u, rfl⟩ := (hW_range ▸ hzW : z ∈ γ.range)
  have hsnd : (γ u).2 = ofE (conjCHom 1 (FreeGroup.map enc u)) := by
    have hcomp : (MonoidHom.snd _ _).comp γ = (ofE.comp (conjCHom 1)).comp (FreeGroup.map enc) := by
      ext w; simp [γ, wordGraphGen, enc, ofE]
    exact DFunLike.congr_fun hcomp u
  have hu_mem : FreeGroup.map enc u ∈ Subgroup.closure (FreeGroup.of '' X) := by
    have h2 : ofE (conjCHom 1 (FreeGroup.map enc u)) ∈ (conjSubgroup 1 X).map ofE := hsnd ▸ hzP.2
    obtain ⟨y, hy, hyEq⟩ := h2
    have hy' : conjCHom 1 (FreeGroup.map enc u) ∈ conjSubgroup 1 X :=
      (HNNExtension.of_injective (φ := wordScaleEquiv n) hyEq) ▸ hy
    rw [conjSubgroup_eq_map] at hy'
    obtain ⟨v, hv, hvEq⟩ := hy'
    exact (conjCHom_injective 1 hvEq) ▸ hv
  have hu_sub : u ∈ Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X}) := by
    rw [freeGroup_mem_closure_of_iff] at hu_mem ⊢
    rw [toWord_freeGroup_map_of_injective henc_inj] at hu_mem
    intro p hp
    exact hu_mem (Prod.map enc id p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hle : (Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X})).map γ ≤
      Subgroup.closure (wordGraphGen n '' {w | enc w ∈ X}) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨w, hwX, by simp [γ]⟩
  exact hle ⟨u, hu_sub, rfl⟩

private lemma isBenign_wordGraph (n : ℕ) :
    (Subgroup.closure (Set.range (wordGraphGen n))).IsBenign := by
  let Γ := (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let W : Subgroup Γ := Subgroup.closure (Set.range (wordGraphGen n))
  let S₀ : Subgroup Γ := Subgroup.zpowers (wordGraphGen n [])
  have hS₀_fg : Group.FG S₀ := inferInstance
  let eIdx : Fin (n + n) ≃ Fin n × Bool :=
    (finSumFinEquiv (m := n) (n := n)).symm.trans
      { toFun := Sum.elim (fun i ↦ (i, true)) (fun i ↦ (i, false))
        invFun := fun p ↦ if p.2 then Sum.inl p.1 else Sum.inr p.1
        left_inv := fun s ↦ by cases s <;> rfl
        right_inv := fun p ↦ by rcases p with ⟨i, b⟩; cases b <;> rfl }
  let K_nat : Subgroup (wordScaleHNN n) :=
    (conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0}).map ofE
  have hK_nat : K_nat.IsBenign :=
    isBenignSet_nonneg_one.map_of_injective (HNNExtension.of_injective (φ := wordScaleEquiv n))
  let A : Fin (n + n) → Subgroup Γ := fun _ ↦ (⊤ : Subgroup _).prod K_nat
  let Φ : Fin (n + n) → MulAut Γ :=
    fun idx ↦ MulEquiv.prodCongr (letterAut (eIdx idx)) (scaleConjAut (eIdx idx))
  let B : Fin (n + n) → Subgroup Γ := fun idx ↦ (A idx).map (Φ idx).toMonoidHom
  have hA : ∀ idx, (A idx).IsBenign := fun _ ↦ Subgroup.IsBenign.top.prod hK_nat
  have hB : ∀ idx, (B idx).IsBenign := fun idx ↦ (hA idx).of_mulEquiv (Φ idx)
  have hΦ_gen : ∀ (idx : Fin (n + n)) (w : List (Fin n × Bool)),
      Φ idx (wordGraphGen n w) = wordGraphGen n (eIdx idx :: w) := fun idx w ↦ by
    refine Prod.ext ?_ ?_
    · change letterAut (eIdx idx)
        (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w)) = _
      rw [letterAut_apply, ← freeGroup_mk_cons_letterVal]; rfl
    · change scaleConjAut (eIdx idx) (ofE (conjC 1 ![(wordCode w : ℤ)])) =
        ofE (conjC 1 ![(wordCode (eIdx idx :: w) : ℤ)])
      rw [scaleConjAut_of_conjC]
      exact congrArg ofE (congrArg (conjC 1) (by ext i; fin_cases i; simp [wordCode_cons]))
  have hB_eq : ∀ idx : Fin (n + n),
      B idx = (⊤ : Subgroup _).prod ((conjSubgroup 1
        {v : Fin 1 → ℤ | ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE) :=
    fun idx ↦ by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨a, e⟩, ⟨-, he⟩, rfl⟩
        refine ⟨Subgroup.mem_top _, ?_⟩
        change scaleConjAut (eIdx idx) e ∈ _
        have hle : K_nat.map (scaleConjAut (eIdx idx)).toMonoidHom ≤
            (conjSubgroup 1 {v : Fin 1 → ℤ |
              ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE := by
          rw [show K_nat = Subgroup.closure ((ofE ∘ conjC 1) '' {v : Fin 1 → ℤ | 0 ≤ v 0}) by
              simp only [K_nat, conjSubgroup_def, MonoidHom.map_closure]; rw [← Set.image_comp],
            MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨_, ⟨v, hv0, rfl⟩, rfl⟩
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hv0
          have hv_eq : v = ![(m : ℤ)] := by ext i; fin_cases i; simpa using hm
          rw [hv_eq]
          change scaleConjAut (eIdx idx) (ofE (conjC 1 ![(m : ℤ)])) ∈ _
          rw [scaleConjAut_of_conjC]
          exact ⟨conjC 1 ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr ⟨m, by simp⟩, rfl⟩
        exact hle ⟨e, he, rfl⟩
      · rintro ⟨a, e⟩ ⟨-, he⟩
        obtain ⟨y, hy, rfl⟩ := he
        have hle : (conjSubgroup 1 {v : Fin 1 → ℤ |
            ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE ≤
            K_nat.map (scaleConjAut (eIdx idx)).toMonoidHom := by
          rw [conjSubgroup_def, MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨_, ⟨v, ⟨m, hm⟩, rfl⟩, rfl⟩
          have hv_eq : v = ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)] := by
            ext i; fin_cases i; simpa using hm
          rw [hv_eq]
          exact ⟨ofE (conjC 1 ![(m : ℤ)]), ⟨conjC 1 ![(m : ℤ)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr (by simp), rfl⟩,
            scaleConjAut_of_conjC (eIdx idx) (m : ℤ)⟩
        obtain ⟨e₀, he₀, he₀Eq⟩ := hle ⟨y, hy, rfl⟩
        exact ⟨((letterAut (eIdx idx))⁻¹ a, e₀), ⟨Subgroup.mem_top _, he₀⟩,
          Prod.ext (by change letterAut (eIdx idx) ((letterAut (eIdx idx))⁻¹ a) = a; simp)
            (by change scaleConjAut (eIdx idx) e₀ = ofE y; exact he₀Eq)⟩
  have hEq : W = partialAutClosure S₀ A B Φ := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨w, rfl⟩
      induction w with
      | nil => exact le_partialAutClosure S₀ A B Φ (Subgroup.mem_zpowers _)
      | cons ℓ ws ih =>
        let idx := eIdx.symm ℓ
        have hA_mem : wordGraphGen n ws ∈ A idx :=
          ⟨Subgroup.mem_top _, conjC 1 ![(wordCode ws : ℤ)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr (by simp), rfl⟩
        have hstep := partialAutClosure_map_le S₀ A B Φ idx
          ⟨wordGraphGen n ws, ⟨ih, hA_mem⟩, rfl⟩
        change Φ idx (wordGraphGen n ws) ∈ partialAutClosure S₀ A B Φ at hstep
        rwa [hΦ_gen, eIdx.apply_symm_apply] at hstep
    · rw [partialAutClosure_def]
      refine sInf_le ⟨Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨[], rfl⟩),
        fun idx ↦ ⟨?_, ?_⟩⟩
      · refine (Subgroup.map_mono inf_le_left).trans ?_
        rw [show W = Subgroup.closure (Set.range (wordGraphGen n)) from rfl, MonoidHom.map_closure,
          Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        change Φ idx (wordGraphGen n w) ∈ W
        rw [hΦ_gen]; exact Subgroup.subset_closure ⟨eIdx idx :: w, rfl⟩
      · rw [hB_eq idx, wordGraph_inf_snd, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, ⟨m, hm⟩, rfl⟩, rfl⟩
        have hm' : wordCode w = wordBase n * m + letterDigit (eIdx idx) := by
          have : ((wordCode w : ℤ)) = (wordBase n : ℤ) * m + letterDigit (eIdx idx) := by
            simpa using hm
          exact_mod_cast this
        obtain ⟨ws, rfl, -⟩ := (wordCode_eq_add_iff w m (eIdx idx)).mp hm'
        change (Φ idx)⁻¹ (wordGraphGen n (eIdx idx :: ws)) ∈ W
        rw [← hΦ_gen idx ws, MulAut.inv_apply_self]
        exact Subgroup.subset_closure ⟨ws, rfl⟩
  change W.IsBenign
  rw [hEq]
  exact isBenign_partialAutClosure A B Φ hA hB (fun _ ↦ rfl)

/-- **Benignness of recursively enumerable subgroups**: every subgroup `R` of `FreeGroup (Fin n)`
with recursively enumerable membership predicate `REPred (· ∈ R)` is benign. -/
theorem isBenign_of_rePred {n : ℕ} {R : Subgroup (FreeGroup (Fin n))} (hR : REPred (· ∈ R)) :
    R.IsBenign := by
  let F := FreeGroup (Fin n)
  let Fx := F ∗ Multiplicative ℤ
  let x : Fx := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let inlF : F →* Fx := Monoid.Coprod.inl
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let C_R : Set ℕ := {k | ∃ w : List (Fin n × Bool), wordCode w = k ∧ FreeGroup.mk w ∈ R}
  have hC_R : REPred (· ∈ C_R) := by
    have hpre : REPred (fun w : List (Fin n × Bool) ↦ FreeGroup.mk w ∈ R) :=
      PaperLib.REPred.preimage FreeGroup.computable_mk hR
    exact (PaperLib.REPred.image hpre (primrec_wordCode n).to_comp).of_eq fun k ↦ by
      simp only [Set.mem_ofPred_eq, C_R]
      exact ⟨fun ⟨w, hw, hwk⟩ ↦ ⟨w, hwk, hw⟩, fun ⟨w, hwk, hw⟩ ↦ ⟨w, hw, hwk⟩⟩
  let X_R : Set (Fin 1 → ℤ) := {v | ∃ k : ℕ, v 0 = k ∧ k ∈ C_R}
  have hX_R : IsBenignSet X_R := isBenignSet_of_rePred hC_R
  let K_R : Subgroup (wordScaleHNN n) := (conjSubgroup 1 X_R).map ofE
  have hK_R : K_R.IsBenign :=
    hX_R.map_of_injective (HNNExtension.of_injective (φ := wordScaleEquiv n))
  let W_R : Subgroup (Fx × wordScaleHNN n) :=
    Subgroup.closure (Set.range (wordGraphGen n)) ⊓ (⊤ : Subgroup Fx).prod K_R
  have hW_R_benign : W_R.IsBenign :=
    (isBenign_wordGraph n).inf (Subgroup.IsBenign.top.prod hK_R)
  have hW_R_eq : W_R = Subgroup.closure (wordGraphGen n '' {w | FreeGroup.mk w ∈ R}) := by
    rw [show W_R = Subgroup.closure (Set.range (wordGraphGen n)) ⊓
        (⊤ : Subgroup Fx).prod ((conjSubgroup 1 X_R).map ofE) from rfl, wordGraph_inf_snd]
    congr 2; ext w; simp only [Set.mem_ofPred_eq, X_R, C_R, Matrix.cons_val_zero]
    constructor
    · rintro ⟨k, hk, w', rfl, hw'R⟩
      exact (wordCode_injective (Int.ofNat.inj hk.symm)) ▸ hw'R
    · intro hwR; exact ⟨wordCode w, rfl, w, rfl, hwR⟩
  let J : Subgroup (Fx × wordScaleHNN n) := W_R ⊔ (⊥ : Subgroup Fx).prod (⊤ : Subgroup _)
  have hJ_benign : J.IsBenign :=
    hW_R_benign.sup (Subgroup.IsBenign.bot.prod Subgroup.IsBenign.top)
  let P_R : Subgroup Fx := J.comap (MonoidHom.inl Fx (wordScaleHNN n))
  have hP_R_benign : P_R.IsBenign := hJ_benign.comap_of_injective (Prod.mk_left_injective 1)
  have hP_R_eq : P_R = Subgroup.closure {y : Fx | ∃ r ∈ R, y = x * inlF r} := by
    have hfst : P_R = W_R.map (MonoidHom.fst Fx (wordScaleHNN n)) := by
      refine le_antisymm ?_ ?_
      · intro a ha
        have hle : J ≤ (W_R.map (MonoidHom.fst Fx (wordScaleHNN n))).prod ⊤ :=
          sup_le (fun p hp ↦ ⟨⟨p, hp, rfl⟩, Subgroup.mem_top _⟩)
            (by rintro ⟨u, _⟩ ⟨hu, -⟩; exact ⟨hu ▸ one_mem _, Subgroup.mem_top _⟩)
        exact (hle ha).1
      · rintro _ ⟨⟨a, e⟩, hae, rfl⟩
        change (a, 1) ∈ J
        rw [show (a, (1 : wordScaleHNN n)) = (a, e) * (1, e⁻¹) by simp]
        exact mul_mem (Subgroup.mem_sup_left hae)
          (Subgroup.mem_sup_right ⟨rfl, Subgroup.mem_top _⟩)
    rw [hfst, hW_R_eq, MonoidHom.map_closure]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hwR, rfl⟩, rfl⟩; exact ⟨FreeGroup.mk w, hwR, rfl⟩
    · rintro ⟨r, hrR, rfl⟩
      refine ⟨wordGraphGen n r.toWord, ⟨r.toWord, by rwa [FreeGroup.mk_toWord], rfl⟩, ?_⟩
      change x * inlF (FreeGroup.mk r.toWord) = x * inlF r
      rw [FreeGroup.mk_toWord]
  let πF : Fx →* F := Monoid.Coprod.lift (MonoidHom.id F) 1
  have hinlF_inj : Function.Injective inlF :=
    Function.LeftInverse.injective (g := πF) fun g ↦ Monoid.Coprod.lift_apply_inl _ _ g
  have hcomap : P_R.comap inlF = R := by
    refine le_antisymm ?_ ?_
    · have hle : P_R ≤ R.comap πF := by
        rw [hP_R_eq, Subgroup.closure_le]
        rintro _ ⟨r, hrR, rfl⟩
        change πF (x * inlF r) ∈ R
        rw [map_mul, show πF x = 1 from Monoid.Coprod.lift_apply_inr _ _ _,
          show πF (inlF r) = r from Monoid.Coprod.lift_apply_inl _ _ _, one_mul]
        exact hrR
      intro g hg
      have hg' : πF (inlF g) ∈ R := hle hg
      rwa [show πF (inlF g) = g from Monoid.Coprod.lift_apply_inl _ _ _] at hg'
    · intro r hrR
      have hx : x ∈ P_R := by
        rw [hP_R_eq]; exact Subgroup.subset_closure ⟨1, R.one_mem, by simp [inlF]⟩
      have hxr : x * inlF r ∈ P_R := by
        rw [hP_R_eq]; exact Subgroup.subset_closure ⟨r, hrR, rfl⟩
      change inlF r ∈ P_R
      rw [show inlF r = x⁻¹ * (x * inlF r) by group]
      exact mul_mem (inv_mem hx) hxr
  rw [← hcomap]
  exact hP_R_benign.comap_of_injective hinlF_inj

/-- The normal closure of any recursively enumerable relator set `S ⊆ FreeGroup (Fin n)` is benign.
-/
theorem isBenign_normalClosure_of_rePred {n : ℕ} {S : Set (FreeGroup (Fin n))}
    (hS : REPred (· ∈ S)) : (Subgroup.normalClosure S).IsBenign :=
  isBenign_of_rePred (Subgroup.rePred_normalClosure hS)

end BenignRE

/-! ### 4. The Higman Embedding Theorem (1961) -/

section HigmanTheorem

/-- **Higman's Embedding Theorem (1961), presentation form**: every finitely generated recursively
presented group `PresentedGroup S` (`S ⊆ FreeGroup (Fin n)` with `REPred (· ∈ S)`) embeds into a
finitely presented group `H`. -/
theorem exists_fp_embedding_of_rePred_relators {n : ℕ} {S : Set (FreeGroup (Fin n))}
    (hS : REPred (· ∈ S)) :
    ∃ (H : Type) (_ : Group H) (_ : Group.IsFinitelyPresented H)
      (ι : PresentedGroup S →* H), Function.Injective ι :=
  (isBenign_normalClosure_of_rePred hS).exists_fp_embedding_quotient

/-- **Higman's Embedding Theorem (1961)**: a finitely generated group `G` embeds into a finitely
presented group if and only if `G` is recursively presented (`G ≃* PresentedGroup S` for some
`n : ℕ` and recursively enumerable relator set `S ⊆ FreeGroup (Fin n)`). -/
theorem exists_fp_embedding_iff_recursivelyPresented {G : Type u} [Group G] [Group.FG G] :
    (∃ (H : Type u) (_ : Group H) (_ : Group.IsFinitelyPresented H)
        (ι : G →* H), Function.Injective ι) ↔
      ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))),
        REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S) := by
  constructor
  · rintro ⟨H, _, _, ι, hι⟩
    obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
    let φ : FreeGroup (Fin n) →* G := P.lift
    have hφ_surj : Function.Surjective φ := P.lift_surjective
    obtain ⟨m, R, hRfin, ⟨eH⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := H)
    let ψ : FreeGroup (Fin n) →* PresentedGroup R := eH.toMonoidHom.comp (ι.comp φ)
    choose g hg using fun i : Fin n ↦ PresentedGroup.mk_surjective R (ψ (FreeGroup.of i))
    let f : FreeGroup (Fin n) →* FreeGroup (Fin m) := FreeGroup.lift g
    have hf_comp : Computable f := FreeGroup.computable_lift (Primrec.dom_finite g).to_comp
    have hcomm : (PresentedGroup.mk R).comp f = ψ := by
      ext i; simp [f, hg]
    have hker_eq : ∀ w : FreeGroup (Fin n), w ∈ φ.ker ↔ PresentedGroup.mk R (f w) = 1 := fun w ↦ by
      rw [MonoidHom.mem_ker, ← show ψ w = PresentedGroup.mk R (f w) from
        (DFunLike.congr_fun hcomm w).symm]
      change φ w = 1 ↔ eH (ι (φ w)) = 1
      rw [map_eq_one_iff eH eH.injective, map_eq_one_iff ι hι]
    have hker_re : REPred (· ∈ (φ.ker : Set (FreeGroup (Fin n)))) :=
      (PaperLib.REPred.preimage hf_comp (PresentedGroup.rePred_mk_eq_one_of_finite hRfin)).of_eq
        fun w ↦ (hker_eq w).symm
    refine ⟨n, (φ.ker : Set (FreeGroup (Fin n))), hker_re, ⟨?_⟩⟩
    have hnc : Subgroup.normalClosure (φ.ker : Set (FreeGroup (Fin n))) = φ.ker :=
      Subgroup.normalClosure_eq_self φ.ker
    exact (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hnc.symm)
  · rintro ⟨n, S, hS, ⟨e⟩⟩
    obtain ⟨H₀, _, _, ι₀, hι₀⟩ := exists_fp_embedding_of_rePred_relators hS
    let eU : H₀ ≃* ULift.{u} H₀ := MulEquiv.ulift.symm
    have : Group.IsFinitelyPresented (ULift.{u} H₀) := Group.IsFinitelyPresented.equiv eU
    exact ⟨ULift.{u} H₀, inferInstance, inferInstance,
      eU.toMonoidHom.comp (ι₀.comp e.toMonoidHom),
      eU.injective.comp (hι₀.comp e.injective)⟩

end HigmanTheorem

/-! ### 5. Concrete Witness: Non-Finitely-Presented Lamplighter Group Embeds in a F.P. Group -/

section Witness

/-- Relator sequence for the 2-generator lamplighter group
`⟨a, b | a^2 = 1, [a, b^k a b^{-k}] = 1 (k ≥ 1)⟩`. -/
def lamplighterRelator : ℕ → FreeGroup (Fin 2)
  | 0 => FreeGroup.of (0 : Fin 2) * FreeGroup.of (0 : Fin 2)
  | k + 1 =>
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let ak : FreeGroup (Fin 2) := b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
    a * ak * a⁻¹ * ak⁻¹

/-- Relator set of the 2-generator lamplighter presentation on `FreeGroup (Fin 2)`. -/
def lamplighterRelators : Set (FreeGroup (Fin 2)) := Set.range lamplighterRelator

private lemma computable_lamplighterRelator : Computable lamplighterRelator := by
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  have hmul := (FreeGroup.primrec₂_mul (α := Fin 2)).to_comp
  have hinv := (FreeGroup.primrec_inv (α := Fin 2)).to_comp
  have hpowStep : Computable₂ (fun (_ : ℕ) (p : ℕ × FreeGroup (Fin 2)) ↦ p.2 * b) :=
    Computable₂.mk <| hmul.comp (Computable.snd.comp Computable.snd) (Computable.const b)
  have hpow : Computable (fun k : ℕ ↦ b ^ k) :=
    (Computable.nat_rec Computable.id (Computable.const (1 : FreeGroup (Fin 2))) hpowStep).of_eq
      fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, ← ih]; rfl
  have hsucc : Computable (fun k : ℕ ↦
      let ak := b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
      a * ak * a⁻¹ * ak⁻¹) := by
    have hbk : Computable (fun k : ℕ ↦ b ^ (k + 1)) := hpow.comp Primrec.succ.to_comp
    have hak : Computable (fun k : ℕ ↦ b ^ (k + 1) * a * (b ^ (k + 1))⁻¹) :=
      hmul.comp (hmul.comp hbk (Computable.const a)) (hinv.comp hbk)
    exact hmul.comp (hmul.comp (hmul.comp (Computable.const a) hak) (Computable.const a⁻¹))
      (hinv.comp hak)
  exact (Computable.nat_casesOn Computable.id (Computable.const (a * a))
    (hsucc.comp Computable.snd).to₂).of_eq fun k ↦ by cases k <;> rfl

/-- The lamplighter relator set is recursively enumerable. -/
theorem rePred_lamplighterRelators : REPred (· ∈ lamplighterRelators) :=
  (PaperLib.REPred.image PaperLib.REPred.true computable_lamplighterRelator).of_eq fun w ↦ by
    simp [lamplighterRelators]

/-- The lamplighter presentation `PresentedGroup lamplighterRelators` is nontrivial. -/
theorem nontrivial_lamplighter : Nontrivial (PresentedGroup lamplighterRelators) := by
  let π : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = 0 then 1 else Multiplicative.ofAdd 1
  have hrel : ∀ r ∈ lamplighterRelators, π r = 1 := by
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => simp [lamplighterRelator, π]
    | succ k => simp [lamplighterRelator, π]
  let π' : PresentedGroup lamplighterRelators →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun i ↦ if i = 0 then 1 else Multiplicative.ofAdd 1) hrel
  refine ⟨⟨PresentedGroup.of (1 : Fin 2), 1, fun hEq ↦ ?_⟩⟩
  have h1 := congrArg π' hEq
  simp [π'] at h1

private lemma addRight_pow_apply (k : ℕ) (z : ℤ) :
    ((Equiv.addRight (1 : ℤ)) ^ k) z = z + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [Equiv.addRight]; omega

private lemma addRight_pow_inv_apply (k : ℕ) (z : ℤ) :
    (((Equiv.addRight (1 : ℤ)) ^ k)⁻¹) z = z - (k : ℤ) := by
  apply ((Equiv.addRight (1 : ℤ)) ^ k).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, addRight_pow_apply]; omega

private lemma conj_swap_addRight (N k : ℕ) :
    (Equiv.addRight (1 : ℤ)) ^ k * Equiv.swap (0 : ℤ) (N + 1 : ℤ) *
        ((Equiv.addRight (1 : ℤ)) ^ k)⁻¹ =
      Equiv.swap (k : ℤ) ((k : ℤ) + (N + 1 : ℤ)) := by
  ext z
  simp only [Equiv.Perm.mul_apply, addRight_pow_apply, addRight_pow_inv_apply]
  by_cases hz1 : z = (k : ℤ)
  · subst hz1; simp [add_comm]
  · by_cases hz2 : z = (k : ℤ) + (N + 1 : ℤ)
    · subst hz2; simp [Equiv.swap_apply_right, show (k : ℤ) + (N + 1 : ℤ) - k = N + 1 by omega]
    · have h1 : z - (k : ℤ) ≠ 0 := by omega
      have h2 : z - (k : ℤ) ≠ (N + 1 : ℤ) := by omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2]; omega

private lemma swap_comm_of_disjoint {a b c d : ℤ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext z; simp only [Equiv.Perm.mul_apply]
  by_cases hza : z = a
  · subst hza
    rw [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases hzb : z = b
    · subst hzb
      rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac had]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
      by_cases hzc : z = c
      · subst hzc
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases hzd : z = d
        · subst hzd
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hzc hzd, Equiv.swap_apply_of_ne_of_ne hza hzb]

/-- The 2-generator lamplighter group `PresentedGroup lamplighterRelators` is not finitely
presented. -/
theorem not_isFinitelyPresented_lamplighter :
    ¬ Group.IsFinitelyPresented (PresentedGroup lamplighterRelators) := by
  classical
  intro hfp
  obtain ⟨F, hFsub, hFfin, hFeq⟩ :=
    PresentedGroup.exists_finite_subset_normalClosure_eq lamplighterRelators
  let idx : FreeGroup (Fin 2) → ℕ := fun r ↦
    if h : ∃ k, lamplighterRelator k = r then h.choose else 0
  have hidx : ∀ r ∈ F, lamplighterRelator (idx r) = r := fun r hr ↦ by
    have hex : ∃ k, lamplighterRelator k = r := hFsub hr
    simp only [idx, hex, ↓reduceDIte]; exact hex.choose_spec
  let N : ℕ := hFfin.toFinset.sup idx
  let α : Equiv.Perm ℤ := Equiv.swap (0 : ℤ) (N + 1 : ℤ)
  let β : Equiv.Perm ℤ := Equiv.addRight (1 : ℤ)
  let Φ : FreeGroup (Fin 2) →* Equiv.Perm ℤ := FreeGroup.lift fun i ↦ if i = 0 then α else β
  have hΦ_le : Subgroup.normalClosure F ≤ Φ.ker := by
    refine Subgroup.normalClosure_le_normal fun r hrF ↦ ?_
    have hk_le : idx r ≤ N := Finset.le_sup (f := idx) (hFfin.mem_toFinset.mpr hrF)
    rw [← hidx r hrF]
    change Φ (lamplighterRelator (idx r)) = 1
    cases hk : idx r with
    | zero =>
      simp only [lamplighterRelator, map_mul, Φ, FreeGroup.lift_apply_of, ↓reduceIte]
      exact Equiv.swap_mul_self _ _
    | succ k =>
      have hkN : k + 1 ≤ N := hk ▸ hk_le
      simp only [lamplighterRelator, map_mul, map_inv, map_pow, Φ, FreeGroup.lift_apply_of,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [conj_swap_addRight N (k + 1)]
      have hcomm : α * Equiv.swap ((k + 1 : ℕ) : ℤ) (((k + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) =
          Equiv.swap ((k + 1 : ℕ) : ℤ) (((k + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) * α :=
        swap_comm_of_disjoint (by omega) (by omega) (by omega) (by omega)
      rw [hcomm]; group
  have hbad : Φ (lamplighterRelator (N + 1)) = 1 :=
    MonoidHom.mem_ker.mp <| hΦ_le <| hFeq.symm ▸ Subgroup.subset_normalClosure ⟨N + 1, rfl⟩
  simp only [lamplighterRelator, map_mul, map_inv, map_pow, Φ, FreeGroup.lift_apply_of, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] at hbad
  rw [conj_swap_addRight N (N + 1)] at hbad
  have hcomm : α * Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) =
      Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) * α := by
    calc α * Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ))
        = (α * Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) * α⁻¹ *
            (Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)))⁻¹) *
            (Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) * α) := by group
      _ = Equiv.swap ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (N + 1 : ℤ)) * α := by
            rw [hbad, one_mul]
  have h0 := congrArg (fun p : Equiv.Perm ℤ ↦ p 0) hcomm
  simp only [Equiv.Perm.mul_apply, α, Nat.cast_add, Nat.cast_one] at h0
  have h0_ne1 : (0 : ℤ) ≠ (N : ℤ) + 1 := by omega
  have h0_ne2 : (0 : ℤ) ≠ (N : ℤ) + 1 + ((N : ℤ) + 1) := by omega
  rw [Equiv.swap_apply_of_ne_of_ne h0_ne1 h0_ne2, Equiv.swap_apply_left,
    Equiv.swap_apply_left] at h0
  omega

/-- Concrete witness under standard Lean axioms of Higman's Embedding Theorem: there exists a
nontrivial, finitely
generated, non-finitely-presented group embedding into a finitely presented group. -/
theorem exists_nontrivial_not_fp_embeds_fp :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Nontrivial G) (_ : Group.FG G)
      (_ : Group.IsFinitelyPresented H) (ι : G →* H),
      ¬ Group.IsFinitelyPresented G ∧ Function.Injective ι := by
  obtain ⟨H, _, _, ι, hι⟩ := exists_fp_embedding_of_rePred_relators rePred_lamplighterRelators
  exact ⟨PresentedGroup lamplighterRelators, H, inferInstance, inferInstance,
    nontrivial_lamplighter, inferInstance, inferInstance, ι,
    not_isFinitelyPresented_lamplighter, hι⟩

end Witness

end HigmanEmbedding

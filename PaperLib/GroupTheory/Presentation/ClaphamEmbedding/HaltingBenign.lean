module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.HigmanBaseEffective
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.StrongBenign
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.TotalRegisterMachine
public import TauCeti.Computability.RE

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import Mathlib.Computability.Primrec.List

/-!
# Strong Benignness of Register-Machine Halting Sets

Every universally terminating register machine `M : RegisterMachine.Program m r` has a strongly
benign halting-set subgroup `conjSubgroup (r + 1) (haltSet M)` in `HigmanBase (r + 1)`
(`ClaphamEmbedding.isStronglyBenign_haltsAtZero`). Combining this with the total register-machine
realization of computable predicates on `ℕ` yields strong benignness of the 1-dimensional integer
conjugate subgroup attached to any `ComputablePred P` on `ℕ`
(`ClaphamEmbedding.isStronglyBenign_of_computablePred_nat`).

All proofs use only standard Lean axioms.
-/

public section

open _root_.RegisterMachine _root_.RegisterMachine.Program PaperLib.RegisterMachine
  PaperLib.RegisterMachine.Program

namespace PaperLib.ClaphamEmbedding

/-! ### 0. Computability and Algebraic Helpers -/
section Helpers

private lemma primrec_intEquiv : Primrec Equiv.intEquivNatSumNat :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun z ↦ by cases z <;> rfl

private lemma primrecPred_int_nonneg : PrimrecPred fun z : ℤ ↦ 0 ≤ z :=
  (Primrec.eq.comp
    (Primrec.sumCasesOn primrec_intEquiv (Primrec.const true).to₂ (Primrec.const false).to₂)
    (Primrec.const true)).of_eq fun z ↦ by
      cases z with
      | ofNat n => exact iff_of_true rfl (Int.natCast_nonneg n)
      | negSucc n => exact iff_of_false Bool.false_ne_true (by omega)

private lemma primrec_fin_eval {m : ℕ} {σ : Type*} [Primcodable σ] (i : Fin m) :
    Primrec fun v : Fin m → σ ↦ v i :=
  Primrec.fin_app.comp Primrec.id (Primrec.const i)

private lemma computablePred_comap {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {P : β → Prop} {Q : α → Prop} (hf : Computable f) (hP : ComputablePred P)
    (h : ∀ a, P (f a) ↔ Q a) : ComputablePred Q :=
  (ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩ hP).of_eq h

private lemma computablePred_shiftedBox (m : ℕ) (fixed : Finset (Fin m)) (c : Fin m → ℤ) :
    ComputablePred fun v : Fin m → ℤ ↦
      (∀ i ∈ fixed, v i = c i) ∧ (∀ i ∉ fixed, c i ≤ v i) := by
  have hcoord : ∀ i : Fin m, ComputablePred fun v : Fin m → ℤ ↦
      if i ∈ fixed then v i = c i else c i ≤ v i := fun i ↦ by
    by_cases hi : i ∈ fixed <;> simp only [hi, ↓reduceIte]
    · exact ((primrec_fin_eval i).to_comp).computablePred_eq (Computable.const (c i))
    · exact computablePred_comap (((primrec_fin_eval i).to_comp).sub (Computable.const (c i)))
        primrecPred_int_nonneg.computablePred fun _ ↦ sub_nonneg
  have hall : ∀ s : Finset (Fin m), ComputablePred fun v : Fin m → ℤ ↦
      ∀ i ∈ s, if i ∈ fixed then v i = c i else c i ≤ v i := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      exact (Computable.computablePred (p := fun _ : Fin m → ℤ ↦ True)
        (Computable.const true)).of_eq fun _ ↦ by simp
    | cons a _ _ ih => exact ((hcoord a).and ih).of_eq fun _ ↦ by simp
  exact (hall Finset.univ).of_eq fun v ↦ by
    simp only [Finset.mem_univ, forall_true_left]
    exact ⟨fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i, fun i hi ↦ by simpa [hi] using h i⟩,
      fun ⟨h1, h2⟩ i ↦ by by_cases hi : i ∈ fixed <;> simp [hi, h1, h2]⟩

private lemma translateAut_inv_conjC (m : ℕ) (v₀ v : Fin m → ℤ) :
    (translateAut m v₀)⁻¹ (conjC m v) = conjC m (v - v₀) :=
  (translateAut m v₀).injective (by simp)

private lemma map_translateAut_inv_conjSubgroup (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀)⁻¹.toMonoidHom =
      conjSubgroup m ((· - v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ translateAut_inv_conjC m v₀ v

private lemma fg_zpowers {G : Type*} [Group G] (g : G) : Group.FG (Subgroup.zpowers g) :=
  Group.fg_of_surjective (f := (zpowersHom G g).rangeRestrict)
    (zpowersHom G g).rangeRestrict_surjective

end Helpers

/-! ### 1. Register-Machine Halting Sets and Computable Predicates on `ℕ` -/
section HaltingStrongBenign

/-- Encode a register-machine configuration `(q, reg)` as a vector in `Fin (r + 1) → ℤ`, placing
register `j` at coordinate `j.castSucc` and control state `q` at `Fin.last r`. -/
abbrev configVec {m r : ℕ} (c : Config m r) : Fin (r + 1) → ℤ :=
  HigmanEmbedding.configVec c

/-- Definitional unfolding of `ClaphamEmbedding.configVec`. -/
theorem configVec_def {m r : ℕ} (c : Config m r) :
    configVec c = Fin.snoc (fun j : Fin r ↦ (c.2 j : ℤ)) (c.1.val : ℤ) := rfl

@[grind =] theorem configVec_castSucc {m r : ℕ} (c : Config m r) (j : Fin r) :
    configVec c j.castSucc = (c.2 j : ℤ) := HigmanEmbedding.configVec_castSucc c j

@[grind =] theorem configVec_last {m r : ℕ} (c : Config m r) :
    configVec c (Fin.last r) = (c.1.val : ℤ) := HigmanEmbedding.configVec_last c

/-- The configuration encoding `configVec` is injective. -/
theorem configVec_injective {m r : ℕ} : Function.Injective (configVec (m := m) (r := r)) :=
  HigmanEmbedding.configVec_injective

/-- Integer-vector image of the zero-register halting set of `M : RegisterMachine.Program m r`. -/
abbrev haltSet {m r : ℕ} (M : Program m r) : Set (Fin (r + 1) → ℤ) :=
  HigmanEmbedding.haltSet M

/-- Definitional unfolding of `ClaphamEmbedding.haltSet`. -/
theorem haltSet_def {m r : ℕ} (M : Program m r) :
    haltSet M = {v | ∃ c : Config m r, M.HaltsAtZero c ∧ configVec c = v} := rfl

/-- Membership characterization for `ClaphamEmbedding.haltSet`. -/
theorem mem_haltSet_iff {m r : ℕ} (M : Program m r) (v : Fin (r + 1) → ℤ) :
    v ∈ haltSet M ↔ ∃ c : Config m r, M.HaltsAtZero c ∧ configVec c = v :=
  HigmanEmbedding.mem_haltSet_iff M v

@[grind =] theorem configVec_mem_haltSet_iff {m r : ℕ} (M : Program m r) (c : Config m r) :
    configVec c ∈ haltSet M ↔ M.HaltsAtZero c :=
  HigmanEmbedding.configVec_mem_haltSet_iff M c

private def ruleFixed {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Finset (Fin (r + 1)) :=
  Fin.addCases (fun i ↦ match M i with
    | .inc _ _ => {Fin.last r} | .jzdec j _ _ => {Fin.last r, j.castSucc})
    (fun _ ↦ {Fin.last r}) idx

private def ruleCorner {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Fin (r + 1) → ℤ :=
  Fin.addCases (fun i ↦ Pi.single (Fin.last r) (i.val : ℤ)) (fun i ↦ match M i with
    | .inc _ _ => Pi.single (Fin.last r) (i.val : ℤ)
    | .jzdec j _ _ => Pi.single (Fin.last r) (i.val : ℤ) + Pi.single j.castSucc 1) idx

private def ruleDomain {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Set (Fin (r + 1) → ℤ) :=
  {v | (∀ l ∈ ruleFixed M idx, v l = ruleCorner M idx l) ∧
    (∀ l ∉ ruleFixed M idx, ruleCorner M idx l ≤ v l)}

private def ruleShift {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Fin (r + 1) → ℤ :=
  Fin.addCases
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)
      | .jzdec _ q₀ _ => Pi.single (Fin.last r) ((q₀.val : ℤ) - i.val))
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)
      | .jzdec j _ q₁ =>
        Pi.single j.castSucc (-1 : ℤ) + Pi.single (Fin.last r) ((q₁.val : ℤ) - i.val)) idx

private lemma configVec_of_eq {m r : ℕ} {v : Fin (r + 1) → ℤ} {i : Fin m}
    (hlast : v (Fin.last r) = (i.val : ℤ)) (hnn : ∀ a : Fin r, 0 ≤ v a.castSucc) :
    ∃ reg : Fin r → ℕ,
      configVec (i.castSucc, reg) = v ∧ ∀ a : Fin r, (reg a : ℤ) = v a.castSucc :=
  ⟨fun a ↦ (v a.castSucc).toNat, funext fun l ↦ Fin.lastCases (by simpa using hlast.symm)
    (fun a ↦ by simpa using Int.toNat_of_nonneg (hnn a)) l, fun a ↦ Int.toNat_of_nonneg (hnn a)⟩

private lemma configVec_add_inc {m r : ℕ} (i : Fin m) (j : Fin r) (q' : Fin (m + 1))
    (reg : Fin r → ℕ) : configVec (i.castSucc, reg) +
      (Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)) =
    configVec (q', Function.update reg j (reg j + 1)) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j <;> simp [haj]

private lemma configVec_add_jzdec_pos {m r : ℕ} (i : Fin m) (j : Fin r) (q₁ : Fin (m + 1))
    {reg : Fin r → ℕ} {k : ℕ} (hj : reg j = k + 1) : configVec (i.castSucc, reg) +
      (Pi.single j.castSucc (-1 : ℤ) + Pi.single (Fin.last r) ((q₁.val : ℤ) - i.val)) =
    configVec (q₁, Function.update reg j k) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j
  · subst haj; simp only [Pi.add_apply, configVec_castSucc, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last a), add_zero, Function.update_self, hj]; omega
  · simp [haj]

private lemma rule_sound {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) (v : Fin (r + 1) → ℤ)
    (hv : v ∈ ruleDomain M idx) : ∃ c c' : Config m r,
      configVec c = v ∧ M.step c = some c' ∧ v + ruleShift M idx = configVec c' := by
  have hinc : ∀ (i : Fin m) (j : Fin r) (q' : Fin (m + 1)), M i = .inc j q' →
      (∀ l, l = Fin.last r → v l = (Pi.single (Fin.last r) (i.val : ℤ) : Fin (r + 1) → ℤ) l) ∧
      (∀ l, l ≠ Fin.last r → (Pi.single (Fin.last r) (i.val : ℤ) : Fin (r + 1) → ℤ) l ≤ v l) →
      ∃ c c' : Config m r, configVec c = v ∧ M.step c = some c' ∧
        v + (Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.val : ℤ) - i.val)) =
          configVec c' := fun i j q' hMi hv' ↦ by
    obtain ⟨reg, hcv, _⟩ := configVec_of_eq (by simpa using hv'.1 (Fin.last r) rfl) (fun a ↦ by
      simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last a)] using
        hv'.2 a.castSucc (Fin.castSucc_ne_last a))
    exact ⟨(i.castSucc, reg), _, hcv, step_castSucc_inc M hMi reg,
      hcv ▸ configVec_add_inc i j q' reg⟩
  refine Fin.addCases (fun i hv ↦ ?_) (fun i hv ↦ ?_) idx hv
  · simp only [ruleDomain, ruleFixed, ruleCorner, ruleShift, Fin.addCases_left] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_ofPred_eq, Finset.mem_singleton] at hv; exact hinc i j q' hMi hv
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      have hj0 : v j.castSucc = 0 := by
        simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)] using hv.1 j.castSucc (Or.inr rfl)
      obtain ⟨reg, hcv, hreg⟩ := configVec_of_eq (by simpa using hv.1 (Fin.last r) (Or.inl rfl))
        (fun a ↦ by
          by_cases haj : a = j
          · subst haj; omega
          · simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last a)] using hv.2 a.castSucc (by
              push Not
              exact ⟨Fin.castSucc_ne_last a, fun h ↦ haj (Fin.castSucc_injective r h)⟩))
      exact ⟨(i.castSucc, reg), (q₀, reg), hcv,
        step_castSucc_jzdec_zero M hMi (Int.ofNat.inj ((hreg j).trans hj0)),
        hcv ▸ funext fun l ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) l⟩
  · simp only [ruleDomain, ruleFixed, ruleCorner, ruleShift, Fin.addCases_right] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_ofPred_eq, Finset.mem_singleton] at hv; exact hinc i j q' hMi hv
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_ofPred_eq, Finset.mem_singleton] at hv
      have hjpos : 1 ≤ v j.castSucc := by
        simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)] using
          hv.2 j.castSucc (Fin.castSucc_ne_last j)
      obtain ⟨reg, hcv, hreg⟩ := configVec_of_eq
        (by simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm] using hv.1 (Fin.last r) rfl)
        (fun a ↦ by
          by_cases haj : a = j
          · subst haj; omega
          · simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last a),
              Pi.single_eq_of_ne (fun h ↦ haj (Fin.castSucc_injective r h))] using
              hv.2 a.castSucc (Fin.castSucc_ne_last a))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show reg j ≠ 0 by have := hreg j; omega)
      exact ⟨(i.castSucc, reg), _, hcv, step_castSucc_jzdec_pos M hMi hk,
        hcv ▸ configVec_add_jzdec_pos i j q₁ hk⟩

private lemma rule_complete {m r : ℕ} (M : Program m r) (c c' : Config m r)
    (hstep : M.step c = some c') : ∃ idx : Fin (m + m),
      configVec c ∈ ruleDomain M idx ∧ configVec c + ruleShift M idx = configVec c' := by
  rcases c with ⟨q, reg⟩
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q hstep
  cases hMi : M i with
  | inc j q' =>
    rw [step_castSucc_inc M hMi] at h; obtain rfl := Option.some.inj h
    refine ⟨Fin.castAdd m i, ?_, by
      simp only [ruleShift, Fin.addCases_left, hMi]; exact configVec_add_inc i j q' reg⟩
    simp only [ruleDomain, ruleFixed, ruleCorner, Fin.addCases_left, hMi, Set.mem_ofPred_eq,
      Finset.mem_singleton]
    exact ⟨fun l hl ↦ by subst hl; simp,
      fun l hl ↦ Fin.lastCases (fun h ↦ (h rfl).elim) (fun _ _ ↦ by simp) l hl⟩
  | jzdec j q₀ q₁ => cases hj : reg j with
    | zero =>
      rw [step_castSucc_jzdec_zero M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.castAdd m i, ?_, by
        simp only [ruleShift, Fin.addCases_left, hMi]
        exact funext fun l ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) l⟩
      simp only [ruleDomain, ruleFixed, ruleCorner, Fin.addCases_left, hMi, Set.mem_ofPred_eq,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun l hl ↦ hl.elim (fun h ↦ by subst h; simp) (fun h ↦ by subst h; simp [hj]),
        fun l hl ↦ Fin.lastCases (fun h ↦ (h (Or.inl rfl)).elim) (fun _ _ ↦ by simp) l hl⟩
    | succ k =>
      rw [step_castSucc_jzdec_pos M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.natAdd m i, ?_, by
        simp only [ruleShift, Fin.addCases_right, hMi]
        exact configVec_add_jzdec_pos i j q₁ hj⟩
      simp only [ruleDomain, ruleFixed, ruleCorner, Fin.addCases_right, hMi, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      refine ⟨fun l hl ↦ by subst hl; simp,
        fun l hl ↦ Fin.lastCases (fun h ↦ (h rfl).elim) (fun a _ ↦ ?_) l hl⟩
      by_cases haj : a = j
      · subst haj; simp [hj]
      · simp [Pi.single_eq_of_ne (fun h ↦ haj (Fin.castSucc_injective r h))]

/-- **Strong Benignness of Universally Terminating Halting Sets**: if `M : RegisterMachine.Program
m r` terminates from every configuration, then `conjSubgroup (r + 1) (haltSet M)` is strongly
benign in `HigmanBase (r + 1)`. -/
theorem isStronglyBenign_haltsAtZero {m r : ℕ} {M : Program m r} (hM : TerminatesFromAll M) :
    IsStronglyBenign (conjSubgroup (r + 1) (haltSet M)) := by
  have : Group.IsFinitelyPresented (HigmanBase (r + 1)) := isFinitelyPresented_higmanBase (r + 1)
  let haltVec : Fin (r + 1) → ℤ := configVec (Fin.last m, fun _ ↦ 0)
  let S₀ : Subgroup (HigmanBase (r + 1)) := conjSubgroup (r + 1) {haltVec}
  have hS₀_fg : Group.FG S₀ := by
    rw [show S₀ = Subgroup.zpowers (conjC (r + 1) haltVec) by
      simp [S₀, conjSubgroup_def, Subgroup.zpowers_eq_closure]]
    exact fg_zpowers _
  let A : Fin (m + m) → Subgroup (HigmanBase (r + 1)) :=
    fun i ↦ conjSubgroup (r + 1) (ruleDomain M i)
  let θ : Fin (m + m) → MulAut (HigmanBase (r + 1)) :=
    fun i ↦ translateAut (r + 1) (ruleShift M i)
  let B : Fin (m + m) → Subgroup (HigmanBase (r + 1)) := fun i ↦ (A i).map (θ i).toMonoidHom
  have hA : ∀ i, IsStronglyBenign (A i) := fun i ↦
    exists_strongBenign_box (r + 1) (ruleFixed M i) (ruleCorner M i)
  have hB_eq : ∀ i, B i = conjSubgroup (r + 1) ((· + ruleShift M i) '' ruleDomain M i) := fun i ↦
    map_translateAut_conjSubgroup (r + 1) (ruleShift M i) (ruleDomain M i)
  have hEq : conjSubgroup (r + 1) (haltSet M) = partialAutClosure S₀ A B θ := le_antisymm (by
    rw [conjSubgroup_def, Subgroup.closure_le]; rintro _ ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    refine M.haltsAtZero_least
      (S := {c | conjC (r + 1) (configVec c) ∈ partialAutClosure S₀ A B θ})
      (le_partialAutClosure ((conjC_mem_conjSubgroup_iff (r + 1) {haltVec} haltVec).mpr rfl))
      (fun c₁ c₂ hstep hc₂ ↦ ?_) c hc
    obtain ⟨idx, hdom, hshift⟩ := rule_complete M c₁ c₂ hstep
    have hback := partialAutClosure_map_inv_le idx ⟨conjC (r + 1) (configVec c₂), ⟨hc₂,
      ⟨conjC (r + 1) (configVec c₁), (conjC_mem_conjSubgroup_iff _ _ _).mpr hdom, by
        change translateAut (r + 1) (ruleShift M idx) _ = _; rw [translateAut_conjC, hshift]⟩⟩,
      rfl⟩
    change (translateAut (r + 1) (ruleShift M idx))⁻¹ _ ∈ _ at hback
    rwa [translateAut_inv_conjC, ← hshift, add_sub_cancel_right] at hback)
    (partialAutClosure_le (by
        dsimp only [S₀]; rw [conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨v, rfl, rfl⟩
        exact (conjC_mem_conjSubgroup_iff _ _ _).mpr ⟨_, M.haltsAtZero_halt, rfl⟩)
      (fun idx ↦ by
        rw [← conjSubgroup_inter, map_translateAut_conjSubgroup, conjSubgroup_def,
          Subgroup.closure_le]
        rintro _ ⟨_, ⟨v, ⟨hvH, hvD⟩, rfl⟩, rfl⟩
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound M idx v hvD
        change conjC (r + 1) (v + ruleShift M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, hvshift, configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mp
          ((configVec_mem_haltSet_iff M c).mp (hcv.symm ▸ hvH)))
      (fun idx ↦ by
        rw [hB_eq, ← conjSubgroup_inter]
        change (conjSubgroup (r + 1) _).map
          (translateAut (r + 1) (ruleShift M idx))⁻¹.toMonoidHom ≤ _
        rw [map_translateAut_inv_conjSubgroup, conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, ⟨hwH, ⟨v, hvD, hvEq⟩⟩, rfl⟩, rfl⟩
        change v + ruleShift M idx = w at hvEq
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound M idx v hvD
        change conjC (r + 1) (w - ruleShift M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, ← hvEq, add_sub_cancel_right, ← hcv,
          configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mpr
          ((configVec_mem_haltSet_iff M c').mp (by rw [← hvshift, hvEq]; exact hwH))))
  have hH_comp : ComputablePred (· ∈ haltSet M) := hM.computablePred_haltsAtZero_intSnoc
  have hD_comp : ∀ i, ComputablePred (· ∈ ruleDomain M i) := fun i ↦
    computablePred_shiftedBox (r + 1) (ruleFixed M i) (ruleCorner M i)
  have hBD_comp : ∀ i, ComputablePred (· ∈ (· + ruleShift M i) '' ruleDomain M i) := fun i ↦
    (computablePred_shiftedBox (r + 1) (ruleFixed M i) (ruleCorner M i + ruleShift M i)).of_eq
      fun v ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨v - ruleShift M i, ⟨fun l hl ↦ by simp [h1 l hl], fun l hl ↦ by
          have := h2 l hl; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega⟩,
        sub_add_cancel _ _⟩, fun ⟨u, ⟨h1, h2⟩, huv⟩ ↦ huv ▸ ⟨fun l hl ↦ by simp [h1 l hl],
          fun l hl ↦ by have := h2 l hl; simp only [Pi.add_apply]; omega⟩⟩
  rw [hEq]
  exact isStronglyBenign_partialAutClosure (hasSolvableWordProblem_higmanBase (r + 1)) A B θ hA
    (fun i ↦ (hA i).of_mulEquiv (θ i)) (fun _ ↦ rfl)
    (hEq ▸ hasDecidableMem_conjSubgroup (r + 1) hH_comp)
    (fun i ↦ hEq ▸ hasDecidableMem_mul_conjSubgroup (r + 1) hH_comp (hD_comp i))
    (fun i ↦ by
      rw [← hEq, hB_eq]
      exact hasDecidableMem_mul_conjSubgroup (r + 1) hH_comp (hBD_comp i))

private lemma primrec_snoc_zero (k : ℕ) :
    Primrec fun v : Fin k → ℤ ↦ Fin.snoc (α := fun _ ↦ ℤ) v 0 :=
  Primrec.fin_curry.mpr <| Primrec₂.swap <| Primrec.fin_curry₁.2 fun i ↦ Fin.lastCases
    ((Primrec.const (0 : ℤ)).of_eq fun _ ↦ by simp)
    (fun j ↦ (primrec_fin_eval j).of_eq fun _ ↦ by simp) i

private lemma conjSubgroup_comap_inclSnoc (k : ℕ) (X : Set (Fin (k + 1) → ℤ)) :
    (conjSubgroup (k + 1) X).comap (inclSnoc k) =
      conjSubgroup k {v : Fin k → ℤ | Fin.snoc (α := fun _ ↦ ℤ) v 0 ∈ X} :=
  HigmanEmbedding.conjSubgroup_comap_inclSnoc k X

private def padZero : ∀ k : ℕ, (Fin 1 → ℤ) → (Fin (k + 1) → ℤ)
  | 0, v => v | k + 1, v => Fin.snoc (padZero k v) 0

private lemma padZero_zero (v : Fin 1 → ℤ) : ∀ k : ℕ, padZero k v 0 = v 0
  | 0 => rfl
  | k + 1 => by
    change Fin.snoc (α := fun _ ↦ ℤ) (padZero k v) 0 (0 : Fin (k + 1)).castSucc = v 0
    rw [Fin.snoc_castSucc]; exact padZero_zero v k

private lemma padZero_ne_zero (v : Fin 1 → ℤ) :
    ∀ (k : ℕ) (i : Fin (k + 1)), i ≠ 0 → padZero k v i = 0
  | 0, i, hi => (hi (Fin.ext (by omega))).elim
  | k + 1, i, hi => Fin.lastCases (by simp [padZero]) (fun j hj ↦ by
      simp only [padZero, Fin.snoc_castSucc]
      exact padZero_ne_zero v k j (fun h0 ↦ hj (by rw [h0]; rfl))) i hi

private lemma isStronglyBenign_of_padZero :
    ∀ (k : ℕ) (X : Set (Fin (k + 1) → ℤ)), ComputablePred (· ∈ X) →
      IsStronglyBenign (conjSubgroup (k + 1) X) →
      IsStronglyBenign (conjSubgroup 1 {v | padZero k v ∈ X})
  | 0, _, _, hX => hX
  | k + 1, X, hX_comp, hX =>
    have : Group.FG (HigmanBase (k + 1)) := (hasSolvableWordProblem_higmanBase (k + 1)).fg
    isStronglyBenign_of_padZero k {v | Fin.snoc (α := fun _ ↦ ℤ) v 0 ∈ X}
      (computablePred_comap (primrec_snoc_zero (k + 1)).to_comp hX_comp fun _ ↦ Iff.rfl)
      (by rw [← conjSubgroup_comap_inclSnoc (k + 1) X]
          exact hX.comap_of_injective (inclSnoc_injective (k + 1))
            (hasDecidableMem_inclSnoc_range (k + 1))
            (hasDecidableMem_inclSnoc_range_mul_conjSubgroup (k + 1) hX_comp))

/-- Every computable predicate `P : ℕ → Prop` yields a strongly benign subgroup
`conjSubgroup 1 {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n}` of `HigmanBase 1`. -/
theorem isStronglyBenign_of_computablePred_nat {P : ℕ → Prop} (hP : ComputablePred P) :
    IsStronglyBenign (conjSubgroup 1 {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = (n : ℤ) ∧ P n}) := by
  obtain ⟨m, r, M, hTerm, _, hMP⟩ := ComputablePred.exists_total_registerMachine hP
  have hlast_ne : Fin.last (r + 1) ≠ 0 := (Fin.last_pos (n := r)).ne'
  have hEq : {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = (n : ℤ) ∧ P n} =
      {v : Fin 1 → ℤ | padZero (r + 1) v ∈ haltSet M} := by
    ext v; simp only [Set.mem_ofPred_eq, mem_haltSet_iff]; constructor
    · rintro ⟨n, hv0, hPn⟩
      refine ⟨(0, Fin.cons n (fun _ ↦ 0)), (hMP n).mp hPn, funext fun i ↦ ?_⟩
      refine Fin.lastCases
        (by rw [configVec_last, padZero_ne_zero v (r + 1) _ hlast_ne]; rfl) (fun j ↦ ?_) i
      refine Fin.cases
        (by
          rw [configVec_castSucc]
          dsimp only
          rw [Fin.cons_zero, ← hv0]
          exact (padZero_zero v (r + 1)).symm)
        (fun l ↦ by
          rw [configVec_castSucc]
          dsimp only
          rw [Fin.cons_succ, padZero_ne_zero v (r + 1) l.succ.castSucc
            (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)]
          rfl) j
    · rintro ⟨⟨q, reg⟩, hhalt, hcv⟩
      have hq : q = 0 := Fin.ext <| Int.ofNat.inj <| by
        have := congrFun hcv (Fin.last (r + 1))
        rwa [configVec_last, padZero_ne_zero v (r + 1) _ hlast_ne] at this
      have hreg : reg = Fin.cons (reg 0) (fun _ ↦ 0) := funext fun j ↦
        Fin.cases (by simp) (fun l ↦ Int.ofNat.inj <| by
          have hl := congrFun hcv l.succ.castSucc
          rwa [configVec_castSucc, padZero_ne_zero v (r + 1) l.succ.castSucc
            (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)] at hl) j
      have hv0 : v 0 = (reg 0 : ℤ) := by
        have h0 := congrFun hcv (0 : Fin (r + 1)).castSucc
        rw [configVec_castSucc,
          show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) from rfl,
          padZero_zero] at h0
        exact h0.symm
      exact ⟨reg 0, hv0, (hMP (reg 0)).mpr (by rwa [hq, hreg] at hhalt)⟩
  rw [hEq]
  exact isStronglyBenign_of_padZero (r + 1) (haltSet M)
    hTerm.computablePred_haltsAtZero_intSnoc (isStronglyBenign_haltsAtZero hTerm)

end HaltingStrongBenign

end PaperLib.ClaphamEmbedding

end

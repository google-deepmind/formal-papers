module

public import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization

import Mathlib.Data.Fintype.EquivFin
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Letterization Converses for Causal-State Channels

Prefix factorization and single-letterization converses for arbitrary operational causal-state
block codes under slotwise input constraints, establishing the Kim--Sutivong--Cover amplification
converse (`exists_timeShared_causalAmp_of_blockCode`) and the Merhav--Shamai masking converse
(`exists_timeShared_causalMask_of_blockCode`).

## Main declarations

- `InformationTheory.exists_timeShared_causalAmp_of_blockCode`
- `InformationTheory.exists_timeShared_causalMask_of_blockCode`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma tsum_fintype_uncond {α β : Type*} [Fintype α] [AddCommMonoid β]
    [TopologicalSpace β] (f : α → β) : (∑' a, f a) = ∑ a : α, f a :=
  tsum_fintype (L := SummationFilter.unconditional α) f


private lemma entropyRVBits_pi_const {α : Type*} [Fintype α] (n : ℕ) (p : PMF α) :
    entropyRVBits (PMF.pi fun _ : Fin n ↦ p) id = (n : ℝ) * entropyRVBits p id := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id, PMF.map_id, pmfShannonEntropyReal_def,
    show (∑ x : Fin n → α, Real.negMulLog ((PMF.pi fun _ : Fin n ↦ p) x).toReal) =
      Real.log 2 * pmfEntropyBase 2 (PMF.pi fun _ : Fin n ↦ p) by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2.ne'],
    pmfEntropyBase_pi 2 (fun _ : Fin n ↦ p), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pmfEntropyBase_def, Nat.cast_ofNat,
    pmfShannonEntropyReal_def]
  field_simp [hlog2.ne']


private lemma entropyRVBits_eq_of_map {Ω₁ Ω₂ α : Type*} [Fintype α]
    {Q : PMF Ω₁} {P : PMF Ω₂} {f : Ω₁ → α} {g : Ω₂ → α} (h : Q.map f = P.map g) :
    entropyRVBits Q f = entropyRVBits P g := by
  rw [entropyRVBits_def, h, ← entropyRVBits_def]

private lemma condEntropyRVBits_eq_of_map {Ω₁ Ω₂ α β : Type*} [Fintype α] [Fintype β]
    {Q : PMF Ω₁} {P : PMF Ω₂} {fA : Ω₁ → α} {fB : Ω₁ → β} {gA : Ω₂ → α} {gB : Ω₂ → β}
    (h : Q.map (fun ω ↦ (fA ω, fB ω)) = P.map (fun ω ↦ (gA ω, gB ω))) :
    condEntropyRVBits Q fA fB = condEntropyRVBits P gA gB := by
  rw [condEntropyRVBits_def, h, ← condEntropyRVBits_def]

private lemma sum_mul_log_div_eq_mul_entropy {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (q : ι → ℝ) :
    (∑ i : ι, (c * q i) * Real.log (c / (c * q i))) = c * ∑ i : ι, Real.negMulLog (q i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · rw [div_mul_eq_div_div, div_self hc.ne', one_div, Real.log_inv, Real.negMulLog]; ring

private lemma pmf_bind_map_apply {α β : Type*} (q : PMF β) (W : β → PMF α) (a : α) (b : β) :
    (q.bind fun b' ↦ (W b').map fun a' ↦ (a', b')) (a, b) = q b * W b a := by
  classical
  rw [PMF.bind_apply, tsum_eq_single b]
  · rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [ha'.symm]
  · intro b' hb'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun a' ↦ by simp [hb'.symm], mul_zero]

private lemma pmf_bind_map_fst_apply {α β : Type*} (q : PMF α) (W : α → PMF β)
    (a : α) (b : β) :
    (q.bind fun a' ↦ (W a').map fun b' ↦ (a', b')) (a, b) = q a * W a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b' ↦ by simp [ha'.symm], mul_zero]


private lemma pmf_bind_map_snd {α β : Type*} (q : PMF β) (W : β → PMF α) :
    (q.bind fun b ↦ (W b).map fun a ↦ (a, b)).map Prod.snd = q := by
  rw [PMF.map_bind]
  have h : (fun b : β ↦ ((W b).map fun a ↦ (a, b)).map Prod.snd) = PMF.pure := funext fun b ↦ by
    rw [PMF.map_comp, show Prod.snd ∘ (fun a : α ↦ (a, b)) = Function.const α b from rfl,
      PMF.map_const]
  rw [h, PMF.bind_pure]


private lemma pmfCondEntropyReal_bind_map {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF β) (W : β → PMF α) :
    pmfCondEntropyReal (q.bind fun b ↦ (W b).map fun a ↦ (a, b)) =
      ∑ b : β, (q b).toReal * pmfShannonEntropyReal (W b) := by
  rw [pmfCondEntropyReal_def, pmf_bind_map_snd]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [pmf_bind_map_apply, ENNReal.toReal_mul]
  by_cases hb : (q b).toReal = 0
  · simp [hb]
  · have hb_pos : 0 < (q b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    rw [sum_mul_log_div_eq_mul_entropy hb_pos (fun a ↦ (W b a).toReal), pmfShannonEntropyReal_def]


/-! ### 3. Causal Block-Code Prefix Factorization and Single-Letterization -/

section SingleLetterization

private lemma condMutualInfoRVBits_unit_eq_sub {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) :
    condMutualInfoRVBits P A B (fun _ ↦ ()) =
      entropyRVBits P A - condEntropyRVBits P A B := by
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right]
  exact congrArg (entropyRVBits P A - ·)
    (condEntropyRVBits_equiv_right P (Equiv.prodPUnit β) A
      (fun ω ↦ (B ω, ())) B (fun _ ↦ rfl))

private lemma condMutualInfoRVBits_unit_eq_sub_comm {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) :
    condMutualInfoRVBits P A B (fun _ ↦ ()) =
      entropyRVBits P B - condEntropyRVBits P B A := by
  rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_unit_eq_sub]

private lemma causalStateJointPMF_map_s_u {S U X Y : Type*}
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.1, w.2.1)) =
      pS.bind fun s ↦ pU.map fun u ↦ (s, u) := by
  rw [causalStateJointPMF_def, PMF.map_bind]; congr 1; funext s
  rw [PMF.map_bind]; congr 1; funext u
  have hk : (fun x : X ↦ ((pY x s).map fun y ↦ (s, u, x, y)).map (fun w ↦ (w.1, w.2.1))) =
      fun _ ↦ PMF.pure (s, u) := funext fun x ↦ by
    rw [PMF.map_comp,
      show (fun w : S × U × X × Y ↦ (w.1, w.2.1)) ∘ (fun y ↦ (s, u, x, y)) =
        Function.const Y (s, u) from rfl, PMF.map_const]
  rw [PMF.map_bind, hk, PMF.bind_const]; rfl

private lemma blockStateOutputPMF_cmi {S X Y : Type*} [Fintype S] [Fintype Y] {n M K : ℕ}
    (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K) :
    condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) =
      condMutualInfoRVBits (C.blockFullPMF pS pY hM)
        (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by
  rw [CausalStateBlockCode.blockStateOutputPMF_def]
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma causal_slot_msg_eq {Ω S U X Y : Type*} [Fintype U] [Fintype Y]
    {P : PMF Ω} {pS : PMF S} {pU : PMF U} {pX : U → S → PMF X} {pY : X → S → PMF Y}
    {Yt : Ω → Y} {Ut : Ω → U}
    (hslot : P.map (fun z ↦ (Yt z, Ut z)) =
      (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.2.2.2, w.2.1))) :
    causalMessageMutualInfoBits pS pU pX pY =
      entropyRVBits P Yt - condEntropyRVBits P Yt Ut := by
  have h1 : (causalStateJointPMF pS pU pX pY).map (fun w ↦ w.2.2.2) = P.map Yt := by
    rw [show (fun w : S × U × X × Y ↦ w.2.2.2) =
      Prod.fst ∘ (fun w : S × U × X × Y ↦ (w.2.2.2, w.2.1)) from rfl,
      ← PMF.map_comp, ← hslot, PMF.map_comp]; rfl
  rw [causalMessageMutualInfoBits_def, condMutualInfoRVBits_unit_eq_sub_comm,
    entropyRVBits_eq_of_map h1, condEntropyRVBits_eq_of_map hslot.symm]

private lemma causal_slot_cond_eq {Ω S U X Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    {P : PMF Ω} {pS : PMF S} {pU : PMF U} {pX : U → S → PMF X} {pY : X → S → PMF Y}
    {St : Ω → S} {Ut : Ω → U} {Yt : Ω → Y}
    (hslot : P.map (fun z ↦ (St z, Ut z, Yt z)) =
      (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.1, w.2.1, w.2.2.2))) :
    causalCondStateMutualInfoBits pS pU pX pY = condMutualInfoRVBits P St Yt Ut := by
  have h1 : (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.1, w.2.1)) =
      P.map (fun z ↦ (St z, Ut z)) := by
    rw [show (fun w : S × U × X × Y ↦ (w.1, w.2.1)) =
      (fun q : S × U × Y ↦ (q.1, q.2.1)) ∘ (fun w ↦ (w.1, w.2.1, w.2.2.2)) from rfl,
      ← PMF.map_comp, ← hslot, PMF.map_comp]; rfl
  have h2 : (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.2.2.2, w.2.1)) =
      P.map (fun z ↦ (Yt z, Ut z)) := by
    rw [show (fun w : S × U × X × Y ↦ (w.2.2.2, w.2.1)) =
      (fun q : S × U × Y ↦ (q.2.2, q.2.1)) ∘ (fun w ↦ (w.1, w.2.1, w.2.2.2)) from rfl,
      ← PMF.map_comp, ← hslot, PMF.map_comp]; rfl
  have h3 : (causalStateJointPMF pS pU pX pY).map (fun w ↦ ((w.1, w.2.2.2), w.2.1)) =
      P.map (fun z ↦ ((St z, Yt z), Ut z)) := by
    rw [show (fun w : S × U × X × Y ↦ ((w.1, w.2.2.2), w.2.1)) =
      (fun q : S × U × Y ↦ ((q.1, q.2.2), q.2.1)) ∘ (fun w ↦ (w.1, w.2.1, w.2.2.2)) from rfl,
      ← PMF.map_comp, ← hslot, PMF.map_comp]; rfl
  rw [causalCondStateMutualInfoBits_def, condMutualInfoRVBits_def,
    condEntropyRVBits_eq_of_map h1, condEntropyRVBits_eq_of_map h2,
    condEntropyRVBits_eq_of_map h3, ← condMutualInfoRVBits_def]

private def prefixFin {α : Type*} {n : ℕ} (r : ℕ) (hr : r ≤ n) (x : Fin n → α) : Fin r → α :=
  fun j ↦ x ⟨j.val, j.isLt.trans_le hr⟩

private lemma snoc_prefixFin_eq_statePrefix {S : Type*} {n : ℕ} (t : Fin n) (s : Fin n → S) :
    Fin.snoc (prefixFin t.val t.isLt.le s) (s t) = statePrefix t s := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
    simp [Fin.snoc_last, Fin.snoc_castSucc, statePrefix_def, prefixFin]

private lemma map_pi_eval {n : ℕ} {α : Fin n → Type*} (P : ∀ j, PMF (α j)) (t : Fin n) :
    (PMF.pi P).map (fun y ↦ y t) = P t := by
  classical
  let e : Fin 1 → Fin n := fun _ ↦ t
  let eq1 : (Fin 1 → α t) ≃ α t :=
    { toFun := fun w ↦ w 0, invFun := fun x _ ↦ x,
      left_inv := fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim _ _),
      right_inv := fun _ ↦ rfl }
  rw [show (fun y : ∀ j, α j ↦ y t) = eq1 ∘ (fun y (i : Fin 1) ↦ y (e i)) from rfl,
    ← PMF.map_comp, PMF.map_pi_comp_injective P (fun i j _ ↦ Subsingleton.elim i j)]
  ext x
  rw [PMF.map_apply, tsum_eq_single (eq1.symm x)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply, Fin.prod_univ_one]; rfl
  · intro w hw; split_ifs with h
    · exact absurd (eq1.eq_symm_apply.mpr h.symm) hw
    · rfl

private lemma map_pi_prefix_eval {n : ℕ} {α : Type*} (P : Fin n → PMF α) (t : Fin n) :
    (PMF.pi P).map (fun y ↦ (prefixFin t.val t.isLt.le y, y t)) =
      (PMF.pi (fun j : Fin t.val ↦ P ⟨j.val, j.isLt.trans t.isLt⟩)).bind fun yp ↦
        (P t).map fun yt ↦ (yp, yt) := by
  classical
  let e : Fin t.val ⊕ Unit → Fin n := Sum.elim (fun j ↦ ⟨j.val, j.isLt.trans t.isLt⟩) (fun _ ↦ t)
  have he : Function.Injective e := by
    intro a b hab
    rcases a with j₁ | ⟨⟨⟩⟩ <;> rcases b with j₂ | ⟨⟨⟩⟩
    · exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab))
    · exact absurd (congrArg (Fin.val : Fin n → ℕ) hab) (Nat.ne_of_lt j₁.isLt)
    · exact absurd (congrArg (Fin.val : Fin n → ℕ) hab).symm (Nat.ne_of_lt j₂.isLt)
    · rfl
  let eqv : (Fin t.val ⊕ Unit → α) ≃ (Fin t.val → α) × α :=
    { toFun := fun w ↦ (fun j ↦ w (Sum.inl j), w (Sum.inr ())),
      invFun := fun p ↦ Sum.elim p.1 (fun _ ↦ p.2),
      left_inv := fun w ↦ funext fun x ↦ by rcases x with j | ⟨⟨⟩⟩ <;> rfl,
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [show (fun y : Fin n → α ↦ (prefixFin t.val t.isLt.le y, y t)) =
      eqv ∘ (fun y (i : Fin t.val ⊕ Unit) ↦ y (e i)) from rfl,
    ← PMF.map_comp, PMF.map_pi_comp_injective P he]
  ext ⟨yp, yt⟩
  rw [PMF.map_apply, tsum_eq_single (eqv.symm (yp, yt))]
  · rw [PMF.pi_apply, Fintype.prod_sum_type,
      show (∏ x : Unit, P (e (Sum.inr x)) (eqv.symm (yp, yt) (Sum.inr x))) = P t yt from
        Fintype.prod_unique _,
      PMF.bind_apply, tsum_eq_single yp]
    · rw [PMF.map_apply, tsum_eq_single yt]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply, eqv, e]; rfl
      · intro yt' hyt'; split_ifs with h
        · exact absurd (congrArg Prod.snd h).symm hyt'
        · rfl
    · intro yp' hyp'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun yt' ↦ by
        split_ifs with h
        · exact absurd (congrArg Prod.fst h).symm hyp'
        · rfl, mul_zero]
  · intro w hw; split_ifs with h
    · exact absurd (eqv.eq_symm_apply.mpr h.symm) hw
    · rfl

private def prefixSY {S Y : Type*} {n M K : ℕ} (r : ℕ) (hr : r ≤ n)
    (z : Fin M × Fin K × (Fin n → S) × (Fin n → Y)) :
    Fin M × Fin K × (Fin r → S) × (Fin r → Y) :=
  (z.1, z.2.1, prefixFin r hr z.2.2.1, prefixFin r hr z.2.2.2)

private lemma map_blockFullPMF_step_eq {S X Y : Type*} {n M K : ℕ}
    (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) (t : Fin n) :
    (C.blockFullPMF pS pY hM).map (fun z ↦ (prefixSY t.val t.isLt.le z, z.2.2.1 t, z.2.2.2 t)) =
      ((C.blockFullPMF pS pY hM).map (prefixSY t.val t.isLt.le)).bind fun q ↦
        pS.bind fun st ↦ (pY (C.encoder t q.1 q.2.1 (Fin.snoc q.2.2.1 st)) st).map fun yt ↦
          (q, st, yt) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let P := C.blockFullPMF pS pY hM
  let prefixLaw : PMF (Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y)) :=
    (PMF.uniformFintype (Fin M)).bind fun m ↦ C.pK.bind fun k ↦
      (PMF.pi fun _ : Fin t.val ↦ pS).bind fun sp ↦
        (PMF.pi fun j : Fin t.val ↦ pY (C.encoder ⟨j.val, j.isLt.trans t.isLt⟩ m k
          (fun l : Fin (j.val + 1) ↦ sp ⟨l.val, Nat.lt_of_lt_of_le l.isLt j.isLt⟩)) (sp j)).map
            fun yp ↦ (m, k, sp, yp)
  have hstep : P.map (fun z ↦ (prefixSY t.val t.isLt.le z, z.2.2.1 t, z.2.2.2 t)) =
      prefixLaw.bind fun q ↦ pS.bind fun st ↦
        (pY (C.encoder t q.1 q.2.1 (Fin.snoc q.2.2.1 st)) st).map fun yt ↦ (q, st, yt) := by
    simp only [P, prefixLaw, CausalStateBlockCode.blockFullPMF_def, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    congr 1; funext m; congr 1; funext k
    have hs : (fun s : Fin n → S ↦
        ((PMF.pi fun j : Fin n ↦ pY (C.encoder j m k (statePrefix j s)) (s j)).map
          fun y ↦ (m, k, s, y)).map
          (fun z ↦ (prefixSY t.val t.isLt.le z, z.snd.snd.fst t, z.snd.snd.snd t))) =
        (fun p : (Fin t.val → S) × S ↦
          (PMF.pi fun j : Fin t.val ↦ pY (C.encoder ⟨j.val, j.isLt.trans t.isLt⟩ m k
            (fun l : Fin (j.val + 1) ↦ p.fst ⟨l.val, Nat.lt_of_lt_of_le l.isLt j.isLt⟩))
            (p.fst j)).bind fun yp ↦
            (pY (C.encoder t m k (Fin.snoc p.fst p.snd)) p.snd).map fun yt ↦
              ((m, k, p.fst, yp), p.snd, yt)) ∘
          (fun s ↦ (prefixFin t.val t.isLt.le s, s t)) := funext fun s ↦ by
      rw [PMF.map_comp,
        show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦
            (prefixSY t.val t.isLt.le z, z.snd.snd.fst t, z.snd.snd.snd t)) ∘
            (fun y ↦ (m, k, s, y)) =
            (fun q : (Fin t.val → Y) × Y ↦
              ((m, k, prefixFin t.val t.isLt.le s, q.fst), s t, q.snd)) ∘
              (fun y ↦ (prefixFin t.val t.isLt.le y, y t)) from rfl,
        ← PMF.map_comp, map_pi_prefix_eval, PMF.map_bind, ← snoc_prefixFin_eq_statePrefix t s]
      dsimp only [Function.comp_apply]
      have hpref : (fun j : Fin t.val ↦ pY (C.encoder ⟨j.val, j.isLt.trans t.isLt⟩ m k
          (statePrefix ⟨j.val, j.isLt.trans t.isLt⟩ s)) (s ⟨j.val, j.isLt.trans t.isLt⟩)) =
          fun j : Fin t.val ↦ pY (C.encoder ⟨j.val, j.isLt.trans t.isLt⟩ m k
            (fun l : Fin (j.val + 1) ↦
              (prefixFin t.val t.isLt.le s) ⟨l.val, Nat.lt_of_lt_of_le l.isLt j.isLt⟩))
            (prefixFin t.val t.isLt.le s j) := funext fun j ↦ by
        simp only [statePrefix_def, prefixFin]
      rw [hpref]; congr 1; funext yp; rw [PMF.map_comp]; rfl
    rw [hs, ← PMF.bind_map, map_pi_prefix_eval]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext sp; exact PMF.bind_comm _ _ _
  have hpref : P.map (prefixSY t.val t.isLt.le) = prefixLaw := by
    rw [show prefixSY t.val t.isLt.le =
        Prod.fst ∘ (fun z ↦ (prefixSY t.val t.isLt.le z, z.2.2.1 t, z.2.2.2 t)) from rfl,
      ← PMF.map_comp, hstep, PMF.map_bind]
    have hq : (fun q : Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y) ↦
        (pS.bind fun st ↦ (pY (C.encoder t q.1 q.2.1 (Fin.snoc q.2.2.1 st)) st).map fun yt ↦
          (q, st, yt)).map Prod.fst) = PMF.pure := funext fun q ↦ by
      rw [PMF.map_bind]
      have hst : (fun st : S ↦
          ((pY (C.encoder t q.1 q.2.1 (Fin.snoc q.2.2.1 st)) st).map fun yt ↦ (q, st, yt)).map
            Prod.fst) = fun _ ↦ PMF.pure q := funext fun st ↦ by
        rw [PMF.map_comp,
          show Prod.fst ∘ (fun yt : Y ↦ (q, st, yt)) = Function.const Y q from rfl,
          PMF.map_const]
      rw [hst, PMF.bind_const]
    rw [hq, PMF.bind_pure]
  rw [hstep, hpref]

private lemma condEntropyRVBits_comp_eq_of_channel {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (A : Ω → α) (B : Ω → β) (g : β → γ) (W : γ → PMF α)
    (hB : P.map (fun ω ↦ (A ω, B ω)) =
      (P.map B).bind fun b ↦ (W (g b)).map fun a ↦ (a, b)) :
    condEntropyRVBits P A (g ∘ B) = condEntropyRVBits P A B := by
  classical
  have hC : P.map (fun ω ↦ (A ω, g (B ω))) =
      (P.map (g ∘ B)).bind fun c ↦ (W c).map fun a ↦ (a, c) := by
    rw [show (fun ω ↦ (A ω, g (B ω))) = Prod.map id g ∘ (fun ω ↦ (A ω, B ω)) from rfl,
      ← PMF.map_comp, hB, PMF.map_bind]
    have hbind : (fun b : β ↦ ((W (g b)).map fun a ↦ (a, b)).map (Prod.map id g)) =
        (fun c : γ ↦ (W c).map fun a ↦ (a, c)) ∘ g := funext fun b ↦ by
      rw [PMF.map_comp]; rfl
    rw [hbind, ← PMF.bind_map, PMF.map_comp]
  rw [condEntropyRVBits_def,
    show (fun ω ↦ (A ω, (g ∘ B) ω)) = fun ω ↦ (A ω, g (B ω)) from rfl,
    hC, pmfCondEntropyReal_bind_map, condEntropyRVBits_def, hB, pmfCondEntropyReal_bind_map]
  congr 1
  have hmap : ∀ c : γ, ((P.map (g ∘ B)) c).toReal =
      ∑ b : β, if c = g b then ((P.map B) b).toReal else 0 := fun c ↦ by
    rw [← PMF.map_comp, PMF.map_apply, tsum_fintype_uncond,
      ENNReal.toReal_sum (fun b _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (g b)]
  · simp
  · intro c _ hc; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma blockCode_msg_rate_le_sum_slots
    {S X Y : Type*} [Fintype Y] {n M K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (pY : X → S → PMF Y) (C : CausalStateBlockCode S X Y n M K)
    {U_t : Fin n → Type*} [∀ t, Fintype (U_t t)]
    (proj : ∀ t : Fin n, Fin M × Fin K × (Fin n → S) × (Fin n → Y) → U_t t)
    (pU_t : ∀ t, PMF (U_t t)) (pX_t : ∀ t, U_t t → S → PMF X)
    (qT : PMF (Fin n)) (hqT : ∀ t : Fin n, (qT t).toReal = (n : ℝ)⁻¹)
    (hslot : ∀ t : Fin n,
      causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY =
        entropyRVBits (C.blockFullPMF pS pY hM) (fun z ↦ z.2.2.2 t) -
          condEntropyRVBits (C.blockFullPMF pS pY hM) (fun z ↦ z.2.2.2 t) (proj t))
    (hcond : ∀ t : Fin n,
      condEntropyRVBits (C.blockFullPMF pS pY hM) (fun z ↦ z.2.2.2 t) (proj t) ≤
        condEntropyRVBits (C.blockFullPMF pS pY hM) (fun z ↦ z.2.2.2 t)
          (fun z ↦ (z.1, fun j : Fin t.val ↦ z.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩))) :
    (1 - C.blockAvgError pS pY hM) * Real.logb 2 M / (n : ℝ) ≤
      causalMessageMutualInfoBits pS (qT.bind fun t ↦ (pU_t t).map (Sigma.mk t))
          (fun u s ↦ pX_t u.1 u.2 s) pY +
        1 / (n : ℝ) := by
  let P := C.blockFullPMF pS pY hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmsg_sum : condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
      ∑ t : Fin n, causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY := by
    rw [condMutualInfoRVBits_unit_eq_sub_comm,
      entropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.2 t),
      condEntropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.2 t) Prod.fst,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h1 := condEntropyRVBits_le_entropyRVBits P (fun z ↦ z.2.2.2 t)
      (fun ω (j : Fin t.val) ↦ ω.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩)
    linarith [hslot t, hcond t]
  have hfano := C.one_sub_blockAvgError_mul_logb_le pS pY hM
  have hts := sum_mul_causalMessageMutualInfoBits_le_sigma pS qT pU_t pX_t pY
  simp_rw [hqT, ← Finset.mul_sum] at hts
  have hdiv : (1 - C.blockAvgError pS pY hM) * Real.logb 2 M / (n : ℝ) ≤
      (∑ t : Fin n, causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY) / (n : ℝ) +
        1 / (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  linarith [div_eq_inv_mul (∑ t : Fin n, causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY)
    (n : ℝ)]

private lemma causalAmp_slot_joint {S X Y : Type*}
    {n M K : ℕ} (hM : 0 < M) (pS : PMF S) (pY : X → S → PMF Y)
    (C : CausalStateBlockCode S X Y n M K) (t : Fin n) :
    (C.blockFullPMF pS pY hM).map (fun z ↦
        (z.2.2.1 t, (z.1, z.2.1, prefixFin t.val t.isLt.le z.2.2.1),
          C.encoder t z.1 z.2.1 (statePrefix t z.2.2.1), z.2.2.2 t)) =
      causalStateJointPMF pS
        ((@PMF.uniformFintype (Fin M) _ (Fin.pos_iff_nonempty.mp hM)).bind fun m ↦
          C.pK.bind fun k ↦ (PMF.pi fun _ : Fin t.val ↦ pS).map fun sp ↦ (m, k, sp))
        (fun u s ↦ PMF.pure (C.encoder t u.1 u.2.1 (Fin.snoc u.2.2 s))) pY := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  simp only [CausalStateBlockCode.blockFullPMF_def, causalStateJointPMF_def, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_comm pS]; congr 1; funext m; rw [PMF.bind_comm pS]; congr 1; funext k
  have hs : (fun s : Fin n → S ↦
      ((PMF.pi fun j : Fin n ↦ pY (C.encoder j m k (statePrefix j s)) (s j)).map
        fun y ↦ (m, k, s, y)).map
        (fun z ↦ (z.snd.snd.fst t, (z.fst, z.snd.fst, prefixFin t.val t.isLt.le z.snd.snd.fst),
          C.encoder t z.fst z.snd.fst (statePrefix t z.snd.snd.fst), z.snd.snd.snd t))) =
      (fun p : (Fin t.val → S) × S ↦
        (pY (C.encoder t m k (Fin.snoc p.fst p.snd)) p.snd).map fun yt ↦
          (p.snd, (m, k, p.fst), C.encoder t m k (Fin.snoc p.fst p.snd), yt)) ∘
        (fun s ↦ (prefixFin t.val t.isLt.le s, s t)) := funext fun s ↦ by
    rw [PMF.map_comp,
      show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦
          (z.snd.snd.fst t, (z.fst, z.snd.fst, prefixFin t.val t.isLt.le z.snd.snd.fst),
            C.encoder t z.fst z.snd.fst (statePrefix t z.snd.snd.fst), z.snd.snd.snd t)) ∘
          (fun y ↦ (m, k, s, y)) =
          (fun yt ↦ (s t, (m, k, prefixFin t.val t.isLt.le s),
            C.encoder t m k (statePrefix t s), yt)) ∘ (fun y ↦ y t) from rfl,
      ← PMF.map_comp, map_pi_eval, ← snoc_prefixFin_eq_statePrefix t s]; rfl
  rw [hs, ← PMF.bind_map, map_pi_prefix_eval]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]

/-- Single-letterization converse for **causal-state amplification** (Kim--Sutivong--Cover, 2008):
every operational `(n, M, K)` causal-state block code (`0 < n`, `0 < M`) satisfying a slotwise
input constraint `P_in : S → X → Prop` induces a finite auxiliary type `U`, distribution `pU`, and
deterministic causal encoder `pX` respecting `P_in` such that
$(1 - P_e(\mathcal{C})) \frac{\log_2 M}{n} \le I_2(U; Y) + \frac{1}{n}$ and
$(1 - P_e(\mathcal{C})) \frac{\log_2 M}{n} + \Delta(\mathcal{C}) \le I_2(X, S; Y) + \frac{1}{n}$.
-/
theorem exists_timeShared_causalAmp_of_blockCode
    {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    {n M K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (pY : X → S → PMF Y) (C : CausalStateBlockCode S X Y n M K)
    (P_in : S → X → Prop)
    (hP : ∀ t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) (C.encoder t m k h)) :
    ∃ (U : Type _) (_ : Fintype U) (pU : PMF U) (pX : U → S → PMF X),
      (C.IsDeterministic → IsDetCausalEncoder pX) ∧
      (∀ u s x, pX u s x ≠ 0 → P_in s x) ∧
      (1 - C.blockAvgError pS pY hM) * Real.logb 2 M / (n : ℝ) ≤
        causalMessageMutualInfoBits pS pU pX pY + 1 / (n : ℝ) ∧
      (1 - C.blockAvgError pS pY hM) * Real.logb 2 M / (n : ℝ) +
          C.blockESUReduction pS pY hM ≤
        causalJointInputStateMutualInfoBits pS pU pX pY + 1 / (n : ℝ) := by
  classical
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P := C.blockFullPMF pS pY hM
  let U_t : Fin n → Type _ := fun t ↦ Fin M × Fin K × (Fin t.val → S)
  let pU_t : ∀ t, PMF (U_t t) := fun t ↦
    (PMF.uniformFintype (Fin M)).bind fun m ↦
      C.pK.bind fun k ↦ (PMF.pi fun _ : Fin t.val ↦ pS).map fun sp ↦ (m, k, sp)
  let pX_t : ∀ t, U_t t → S → PMF X := fun t u s ↦
    PMF.pure (C.encoder t u.1 u.2.1 (Fin.snoc u.2.2 s))
  let U₀ := Σ t : Fin n, U_t t
  let qT : PMF (Fin n) := PMF.uniformFintype (Fin n)
  let pU₀ : PMF U₀ := qT.bind fun t ↦ (pU_t t).map (Sigma.mk t)
  let pX₀ : U₀ → S → PMF X := fun u s ↦ pX_t u.1 u.2 s
  let eFin : U₀ ≃ ULift (Fin (Fintype.card U₀)) := (Fintype.equivFin U₀).trans Equiv.ulift.symm
  let U := ULift (Fin (Fintype.card U₀))
  let pU := pU₀.map eFin
  let pX : U → S → PMF X := fun u s ↦ pX₀ (eFin.symm u) s
  have hdet₀ : IsDetCausalEncoder pX₀ := by
    rw [isDetCausalEncoder_iff]; intro ⟨_, _⟩ _; exact ⟨_, rfl⟩
  have hdet : IsDetCausalEncoder pX := isDetCausalEncoder_comp_symm eFin hdet₀
  have hPin : ∀ u s x, pX u s x ≠ 0 → P_in s x := by
    intro u s x hx
    simp only [pX, pX₀, pX_t, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hx
    subst hx
    have hP' := hP (eFin.symm u).1 (eFin.symm u).2.1 (eFin.symm u).2.2.1
      (Fin.snoc (eFin.symm u).2.2.2 s)
    rwa [show (⟨(eFin.symm u).1.val, Nat.lt_succ_self _⟩ : Fin ((eFin.symm u).1.val + 1)) =
      Fin.last _ from rfl, Fin.snoc_last] at hP'
  have hslot_joint := fun t ↦ causalAmp_slot_joint hM pS pY C t
  let projAmp : ∀ t : Fin n, Fin M × Fin K × (Fin n → S) × (Fin n → Y) → U_t t :=
    fun t z ↦ (z.1, z.2.1, prefixFin t.val t.isLt.le z.2.2.1)
  have hAmp_B : ∀ t : Fin n,
      P.map (fun z ↦ (z.2.2.2 t, (projAmp t z, prefixFin t.val t.isLt.le z.2.2.2))) =
        (P.map fun z ↦ (projAmp t z, prefixFin t.val t.isLt.le z.2.2.2)).bind fun q ↦
          (causalStateEffChannel pS (pX_t t) pY q.1).map fun yt ↦ (yt, q) := fun t ↦ by
    have hstep := congrArg (PMF.map fun w : (Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y)) ×
        S × Y ↦ (w.2.2, ((w.1.1, w.1.2.1, w.1.2.2.1), w.1.2.2.2)))
      (map_blockFullPMF_step_eq pS pY hM C t)
    rw [PMF.map_comp] at hstep
    change P.map (fun z ↦ (z.2.2.2 t, (projAmp t z, prefixFin t.val t.isLt.le z.2.2.2))) =
      _ at hstep
    rw [hstep, show (fun z ↦ (projAmp t z, prefixFin t.val t.isLt.le z.snd.snd.snd)) =
        (fun q : Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y) ↦
          ((q.fst, q.snd.fst, q.snd.snd.fst), q.snd.snd.snd)) ∘
          prefixSY t.val t.isLt.le from rfl,
      ← PMF.map_comp]
    simp only [P, causalStateEffChannel_def, pX_t, PMF.map_bind, PMF.bind_map, PMF.pure_bind,
      PMF.map_comp, Function.comp_def]
  have hmsg_slot : ∀ t : Fin n,
      causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY =
        entropyRVBits P (fun z ↦ z.2.2.2 t) -
          condEntropyRVBits P (fun z ↦ z.2.2.2 t) (projAmp t) := fun t ↦ by
    refine causal_slot_msg_eq ?_; rw [← hslot_joint t, PMF.map_comp]; rfl
  have hmsg_cond : ∀ t : Fin n,
      condEntropyRVBits P (fun z ↦ z.2.2.2 t) (projAmp t) ≤
        condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z ↦ (z.1, fun j : Fin t.val ↦ z.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩)) := fun t ↦ by
    have hcomp := condEntropyRVBits_comp_eq_of_channel P (fun z ↦ z.2.2.2 t)
      (fun z ↦ (projAmp t z, prefixFin t.val t.isLt.le z.2.2.2)) Prod.fst
      (causalStateEffChannel pS (pX_t t) pY) (hAmp_B t)
    change condEntropyRVBits P (fun z ↦ z.2.2.2 t) (projAmp t) = _ at hcomp
    rw [hcomp]
    exact condEntropyRVBits_le_comp_right P (fun z ↦ z.2.2.2 t)
      (fun z ↦ (projAmp t z, prefixFin t.val t.isLt.le z.2.2.2)) (fun w ↦ (w.1.1, w.2))
  have hind_MS : condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.1) = entropyRVBits P Prod.fst := by
    rw [condEntropyRVBits_eq_entropyRVBits_iff]; intro m s
    have hms : P.map (fun z ↦ (z.1, z.2.2.1)) =
        (PMF.uniformFintype (Fin M)).bind fun m' ↦
          (PMF.pi fun _ : Fin n ↦ pS).map fun s' ↦ (m', s') := by
      dsimp only [P]; rw [CausalStateBlockCode.blockFullPMF_def, PMF.map_bind]
      congr 1; funext m'; rw [PMF.map_bind]
      have hk : (fun k : Fin K ↦ ((PMF.pi fun _ : Fin n ↦ pS).bind fun s' ↦
          (PMF.pi fun t : Fin n ↦ pY (C.encoder t m' k (statePrefix t s')) (s' t)).map
            fun y ↦ (m', k, s', y)).map (fun z ↦ (z.1, z.2.2.1))) =
          fun _ ↦ (PMF.pi fun _ : Fin n ↦ pS).map fun s' ↦ (m', s') := funext fun k ↦ by
        rw [PMF.map_bind]; congr 1; funext s'
        rw [PMF.map_comp,
          show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦ (z.1, z.2.2.1)) ∘
            (fun y ↦ (m', k, s', y)) = Function.const (Fin n → Y) (m', s') from rfl,
          PMF.map_const]; rfl
      rw [hk, PMF.bind_const]
    rw [C.map_msg_blockFullPMF pS pY hM, C.map_state_blockFullPMF pS pY hM, hms,
      pmf_bind_map_fst_apply]
  have hjoint_multi :
      condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) +
        condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) ≤
      condMutualInfoRVBits P (fun z ↦ (z.1, z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by
    have hM_le : condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
        condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun z ↦ z.2.2.1) := by
      have hle := condEntropyRVBits_prod_right_le P Prod.fst (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      have hsw := condEntropyRVBits_equiv_right P (Equiv.prodComm _ _) Prod.fst
        (fun ω ↦ (ω.2.2.2, ω.2.2.1)) (fun ω ↦ (ω.2.2.1, ω.2.2.2)) (fun _ ↦ rfl)
      rw [condMutualInfoRVBits_unit_eq_sub, condMutualInfoRVBits_eq_cond_sub, hind_MS, hsw]
      linarith [hle]
    have hESU_eq := blockStateOutputPMF_cmi pS pY hM C
    have hchain_MS : condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun z ↦ z.2.2.1) +
        condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) =
        condMutualInfoRVBits P (fun z ↦ (z.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by
      rw [condMutualInfoRVBits_comm P Prod.fst _ _,
        condMutualInfoRVBits_unit_eq_sub_comm P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2),
        condMutualInfoRVBits_unit_eq_sub_comm P (fun z ↦ (z.1, z.2.2.1)) (fun z ↦ z.2.2.2),
        condMutualInfoRVBits_eq_cond_sub]; ring
    have hadd_K : condMutualInfoRVBits P (fun z ↦ (z.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
        condMutualInfoRVBits P (fun z ↦ (z.1, z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by
      have hle := condEntropyRVBits_le_comp_right P (fun z ↦ z.2.2.2)
        (fun z ↦ (z.1, z.2.1, z.2.2.1)) (fun w ↦ (w.1, w.2.2))
      change condEntropyRVBits P _ _ ≤ condEntropyRVBits P _ (fun z ↦ (z.1, z.2.2.1)) at hle
      rw [condMutualInfoRVBits_unit_eq_sub_comm, condMutualInfoRVBits_unit_eq_sub_comm]
      linarith [hle]
    linarith
  have hjoint_slot : ∀ t : Fin n,
      condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z ↦ (C.encoder t z.1 z.2.1 (statePrefix t z.2.2.1), z.2.2.1 t)) =
        condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z ↦ ((z.1, z.2.1, z.2.2.1),
            fun j : Fin t.val ↦ z.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩)) := fun t ↦ by
    let Zf : Fin M × Fin K × (Fin n → S) × (Fin n → Y) →
        (Fin M × Fin K × (Fin n → S)) × (Fin t.val → Y) :=
      fun z ↦ ((z.1, z.2.1, z.2.2.1), prefixFin t.val t.isLt.le z.2.2.2)
    let g : (Fin M × Fin K × (Fin n → S)) × (Fin t.val → Y) → X × S :=
      fun w ↦ (C.encoder t w.1.1 w.1.2.1 (statePrefix t w.1.2.2), w.1.2.2 t)
    have hB : P.map (fun z ↦ (z.2.2.2 t, Zf z)) =
        (P.map Zf).bind fun w ↦ (pY (g w).1 (g w).2).map fun yt ↦ (yt, w) := by
      simp only [P, CausalStateBlockCode.blockFullPMF_def, PMF.map_bind, PMF.bind_bind]
      congr 1; funext m; congr 1; funext k; congr 1; funext s
      rw [PMF.map_comp, PMF.map_comp]
      have hLHS : (PMF.pi fun j : Fin n ↦ pY (C.encoder j m k (statePrefix j s)) (s j)).map
            ((fun z ↦ (z.2.2.2 t, Zf z)) ∘ (fun y ↦ (m, k, s, y))) =
          ((PMF.pi fun j : Fin n ↦ pY (C.encoder j m k (statePrefix j s)) (s j)).map
            (fun y ↦ (prefixFin t.val t.isLt.le y, y t))).map fun p ↦ (p.2, ((m, k, s), p.1)) := by
        rw [PMF.map_comp]; rfl
      have hRHS : ((PMF.pi fun j : Fin n ↦ pY (C.encoder j m k (statePrefix j s)) (s j)).map
            (Zf ∘ (fun y ↦ (m, k, s, y)))).bind
            (fun w ↦ (pY (g w).1 (g w).2).map fun yt ↦ (yt, w)) =
          ((PMF.pi fun j : Fin t.val ↦ pY (C.encoder ⟨j.val, j.isLt.trans t.isLt⟩ m k
              (statePrefix ⟨j.val, j.isLt.trans t.isLt⟩ s)) (s ⟨j.val,
                j.isLt.trans t.isLt⟩)).bind fun yp ↦
            (pY (C.encoder t m k (statePrefix t s)) (s t)).map fun yt ↦ (yp, yt)).map
              fun p ↦ (p.2, ((m, k, s), p.1)) := by
        rw [show Zf ∘ (fun y ↦ (m, k, s, y)) =
            (fun yp ↦ ((m, k, s), yp)) ∘ (fun y ↦ prefixFin t.val t.isLt.le y) from rfl,
          ← PMF.map_comp, PMF.bind_map,
          show (fun y : Fin n → Y ↦ prefixFin t.val t.isLt.le y) =
            Prod.fst ∘ (fun y ↦ (prefixFin t.val t.isLt.le y, y t)) from rfl,
          ← PMF.map_comp, map_pi_prefix_eval, PMF.map_bind]
        have hconst : (fun yp : Fin t.val → Y ↦
            ((pY (C.encoder t m k (statePrefix t s)) (s t)).map fun yt ↦ (yp, yt)).map
              Prod.fst) = fun yp ↦ PMF.pure yp := funext fun yp ↦ by
          rw [PMF.map_comp,
            show Prod.fst ∘ (fun yt : Y ↦ (yp, yt)) = Function.const Y yp from rfl,
            PMF.map_const]
        rw [hconst, PMF.bind_pure, PMF.map_bind]
        congr 1; funext yp; rw [PMF.map_comp]; rfl
      rw [hLHS, hRHS, map_pi_prefix_eval]
    exact condEntropyRVBits_comp_eq_of_channel P (fun z ↦ z.2.2.2 t) Zf g
      (fun xs ↦ pY xs.1 xs.2) hB
  have hjoint_sum :
      condMutualInfoRVBits P (fun z ↦ (z.1, z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
        ∑ t : Fin n, causalJointInputStateMutualInfoBits pS (pU_t t) (pX_t t) pY := by
    rw [condMutualInfoRVBits_unit_eq_sub_comm,
      entropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.2 t),
      condEntropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.2 t)
        (fun z ↦ (z.1, z.2.1, z.2.2.1)), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h1 := condEntropyRVBits_le_entropyRVBits P (fun z ↦ z.2.2.2 t)
      (fun z (j : Fin t.val) ↦ z.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩)
    have ha : (causalStateJointPMF pS (pU_t t) (pX_t t) pY).map (fun w ↦ w.2.2.2) =
        P.map (fun z ↦ z.2.2.2 t) := by rw [← hslot_joint t, PMF.map_comp]; rfl
    have hb : (causalStateJointPMF pS (pU_t t) (pX_t t) pY).map
          (fun w ↦ (w.2.2.2, (w.2.2.1, w.1))) =
        P.map (fun z ↦ (z.2.2.2 t,
          (C.encoder t z.1 z.2.1 (statePrefix t z.2.2.1), z.2.2.1 t))) := by
      rw [← hslot_joint t, PMF.map_comp]; rfl
    have h2 : causalJointInputStateMutualInfoBits pS (pU_t t) (pX_t t) pY =
        entropyRVBits P (fun z ↦ z.2.2.2 t) -
          condEntropyRVBits P (fun z ↦ z.2.2.2 t)
            (fun z ↦ (C.encoder t z.1 z.2.1 (statePrefix t z.2.2.1), z.2.2.1 t)) := by
      rw [causalJointInputStateMutualInfoBits_def, condMutualInfoRVBits_unit_eq_sub_comm,
        entropyRVBits_eq_of_map ha, condEntropyRVBits_eq_of_map hb]
    linarith [hjoint_slot t]
  have hq : ∀ t : Fin n, (qT t).toReal = (n : ℝ)⁻¹ := fun t ↦ by
    simp [qT, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hfano := C.one_sub_blockAvgError_mul_logb_le pS pY hM
  have hTS_joint :
      (∑ t : Fin n, causalJointInputStateMutualInfoBits pS (pU_t t) (pX_t t) pY) / (n : ℝ) ≤
        causalJointInputStateMutualInfoBits pS pU pX pY := by
    rw [show causalJointInputStateMutualInfoBits pS pU pX pY =
        causalJointInputStateMutualInfoBits pS pU₀ pX₀ pY from
      causalJointInputStateMutualInfoBits_equiv_aux pS pU₀ pX₀ pY eFin]
    have hts := sum_mul_causalJointInputStateMutualInfoBits_le_sigma pS qT pU_t pX_t pY
    simp_rw [hq, ← Finset.mul_sum] at hts; rwa [div_eq_inv_mul]
  refine ⟨U, inferInstance, pU, pX, fun _ ↦ hdet, hPin, ?_, ?_⟩
  · rw [show causalMessageMutualInfoBits pS pU pX pY =
        causalMessageMutualInfoBits pS pU₀ pX₀ pY from
      causalMessageMutualInfoBits_equiv_aux pS pU₀ pX₀ pY eFin]
    exact blockCode_msg_rate_le_sum_slots hn hM pS pY C projAmp pU_t pX_t qT hq hmsg_slot hmsg_cond
  · rw [CausalStateBlockCode.blockESUReduction_def, ← add_div]
    have hdiv : ((1 - C.blockAvgError pS pY hM) * Real.logb 2 M +
          condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ())) /
          (n : ℝ) ≤
        (∑ t : Fin n, causalJointInputStateMutualInfoBits pS (pU_t t) (pX_t t) pY) / (n : ℝ) +
          1 / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith

/-- Single-letterization converse for **causal-state masking** (Merhav--Shamai, 2007):
every operational `(n, M, K)` causal-state block code (`0 < n`, `0 < M`) satisfying a slotwise
input constraint `P_in : S → X → Prop` induces a finite auxiliary type `U`, distribution `pU`, and
causal encoder `pX` (deterministic whenever `C.IsDeterministic`) respecting `P_in` such that
$(1 - P_e(\mathcal{C})) \frac{\log_2 M}{n} \le I_2(U; Y) + \frac{1}{n}$ and
$I_2(S; Y \mid U) \le \Delta(\mathcal{C}) +
\frac{1 + P_e(\mathcal{C}) \log_2 M}{n}$. -/
theorem exists_timeShared_causalMask_of_blockCode
    {S X Y : Type*} [Fintype S] [Fintype Y]
    {n M K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (pY : X → S → PMF Y) (C : CausalStateBlockCode S X Y n M K)
    (P_in : S → X → Prop)
    (hP : ∀ t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) (C.encoder t m k h)) :
    ∃ (U : Type _) (_ : Fintype U) (pU : PMF U) (pX : U → S → PMF X),
      (C.IsDeterministic → IsDetCausalEncoder pX) ∧
      (∀ u s x, pX u s x ≠ 0 → P_in s x) ∧
      (1 - C.blockAvgError pS pY hM) * Real.logb 2 M / (n : ℝ) ≤
        causalMessageMutualInfoBits pS pU pX pY + 1 / (n : ℝ) ∧
      causalCondStateMutualInfoBits pS pU pX pY ≤
        C.blockESUReduction pS pY hM +
          (1 + C.blockAvgError pS pY hM * Real.logb 2 M) / (n : ℝ) := by
  classical
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨k₀, _⟩ := C.pK.support_nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P := C.blockFullPMF pS pY hM
  let U_t : Fin n → Type _ := fun t ↦ Fin M × (Fin t.val → S) × (Fin t.val → Y)
  let projMask : ∀ t : Fin n, Fin M × Fin K × (Fin n → S) × (Fin n → Y) → U_t t :=
    fun t z ↦ (z.1, prefixFin t.val t.isLt.le z.2.2.1, prefixFin t.val t.isLt.le z.2.2.2)
  let pU_t : ∀ t, PMF (U_t t) := fun t ↦ P.map (projMask t)
  let condK : ∀ t, U_t t → PMF (Fin K) := fun t u ↦
    if hu : pU_t t u ≠ 0 then (P.fiberCond (projMask t) u hu).map (fun z ↦ z.2.1)
    else PMF.pure k₀
  let pX_t : ∀ t, U_t t → S → PMF X := fun t u s ↦
    (condK t u).map fun k ↦ C.encoder t u.1 k (Fin.snoc u.2.1 s)
  let U₀ := Σ t : Fin n, U_t t
  let qT : PMF (Fin n) := PMF.uniformFintype (Fin n)
  let pU₀ : PMF U₀ := qT.bind fun t ↦ (pU_t t).map (Sigma.mk t)
  let pX₀ : U₀ → S → PMF X := fun u s ↦ pX_t u.1 u.2 s
  let eFin : U₀ ≃ ULift (Fin (Fintype.card U₀)) := (Fintype.equivFin U₀).trans Equiv.ulift.symm
  let U := ULift (Fin (Fintype.card U₀))
  let pU := pU₀.map eFin
  let pX : U → S → PMF X := fun u s ↦ pX₀ (eFin.symm u) s
  have hdet : C.IsDeterministic → IsDetCausalEncoder pX := fun hC ↦ by
    refine isDetCausalEncoder_comp_symm eFin ?_
    rw [isDetCausalEncoder_iff]; intro ⟨t, u⟩ s
    have hconst : (fun k : Fin K ↦ C.encoder t u.1 k (Fin.snoc u.2.1 s)) =
        fun _ ↦ C.encoder t u.1 k₀ (Fin.snoc u.2.1 s) :=
      funext fun k ↦ (CausalStateBlockCode.isDeterministic_def C ▸ hC)
        t u.1 k k₀ (Fin.snoc u.2.1 s)
    refine ⟨C.encoder t u.1 k₀ (Fin.snoc u.2.1 s), ?_⟩
    dsimp only [pX₀, pX_t]; rw [hconst]
    change (condK t u).map (Function.const (Fin K) _) = _; rw [PMF.map_const]
  have hPin : ∀ u s x, pX u s x ≠ 0 → P_in s x := by
    intro u s x hx
    dsimp only [pX, pX₀, pX_t] at hx
    obtain ⟨k, _, hkx⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((PMF.mem_support_iff _ _).mpr hx)
    rw [← hkx]
    have hP' := hP (eFin.symm u).1 (eFin.symm u).2.1 k (Fin.snoc (eFin.symm u).2.2.1 s)
    rwa [show (⟨(eFin.symm u).1.val, Nat.lt_succ_self _⟩ : Fin ((eFin.symm u).1.val + 1)) =
      Fin.last _ from rfl, Fin.snoc_last] at hP'
  have hQ_eq : ∀ t : Fin n,
      (pU_t t).bind (fun u ↦ (condK t u).map fun k ↦ (u.1, k, u.2.1, u.2.2)) =
        P.map (prefixSY t.val t.isLt.le) := fun t ↦ by
    ext ⟨m, k, sp, yp⟩
    rw [PMF.bind_apply, tsum_eq_single (m, sp, yp)]
    · have hmap : ((condK t (m, sp, yp)).map fun k' ↦ (m, k', sp, yp)) (m, k, sp, yp) =
          condK t (m, sp, yp) k := by
        rw [PMF.map_apply, tsum_eq_single k]
        · simp
        · intro k' hk'; split_ifs with h
          · exact absurd (congrArg (fun q : Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y) ↦
              q.2.1) h).symm hk'
          · rfl
      rw [hmap]
      by_cases hu : pU_t t (m, sp, yp) = 0
      · rw [hu, zero_mul]
        have hle : (P.map (prefixSY t.val t.isLt.le)) (m, k, sp, yp) ≤ pU_t t (m, sp, yp) := by
          dsimp only [pU_t]
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype_uncond, tsum_fintype_uncond]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; simp only [prefixSY, Prod.mk.injEq] at h1
            exact Prod.ext h1.1 (Prod.ext h1.2.2.1 h1.2.2.2)
          · exact zero_le
          · exact zero_le
        exact (le_antisymm (hle.trans_eq hu) zero_le).symm
      · have hcond : condK t (m, sp, yp) =
            (P.fiberCond (projMask t) (m, sp, yp) hu).map (fun z ↦ z.2.1) := by
          dsimp only [condK]; split_ifs with h
          · rfl
          · exact absurd hu h
        rw [hcond, PMF.map_apply _ (P.fiberCond (projMask t) (m, sp, yp) hu),
          tsum_fintype_uncond, Finset.mul_sum, PMF.map_apply (prefixSY t.val t.isLt.le),
          tsum_fintype_uncond]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hk : k = z.2.1
        · subst hk
          by_cases hzu : projMask t z = (m, sp, yp)
          · have hz_eq : (m, z.2.1, sp, yp) = prefixSY t.val t.isLt.le z :=
              Prod.ext (congrArg Prod.fst hzu).symm
                (Prod.ext rfl (Prod.ext (congrArg (fun u : U_t t ↦ u.2.1) hzu).symm
                  (congrArg (fun u : U_t t ↦ u.2.2) hzu).symm))
            have hmem : z ∈ projMask t ⁻¹' {(m, sp, yp)} := hzu
            have hcanc : (pU_t t) (m, sp, yp) * ((P.map (projMask t)) (m, sp, yp))⁻¹ = 1 :=
              ENNReal.mul_inv_cancel hu (PMF.apply_ne_top _ _)
            simp only [hz_eq, ↓reduceIte]
            rw [PMF.fiberCond_apply, Set.indicator_of_mem hmem, ← mul_assoc,
              mul_comm ((pU_t t) _) _, mul_assoc, hcanc, mul_one]
          · have hz_ne : (m, z.2.1, sp, yp) ≠ prefixSY t.val t.isLt.le z := by
              intro h; apply hzu; simp only [prefixSY, Prod.mk.injEq] at h
              exact Prod.ext h.1.symm (Prod.ext h.2.2.1.symm h.2.2.2.symm)
            have hnmem : z ∉ projMask t ⁻¹' {(m, sp, yp)} := hzu
            simp only [hz_ne, ↓reduceIte]
            rw [PMF.fiberCond_apply, Set.indicator_of_notMem hnmem, zero_mul, mul_zero]
        · have hz_ne : (m, k, sp, yp) ≠ prefixSY t.val t.isLt.le z := by
            intro h; apply hk; simp only [prefixSY, Prod.mk.injEq] at h; exact h.2.1
          simp only [hk, hz_ne, ↓reduceIte, mul_zero]
    · intro u' hu'
      have hzero : ((condK t u').map fun k' ↦ (u'.1, k', u'.2.1, u'.2.2)) (m, k, sp, yp) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun k' ↦ by
          split_ifs with h
          · exfalso; apply hu'; simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1.symm (Prod.ext h.2.2.1.symm h.2.2.2.symm)
          · rfl]
      rw [hzero, mul_zero]
  have hslot_SUY : ∀ t : Fin n,
      P.map (fun z ↦ (z.2.2.1 t, projMask t z, z.2.2.2 t)) =
        (causalStateJointPMF pS (pU_t t) (pX_t t) pY).map (fun w ↦ (w.1, w.2.1, w.2.2.2)) := by
    intro t
    have hstep := congrArg (PMF.map fun r : (Fin M × Fin K × (Fin t.val → S) × (Fin t.val → Y)) ×
        S × Y ↦ (r.2.1, (r.1.1, r.1.2.2.1, r.1.2.2.2), r.2.2))
      (map_blockFullPMF_step_eq pS pY hM C t)
    rw [PMF.map_comp, ← hQ_eq t, PMF.bind_bind, PMF.map_bind] at hstep
    change P.map (fun z ↦ (z.2.2.1 t, projMask t z, z.2.2.2 t)) = _ at hstep
    rw [hstep]
    simp only [causalStateJointPMF_def, pX_t, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    rw [PMF.bind_comm pS]; congr 1; funext u; exact PMF.bind_comm _ _ _
  have hslot_msg : ∀ t : Fin n,
      causalMessageMutualInfoBits pS (pU_t t) (pX_t t) pY =
        entropyRVBits P (fun z ↦ z.2.2.2 t) -
          condEntropyRVBits P (fun z ↦ z.2.2.2 t) (projMask t) := fun t ↦ by
    refine causal_slot_msg_eq ?_
    rw [show (fun w : S × U_t t × X × Y ↦ (w.2.2.2, w.2.1)) =
      (fun q : S × U_t t × Y ↦ (q.2.2, q.2.1)) ∘ (fun w ↦ (w.1, w.2.1, w.2.2.2)) from rfl,
      ← PMF.map_comp, ← hslot_SUY t, PMF.map_comp]; rfl
  have hslot_cond : ∀ t : Fin n,
      causalCondStateMutualInfoBits pS (pU_t t) (pX_t t) pY =
        condMutualInfoRVBits P (fun z ↦ z.2.2.1 t) (fun z ↦ z.2.2.2 t) (projMask t) :=
    fun t ↦ causal_slot_cond_eq (hslot_SUY t)
  have hmsg_cond : ∀ t : Fin n,
      condEntropyRVBits P (fun z ↦ z.2.2.2 t) (projMask t) ≤
        condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z ↦ (z.1, fun j : Fin t.val ↦ z.2.2.2 ⟨j.val, j.isLt.trans t.isLt⟩)) := fun t ↦
    condEntropyRVBits_le_comp_right P (fun z ↦ z.2.2.2 t) (projMask t) (fun u ↦ (u.1, u.2.2))
  have hmask_sum : ∑ t : Fin n, causalCondStateMutualInfoBits pS (pU_t t) (pX_t t) pY ≤
      condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) +
        condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by
    have hslot_le : ∀ t : Fin n,
        causalCondStateMutualInfoBits pS (pU_t t) (pX_t t) pY ≤
          entropyRVBits P (fun z ↦ z.2.2.1 t) -
            condEntropyRVBits P (fun z ↦ z.2.2.1 t)
              (fun z ↦ ((z.1, z.2.2.2), fun j : Fin t.val ↦ z.2.2.1 ⟨j.val,
                j.isLt.trans t.isLt⟩)) := by
      intro t
      have hind_t : condEntropyRVBits P (fun z ↦ z.2.2.1 t) (projMask t) =
          entropyRVBits P (fun z ↦ z.2.2.1 t) := by
        rw [condEntropyRVBits_eq_entropyRVBits_iff]; intro st u
        have h1 : (P.map fun z ↦ (z.2.2.1 t, projMask t z)) (st, u) =
            ((causalStateJointPMF pS (pU_t t) (pX_t t) pY).map fun w ↦ (w.1, w.2.1)) (st, u) := by
          rw [show (fun z ↦ (z.2.2.1 t, projMask t z)) =
            (fun q : S × U_t t × Y ↦ (q.1, q.2.1)) ∘
              (fun z ↦ (z.2.2.1 t, projMask t z, z.2.2.2 t)) from rfl,
            ← PMF.map_comp, hslot_SUY t, PMF.map_comp]; rfl
        have h2 : (P.map fun z ↦ z.2.2.1 t) st = pS st := by
          rw [show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦ z.2.2.1 t) =
              (fun s : Fin n → S ↦ s t) ∘ (fun z ↦ z.2.2.1) from rfl,
            ← PMF.map_comp, C.map_state_blockFullPMF pS pY hM, map_pi_eval]
        rw [h1, h2, causalStateJointPMF_map_s_u, pmf_bind_map_fst_apply]
      have hcoarse_t := condEntropyRVBits_le_comp_right P (fun z ↦ z.2.2.1 t)
        (fun z ↦ ((z.1, z.2.2.2), fun j : Fin t.val ↦ z.2.2.1 ⟨j.val, j.isLt.trans t.isLt⟩))
        (fun w ↦ (w.1.2 t, (w.1.1, w.2, prefixFin t.val t.isLt.le w.1.2)))
      change _ ≤ condEntropyRVBits P (fun z ↦ z.2.2.1 t) (fun z ↦ (z.2.2.2 t, projMask t z))
        at hcoarse_t
      rw [hslot_cond t, condMutualInfoRVBits_eq_cond_sub, hind_t]
      linarith [hcoarse_t]
    have hsum_entS : (∑ t : Fin n, entropyRVBits P (fun z ↦ z.2.2.1 t)) =
        entropyRVBits P (fun z ↦ z.2.2.1) := by
      have hstate := C.map_state_blockFullPMF pS pY hM
      have hLHS : ∀ t : Fin n, entropyRVBits P (fun z ↦ z.2.2.1 t) = entropyRVBits pS id :=
        fun t ↦ by
        rw [entropyRVBits_def, show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦
            z.2.2.1 t) = (fun s : Fin n → S ↦ s t) ∘ (fun z ↦ z.2.2.1) from rfl,
          ← PMF.map_comp, hstate, map_pi_eval, entropyRVBits_def, PMF.map_id]
      have hRHS : entropyRVBits P (fun z ↦ z.2.2.1) = (n : ℝ) * entropyRVBits pS id := by
        rw [entropyRVBits_def, hstate, ← PMF.map_id (PMF.pi fun _ : Fin n ↦ pS),
          ← entropyRVBits_def, entropyRVBits_pi_const]
      rw [Finset.sum_congr rfl (fun t _ ↦ hLHS t), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hRHS]
    have hsum_condS := condEntropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.1 t)
      (fun z ↦ (z.1, z.2.2.2))
    have hESU_eq : condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM)
          Prod.fst Prod.snd (fun _ ↦ ()) =
        entropyRVBits P (fun z ↦ z.2.2.1) -
          condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) := by
      rw [blockStateOutputPMF_cmi, condMutualInfoRVBits_unit_eq_sub]
    have hcmi := condMutualInfoRVBits_eq_cond_sub P (fun z ↦ z.2.2.1) Prod.fst (fun z ↦ z.2.2.2)
    have hcmi2 : condMutualInfoRVBits P (fun z ↦ z.2.2.1) Prod.fst (fun z ↦ z.2.2.2) ≤
        condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by
      rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub]
      linarith [condEntropyRVBits_nonneg P Prod.fst (fun z ↦ (z.2.2.1, z.2.2.2))]
    calc ∑ t : Fin n, causalCondStateMutualInfoBits pS (pU_t t) (pX_t t) pY
        ≤ ∑ t : Fin n, (entropyRVBits P (fun z ↦ z.2.2.1 t) -
            condEntropyRVBits P (fun z ↦ z.2.2.1 t)
              (fun z ↦ ((z.1, z.2.2.2), fun j : Fin t.val ↦ z.2.2.1 ⟨j.val,
                j.isLt.trans t.isLt⟩))) :=
          Finset.sum_le_sum fun t _ ↦ hslot_le t
      _ = entropyRVBits P (fun z ↦ z.2.2.1) -
            condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2)) := by
          rw [Finset.sum_sub_distrib, hsum_entS, ← hsum_condS]
      _ ≤ condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) +
            condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by linarith
  have hfano_equiv := C.condEntropyRVBits_msg_given_output_le pS pY hM
  have hq : ∀ t : Fin n, (qT t).toReal = (n : ℝ)⁻¹ := fun t ↦ by
    simp [qT, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hTS_cond : causalCondStateMutualInfoBits pS pU pX pY =
      (∑ t : Fin n, causalCondStateMutualInfoBits pS (pU_t t) (pX_t t) pY) / (n : ℝ) := by
    rw [show causalCondStateMutualInfoBits pS pU pX pY =
        causalCondStateMutualInfoBits pS pU₀ pX₀ pY from
      causalCondStateMutualInfoBits_equiv_aux pS pU₀ pX₀ pY eFin,
      causalCondStateMutualInfoBits_sigma_eq_sum]
    simp_rw [hq, ← Finset.mul_sum, div_eq_inv_mul]
  refine ⟨U, inferInstance, pU, pX, hdet, hPin, ?_, ?_⟩
  · rw [show causalMessageMutualInfoBits pS pU pX pY =
        causalMessageMutualInfoBits pS pU₀ pX₀ pY from
      causalMessageMutualInfoBits_equiv_aux pS pU₀ pX₀ pY eFin]
    exact blockCode_msg_rate_le_sum_slots hn hM pS pY C projMask pU_t pX_t qT hq
      hslot_msg hmsg_cond
  · rw [hTS_cond, CausalStateBlockCode.blockESUReduction_def, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

end SingleLetterization

end InformationTheory

end

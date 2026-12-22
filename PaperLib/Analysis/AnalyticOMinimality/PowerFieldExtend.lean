module

public import PaperLib.Analysis.AnalyticOMinimality.PowerFieldLift
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import PaperLib.ModelTheory.Saturation.KappaOneStep
public import Mathlib.Order.Zorn

/-!
# Embedding Extension Theorem for Analytic Power Fields $\mathbb{R}_{\mathrm{an}}^K$

Establishes the model-theoretic embedding extension theorem for every subfield `K : Subfield ℝ`:
every `realExpansion (anPowerFamily K)`-embedding `f : S ↪ N` from a substructure `S` of a model
`M ⊨ realExpansionTheory (anPowerFamily K)` extends to a full embedding `g : M ↪ N*` into an
elementary extension `e : N ↪ₑ N*`.

## Main declarations

- `Real.exists_realize_order_cut`: realizes any order cut over a small substructure in a saturated
  model of `anPowerTheory K`.
- `Real.exists_anPowerK_extension_over_substructure`: extends any `L_K`-embedding `f : A ↪ N`
  to `cl_{L₀}(A ∪ {b₁^r | r ∈ K})` whenever `b₁ > 0`, `v(b₁) ∉ v(A)`, and `b₁, b₁'` realize
  the same order cut over `A`.
- `Real.exists_anPowerK_embedding_extend`: Robinson/Shoenfield embedding extension into a
  saturated elementary extension `e : N ↪ₑ N*`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set Cardinal

/-! ### 5. Order-Cut Realization and Inner/Outer Zorn Embedding Extension -/

/-- In a `κ`-saturated model `N` of `anPowerTheory K` with `#A < κ`, every element `b : M`
has its order cut over `A` realized in `N` along any `anPowerBotLang`-embedding `f : A ↪ N`. -/
theorem exists_realize_order_cut {K : Subfield ℝ} {M N : Type 0}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [M ⊨ anPowerTheory K] [N ⊨ anPowerTheory K]
    {κ : Cardinal.{0}} (hsat : (anPowerLang K).IsLambdaSaturated N κ)
    (A : anPowerBotLang.Substructure M) (hA : #(↥A) < κ)
    (f : A ↪[anPowerBotLang] N) (b : M) :
    ∃ b' : N, (∀ a : A, mLe a.val b ↔ mLe (f a) b') ∧
      (∀ a : A, mLe b a.val ↔ mLe b' (f a)) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have _ : N ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsOrderedAddMonoid M := anPowerBotIsOrderedAddMonoid M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  by_cases hbA : b ∈ A
  · refine ⟨f ⟨b, hbA⟩, fun a ↦ (subEmb_mLe_iff f a ⟨b, hbA⟩).symm,
      fun a ↦ (subEmb_mLe_iff f ⟨b, hbA⟩ a).symm⟩
  · let ltLeft (a : A) : (anPowerLang K).Formula (↥A ⊕ Unit) :=
      anKLtForm K (Term.var (Sum.inl a)) (Term.var (Sum.inr ()))
    let ltRight (a : A) : (anPowerLang K).Formula (↥A ⊕ Unit) :=
      anKLtForm K (Term.var (Sum.inr ())) (Term.var (Sum.inl a))
    let p : Set ((anPowerLang K).Formula (↥A ⊕ Unit)) :=
      {φ | (∃ a : A, mLt a.val b ∧ φ = ltLeft a) ∨ (∃ a : A, mLt b a.val ∧ φ = ltRight a)}
    have hp_fin : (anPowerLang K).IsFinitelySatisfiableOver (f : ↥A → N) p := by
      intro s hs
      have hbounds : ∃ (lo hi : Option A),
          (∀ a ∈ lo, mLt a.val b) ∧ (∀ c ∈ hi, mLt b c.val) ∧
          ∀ y : N, (∀ a ∈ lo, mLt (f a) y) → (∀ c ∈ hi, mLt y (f c)) →
            ∀ φ ∈ s, φ.Realize (Sum.elim (f : ↥A → N) (fun _ : Unit ↦ y)) := by
        classical
        induction s using Finset.induction_on with
        | empty =>
          exact ⟨none, none, by simp, by simp, fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert φ s _ ih =>
          have hφp : φ ∈ p := hs (Finset.mem_insert_self φ s)
          obtain ⟨lo, hi, hlo, hhi, hsat_s⟩ :=
            ih (fun ψ hψ ↦ hs (Finset.mem_insert_of_mem hψ))
          rcases hφp with ⟨a, hab, rfl⟩ | ⟨c, hbc, rfl⟩
          · cases lo with
            | none =>
              refine ⟨some a, hi, ?_, hhi, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
              · intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu; exact hu ▸ hab
              · rcases Finset.mem_insert.mp hψ with rfl | hψs
                · simp only [ltLeft, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                    Sum.elim_inr]
                  exact hy_lo a rfl
                · exact hsat_s y (by simp) hy_hi ψ hψs
            | some a₀ =>
              by_cases hle : mLe a₀.val a.val
              · refine ⟨some a, hi, ?_, hhi, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
                · intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu; exact hu ▸ hab
                · rcases Finset.mem_insert.mp hψ with rfl | hψs
                  · simp only [ltLeft, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                      Sum.elim_inr]
                    exact hy_lo a rfl
                  · refine hsat_s y (fun u hu ↦ ?_) hy_hi ψ hψs
                    simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
                    have hfa : f a₀ ≤ f a := (subEmb_mLe_iff f a₀ a).mpr hle
                    have hfy : f a < y := hy_lo a rfl
                    exact lt_of_le_of_lt hfa hfy
              · have hle' : ¬ a₀.val ≤ a.val := hle
                have hlt : a.val < a₀.val := lt_of_not_ge hle'
                refine ⟨some a₀, hi, hlo, hhi, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
                rcases Finset.mem_insert.mp hψ with rfl | hψs
                · simp only [ltLeft, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                    Sum.elim_inr]
                  have hfa : f a < f a₀ := (subEmb_mLt_iff f a a₀).mpr hlt
                  have hfa₀ : f a₀ < y := hy_lo a₀ rfl
                  exact lt_trans hfa hfa₀
                · exact hsat_s y hy_lo hy_hi ψ hψs
          · cases hi with
            | none =>
              refine ⟨lo, some c, hlo, ?_, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
              · intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu; exact hu ▸ hbc
              · rcases Finset.mem_insert.mp hψ with rfl | hψs
                · simp only [ltRight, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                    Sum.elim_inr]
                  exact hy_hi c rfl
                · exact hsat_s y hy_lo (by simp) ψ hψs
            | some c₀ =>
              by_cases hle : mLe c.val c₀.val
              · refine ⟨lo, some c, hlo, ?_, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
                · intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu; exact hu ▸ hbc
                · rcases Finset.mem_insert.mp hψ with rfl | hψs
                  · simp only [ltRight, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                      Sum.elim_inr]
                    exact hy_hi c rfl
                  · refine hsat_s y hy_lo (fun u hu ↦ ?_) ψ hψs
                    simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
                    have hfc : f c ≤ f c₀ := (subEmb_mLe_iff f c c₀).mpr hle
                    have hfy : y < f c := hy_hi c rfl
                    exact lt_of_lt_of_le hfy hfc
              · have hle' : ¬ c.val ≤ c₀.val := hle
                have hlt : c₀.val < c.val := lt_of_not_ge hle'
                refine ⟨lo, some c₀, hlo, hhi, fun y hy_lo hy_hi ψ hψ ↦ ?_⟩
                rcases Finset.mem_insert.mp hψ with rfl | hψs
                · simp only [ltRight, realize_anKLtForm, Term.realize_var, Sum.elim_inl,
                    Sum.elim_inr]
                  have hfc : f c₀ < f c := (subEmb_mLt_iff f c₀ c).mpr hlt
                  have hfy : y < f c₀ := hy_hi c₀ rfl
                  exact lt_trans hfy hfc
                · exact hsat_s y hy_lo hy_hi ψ hψs
      obtain ⟨lo, hi, hlo, hhi, hsat_s⟩ := hbounds
      have h1pos : (0 : N) < mConst 1 := (mConst_lt_iff 0 1).mpr zero_lt_one
      have h2pos : (0 : N) < mConst 2 := (mConst_lt_iff 0 2).mpr (by norm_num)
      have hy : ∃ y : N, (∀ a ∈ lo, mLt (f a) y) ∧ (∀ c ∈ hi, mLt y (f c)) := by
        cases lo with
        | none =>
          cases hi with
          | none => exact ⟨mConst 0, by simp, by simp⟩
          | some c =>
            refine ⟨f c - mConst 1, by simp, fun u hu ↦ ?_⟩
            simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
            change f c - mConst 1 < f c; linarith
        | some a =>
          cases hi with
          | none =>
            refine ⟨f a + mConst 1, fun u hu ↦ ?_, by simp⟩
            simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
            change f a < f a + mConst 1; linarith
          | some c =>
            have ha_lt : a.val < b := hlo a rfl
            have hc_gt : b < c.val := hhi c rfl
            have hac : mLt a.val c.val := lt_trans ha_lt hc_gt
            have hfac : f a < f c := (subEmb_mLt_iff f a c).mpr hac
            refine ⟨(f a + f c) / mConst 2, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
            · simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
              change f a < (f a + f c) / mConst 2
              have h2eq : mConst (N := N) 2 = (1 : N) + 1 := by
                have : (2 : ℝ) = 1 + 1 := by norm_num
                rw [this, mConst_add]; rfl
              rw [lt_div_iff₀ h2pos, h2eq]; linarith
            · simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
              change (f a + f c) / mConst 2 < f c
              have h2eq : mConst (N := N) 2 = (1 : N) + 1 := by
                have : (2 : ℝ) = 1 + 1 := by norm_num
                rw [this, mConst_add]; rfl
              rw [div_lt_iff₀ h2pos, h2eq]; linarith
      obtain ⟨y, hy_lo, hy_hi⟩ := hy
      exact ⟨fun _ ↦ y, fun φ hφ ↦ hsat_s y hy_lo hy_hi φ hφ⟩
    obtain ⟨b', hb'⟩ :=
      (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hA (f : ↥A → N) p hp_fin
    have hlt_L : ∀ a : A, mLt a.val b → mLt (f a) b' := fun a hab ↦ by
      have h := hb' (ltLeft a) (Or.inl ⟨a, hab, rfl⟩)
      simp only [ltLeft, realize_anKLtForm, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h
      exact h
    have hlt_R : ∀ a : A, mLt b a.val → mLt b' (f a) := fun a hba ↦ by
      have h := hb' (ltRight a) (Or.inr ⟨a, hba, rfl⟩)
      simp only [ltRight, realize_anKLtForm, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h
      exact h
    refine ⟨b', fun a ↦ ?_, fun a ↦ ?_⟩
    · constructor
      · intro hle
        have hle' : a.val ≤ b := hle
        have hlt : mLt a.val b := lt_of_le_of_ne hle' (fun h ↦ hbA (h ▸ a.property))
        exact (hlt_L a hlt).1
      · intro hle
        by_contra hnot
        have hnot' : ¬ a.val ≤ b := hnot
        have hba : b < a.val := lt_of_not_ge hnot'
        have h1 : b' < f a := hlt_R a hba
        have h2 : f a ≤ b' := hle
        linarith
    · constructor
      · intro hle
        have hle' : b ≤ a.val := hle
        have hlt : mLt b a.val := lt_of_le_of_ne hle' (fun h ↦ hbA (h.symm ▸ a.property))
        exact (hlt_R a hlt).1
      · intro hle
        by_contra hnot
        have hnot' : ¬ b ≤ a.val := hnot
        have hab : a.val < b := lt_of_not_ge hnot'
        have h1 : f a < b' := hlt_L a hab
        have h2 : b' ≤ f a := hle
        linarith

private lemma pow_cmp_lt_of_lt {K : Subfield ℝ} {P : Type*} [(anPowerLang K).Structure P]
    [anPowerBotLang.Structure P] [(anPowerBotToK K).IsExpansionOn P] [P ⊨ anPowerTheory K]
    {r s : K} (hlt_rs : r.val < s.val) {D : ℝ} (hD : 0 < D) {a₁ b₁ : P}
    (ha₁_pos : mLt (mConst 0) a₁) (hb₁_pos : mLt (mConst 0) b₁) :
    let u : K := (s - r)⁻¹
    let w : P := mMul (mConst (D⁻¹ ^ u.val)) (mPowK K u (mInv a₁))
    (mLt (mMul (mConst D) (mMul a₁ (mPowK K s b₁))) (mPowK K r b₁) ↔ mLt b₁ w) ∧
    (mPowK K r b₁ = mMul (mConst D) (mMul a₁ (mPowK K s b₁)) → b₁ = w) := by
  have _ : P ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder P := anPowerBotLinearOrder P
  let _ : Field P := anPowerBotField P
  have _ : IsOrderedAddMonoid P := anPowerBotIsOrderedAddMonoid P
  have _ : IsStrictOrderedRing P := anPowerBotIsStrictOrderedRing P
  intro u w
  have hsr_pos : 0 < (s - r).val := sub_pos.mpr hlt_rs
  have hu_pos : 0 < u.val := inv_pos.mpr hsr_pos
  have hne : s - r ≠ 0 := sub_ne_zero.mpr (fun h ↦ hlt_rs.ne' (congrArg Subtype.val h))
  have hD_pos : (0 : P) < mConst D := (mConst_lt_iff 0 D).mpr hD
  have ha₁_pos' : (0 : P) < a₁ := ha₁_pos
  have hy_pos : (0 : P) < mPowK K r b₁ := mPowK_pos r hb₁_pos
  have hpow_z : mPowK K (s - r) b₁ * mPowK K r b₁ = mPowK K s b₁ := by
    change mMul (mPowK K (s - r) b₁) (mPowK K r b₁) = mPowK K s b₁
    rw [← mPowK_add_exp (s - r) r hb₁_pos, sub_add_cancel]
  have hmul_eq : mConst D * (a₁ * mPowK K s b₁) =
      (mConst D * a₁) * (mPowK K (s - r) b₁ * mPowK K r b₁) := by
    rw [hpow_z]; ring
  have hinv_a_pos : (0 : P) < mInv a₁ := inv_pos.mpr ha₁_pos'
  have hinv_eq : mPowK K u (mInv (mConst D * a₁)) = w := by
    have hinv_split : mInv (mConst D * a₁) = mMul (mConst D⁻¹) (mInv a₁) := by
      rw [mConst_inv]
      change (mConst D * a₁)⁻¹ = (mConst D)⁻¹ * a₁⁻¹
      rw [mul_inv, mul_comm]
    rw [hinv_split, mPowK_mul u ((mConst_lt_iff 0 _).mpr (inv_pos.mpr hD)) hinv_a_pos,
      mPowK_mConst u (inv_pos.mpr hD)]
  have hda : (0 : P) < mConst D * a₁ := mul_pos hD_pos ha₁_pos'
  have hinv_da_pos : (0 : P) < mInv (mConst D * a₁) := inv_pos.mpr hda
  constructor
  · have h1 : mConst D * (a₁ * mPowK K s b₁) < mPowK K r b₁ ↔
        mPowK K (s - r) b₁ < mInv (mConst D * a₁) := by
      rw [hmul_eq]
      change (mConst D * a₁) * (mPowK K (s - r) b₁ * mPowK K r b₁) < mPowK K r b₁ ↔
        mPowK K (s - r) b₁ < (mConst D * a₁)⁻¹
      have h2 : mPowK K (s - r) b₁ < (mConst D * a₁)⁻¹ ↔
          (mConst D * a₁) * mPowK K (s - r) b₁ < 1 := by
        rw [← mul_lt_mul_iff_right₀ hda, mul_inv_cancel₀ hda.ne']
      rw [h2]
      exact ⟨fun h ↦ by nlinarith [hy_pos],
        fun h ↦ by have := mul_lt_mul_of_pos_right h hy_pos; linarith⟩
    change mConst D * (a₁ * mPowK K s b₁) < mPowK K r b₁ ↔ b₁ < w
    rw [h1]
    constructor
    · intro h
      have h' := mPowK_lt_mPowK_of_pos hu_pos (mPowK_pos (s - r) hb₁_pos) h
      rw [← mPowK_mul_exp u (s - r) hb₁_pos, inv_mul_cancel₀ hne, mPowK_one hb₁_pos,
        hinv_eq] at h'
      exact h'
    · intro h
      have h' := mPowK_lt_mPowK_of_pos hsr_pos hb₁_pos h
      rw [← hinv_eq, ← mPowK_mul_exp (s - r) u hinv_da_pos,
        mul_inv_cancel₀ hne, mPowK_one hinv_da_pos] at h'
      exact h'
  · intro heq
    have h2 : mPowK K (s - r) b₁ = mInv (mConst D * a₁) := by
      have h3 : (mConst D * a₁) * mPowK K (s - r) b₁ * mPowK K r b₁ = 1 * mPowK K r b₁ := by
        change mPowK K r b₁ = mConst D * (a₁ * mPowK K s b₁) at heq
        linarith
      exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hy_pos.ne' h3)
    have h6 := congrArg (mPowK K u) h2
    rw [← mPowK_mul_exp u (s - r) hb₁_pos, inv_mul_cancel₀ hne, mPowK_one hb₁_pos, hinv_eq] at h6
    exact h6

private lemma pow_cmp_lt_of_gt {K : Subfield ℝ} {P : Type*} [(anPowerLang K).Structure P]
    [anPowerBotLang.Structure P] [(anPowerBotToK K).IsExpansionOn P] [P ⊨ anPowerTheory K]
    {r s : K} (hgt_rs : s.val < r.val) {D : ℝ} (hD : 0 < D) {a₁ b₁ : P}
    (ha₁_pos : mLt (mConst 0) a₁) (hb₁_pos : mLt (mConst 0) b₁) :
    let u : K := (r - s)⁻¹
    let w : P := mMul (mConst (D ^ u.val)) (mPowK K u a₁)
    (mLt (mMul (mConst D) (mMul a₁ (mPowK K s b₁))) (mPowK K r b₁) ↔ mLt w b₁) ∧
    (mPowK K r b₁ = mMul (mConst D) (mMul a₁ (mPowK K s b₁)) → b₁ = w) := by
  have _ : P ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder P := anPowerBotLinearOrder P
  let _ : Field P := anPowerBotField P
  have _ : IsStrictOrderedRing P := anPowerBotIsStrictOrderedRing P
  intro u w
  have hrs_pos : 0 < (r - s).val := sub_pos.mpr hgt_rs
  have hu_pos : 0 < u.val := inv_pos.mpr hrs_pos
  have hne : r - s ≠ 0 := sub_ne_zero.mpr (fun h ↦ hgt_rs.ne' (congrArg Subtype.val h))
  have hD_pos : (0 : P) < mConst D := (mConst_lt_iff 0 D).mpr hD
  have ha₁_pos' : (0 : P) < a₁ := ha₁_pos
  have hda_pos : (0 : P) < mConst D * a₁ := mul_pos hD_pos ha₁_pos'
  have hda_pos' : mLt (mConst 0) (mMul (mConst D) a₁) := hda_pos
  have hpow_y : mPowK K (r - s) b₁ * mPowK K s b₁ = mPowK K r b₁ := by
    change mMul (mPowK K (r - s) b₁) (mPowK K s b₁) = mPowK K r b₁
    rw [← mPowK_add_exp (r - s) s hb₁_pos, sub_add_cancel]
  have hw_eq : mPowK K u (mMul (mConst D) a₁) = w := by
    rw [mPowK_mul u hD_pos ha₁_pos, mPowK_mConst u hD]
  constructor
  · have h1 : mConst D * (a₁ * mPowK K s b₁) < mPowK K r b₁ ↔
        mConst D * a₁ < mPowK K (r - s) b₁ := by
      have hps : (0 : P) < mPowK K s b₁ := mPowK_pos s hb₁_pos
      rw [← hpow_y, ← mul_assoc]
      exact mul_lt_mul_iff_left₀ hps
    change mConst D * (a₁ * mPowK K s b₁) < mPowK K r b₁ ↔ w < b₁
    rw [h1]
    constructor
    · intro h
      have h' := mPowK_lt_mPowK_of_pos hu_pos hda_pos h
      rw [← mPowK_mul_exp u (r - s) hb₁_pos, inv_mul_cancel₀ hne, mPowK_one hb₁_pos] at h'
      exact hw_eq ▸ h'
    · intro h
      have hDu_pos : (0 : P) < mConst (D ^ u.val) :=
        (mConst_lt_iff 0 _).mpr (Real.rpow_pos_of_pos hD _)
      have ha₁u_pos : (0 : P) < mPowK K u a₁ := mPowK_pos u ha₁_pos
      have hw_pos : (0 : P) < w := mul_pos hDu_pos ha₁u_pos
      have h' := mPowK_lt_mPowK_of_pos hrs_pos hw_pos h
      rw [← hw_eq, ← mPowK_mul_exp (r - s) u hda_pos',
        mul_inv_cancel₀ hne, mPowK_one hda_pos'] at h'
      exact h'
  · intro heq
    have h2 : mPowK K (r - s) b₁ = mConst D * a₁ := by
      apply mul_right_cancel₀ (mPowK_pos s hb₁_pos).2.symm
      rw [hpow_y, heq]
      change mConst D * (a₁ * mPowK K s b₁) = mConst D * a₁ * mPowK K s b₁
      ring
    have h6 := congrArg (mPowK K u) h2
    rw [← mPowK_mul_exp u (r - s) hb₁_pos, inv_mul_cancel₀ hne, mPowK_one hb₁_pos] at h6
    exact h6.trans hw_eq

private noncomputable abbrev clPowV (K : Subfield ℝ) {M : Type*} [(anPowerLang K).Structure M]
    [anPowerBotLang.Structure M] (A : (anPowerLang K).Substructure M) (b₁ : M)
    (V : Submodule ℚ K) : anPowerBotLang.Substructure M :=
  Substructure.closure anPowerBotLang ((A : Set M) ∪ (fun r : K ↦ mPowK K r b₁) '' (V : Set K))

private lemma clPowV_mono {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
    [anPowerBotLang.Structure M] {A : (anPowerLang K).Substructure M} {b₁ : M}
    {V₁ V₂ : Submodule ℚ K} (hV : V₁ ≤ V₂) : clPowV K A b₁ V₁ ≤ clPowV K A b₁ V₂ :=
  Substructure.closure_mono (Set.union_subset_union_right _ (Set.image_mono hV))

private structure InnerExt (K : Subfield ℝ) {M N : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    (A : (anPowerLang K).Substructure M) (f : A ↪[anPowerLang K] N) (b₁ : M) (b₁' : N) where
  V : Submodule ℚ K
  g : ↥(clPowV K A b₁ V) ↪[anPowerBotLang] N
  agree_A : ∀ a : A, g ⟨a.val, Substructure.subset_closure (Or.inl a.property)⟩ = f a
  agree_pow : ∀ r : V,
    g ⟨mPowK K r.val b₁, Substructure.subset_closure (Or.inr ⟨r.val, r.property, rfl⟩)⟩ =
        mPowK K r.val b₁'

private instance {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    {A : (anPowerLang K).Substructure M} {f : A ↪[anPowerLang K] N} {b₁ : M} {b₁' : N} :
    Preorder (InnerExt K A f b₁ b₁') where
  le p q := ∃ hV : p.V ≤ q.V, ∀ x : clPowV K A b₁ p.V, q.g ⟨x.val, clPowV_mono hV x.property⟩ =
      p.g x
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨h12, hg12⟩ ⟨h23, hg23⟩ ↦
    ⟨h12.trans h23, fun x ↦ (hg23 ⟨x.val, clPowV_mono h12 x.property⟩).trans (hg12 x)⟩

private lemma innerExt_chain_bddAbove {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    (A : (anPowerLang K).Substructure M) (f : A ↪[anPowerLang K] N) (b₁ : M) (b₁' : N) :
    ∀ c : Set (InnerExt K A f b₁ b₁'), IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
  classical
  intro c hc ⟨p₀, hp₀⟩
  let Vub : Submodule ℚ K :=
    { carrier := ⋃ p ∈ c, (p.V : Set K)
      zero_mem' := Set.mem_biUnion hp₀ (Submodule.zero_mem p₀.V)
      add_mem' := fun {r₁ r₂} h₁ h₂ ↦ by
        rcases Set.mem_iUnion₂.mp h₁ with ⟨p₁, hp₁, hr₁⟩
        rcases Set.mem_iUnion₂.mp h₂ with ⟨p₂, hp₂, hr₂⟩
        rcases hc.total hp₁ hp₂ with ⟨hV, _⟩ | ⟨hV, _⟩
        · exact Set.mem_biUnion hp₂ (p₂.V.add_mem (hV hr₁) hr₂)
        · exact Set.mem_biUnion hp₁ (p₁.V.add_mem hr₁ (hV hr₂))
      smul_mem' := fun q {r} hr ↦ by
        rcases Set.mem_iUnion₂.mp hr with ⟨p, hp, hrp⟩
        exact Set.mem_biUnion hp (p.V.smul_mem q hrp) }
  have hV_le : ∀ p ∈ c, p.V ≤ Vub := fun p hp r hr ↦ Set.mem_biUnion hp hr
  have hmem_ub : ∀ x : M, x ∈ clPowV K A b₁ Vub → ∃ p ∈ c, x ∈ clPowV K A b₁ p.V := by
    intro x hx
    obtain ⟨S, hSV, hxS⟩ :=
      (mem_closure_union_image_iff (A : Set M) (Vub : Set K) (fun r : K ↦ mPowK K r b₁) x).mp hx
    have hfin_p : ∀ T : Finset K, (T : Set K) ⊆ (Vub : Set K) → ∃ p ∈ c, (T : Set K) ⊆ p.V := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨p₀, hp₀, by simp⟩
      | @insert r T _ ihT =>
        intro hTV
        obtain ⟨p₁, hp₁, hT1⟩ := ihT (fun t ht ↦ hTV (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp ht))))
        rcases Set.mem_iUnion₂.mp (hTV (Finset.mem_coe.mpr (Finset.mem_insert_self r T))) with
          ⟨p₂, hp₂, hr2⟩
        rcases hc.total hp₁ hp₂ with ⟨hV, _⟩ | ⟨hV, _⟩
        · refine ⟨p₂, hp₂, fun t ht ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | htT
          · exact hr2
          · exact hV (hT1 (Finset.mem_coe.mpr htT))
        · refine ⟨p₁, hp₁, fun t ht ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | htT
          · exact hV hr2
          · exact hT1 (Finset.mem_coe.mpr htT)
    obtain ⟨p, hp, hSp⟩ := hfin_p S hSV
    exact ⟨p, hp, Substructure.closure_mono
      (Set.union_subset_union_right _ (Set.image_mono hSp)) hxS⟩
  have hagree : ∀ (p q : InnerExt K A f b₁ b₁'), p ∈ c → q ∈ c →
      ∀ (x : M) (hxp : x ∈ clPowV K A b₁ p.V) (hxq : x ∈ clPowV K A b₁ q.V),
        p.g ⟨x, hxp⟩ = q.g ⟨x, hxq⟩ := by
    intro p q hp hq x hxp hxq
    rcases hc.total hp hq with ⟨_, hg⟩ | ⟨_, hg⟩
    · exact (hg ⟨x, hxp⟩).symm
    · exact hg ⟨x, hxq⟩
  let gFun : clPowV K A b₁ Vub → N := fun x ↦
    let p := Classical.choose (hmem_ub x.val x.property)
    let hp := Classical.choose_spec (hmem_ub x.val x.property)
    p.g ⟨x.val, hp.2⟩
  have hgFun_eq : ∀ (p : InnerExt K A f b₁ b₁') (_ : p ∈ c)
      (x : clPowV K A b₁ Vub) (hx : x.val ∈ clPowV K A b₁ p.V),
      gFun x = p.g ⟨x.val, hx⟩ := fun p hp x hx ↦
    hagree _ p (Classical.choose_spec (hmem_ub x.val x.property)).1 hp x.val
      (Classical.choose_spec (hmem_ub x.val x.property)).2 hx
  have hfin_dom : ∀ {k : ℕ} (xs : Fin k → clPowV K A b₁ Vub),
      ∃ p ∈ c, ∀ i : Fin k, (xs i).val ∈ clPowV K A b₁ p.V := by
    intro k
    induction k with
    | zero => intro _; exact ⟨p₀, hp₀, fun i ↦ i.elim0⟩
    | succ k ihk =>
      intro xs
      obtain ⟨p₁, hp₁, h1⟩ := ihk (fun i : Fin k ↦ xs i.castSucc)
      obtain ⟨p₂, hp₂, h2⟩ := hmem_ub (xs (Fin.last k)).val (xs (Fin.last k)).property
      rcases hc.total hp₁ hp₂ with ⟨hV, _⟩ | ⟨hV, _⟩
      · refine ⟨p₂, hp₂, fun i ↦ Fin.lastCases h2 (fun j ↦ clPowV_mono hV (h1 j)) i⟩
      · refine ⟨p₁, hp₁, fun i ↦ Fin.lastCases (clPowV_mono hV h2) h1 i⟩
  let gUb : clPowV K A b₁ Vub ↪[anPowerBotLang] N :=
    { toFun := gFun
      inj' := fun x y hxy ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom ![x, y]
        rw [hgFun_eq p hp x (hmem 0), hgFun_eq p hp y (hmem 1)] at hxy
        exact Subtype.ext (Subtype.mk.inj (p.g.injective hxy))
      map_fun' := fun {k} fn xs ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom xs
        have hfx : Structure.funMap (L := anPowerBotLang) fn (fun i ↦ (xs i).val) ∈
            clPowV K A b₁ p.V :=
          (clPowV K A b₁ p.V).fun_mem fn (fun i ↦ (xs i).val) hmem
        rw [hgFun_eq p hp _ hfx]
        have hcomp : gFun ∘ xs = p.g ∘ fun i ↦ (⟨(xs i).val, hmem i⟩ : clPowV K A b₁ p.V) :=
          funext fun i ↦ hgFun_eq p hp (xs i) (hmem i)
        rw [hcomp]
        exact p.g.map_fun fn (fun i ↦ ⟨(xs i).val, hmem i⟩)
      map_rel' := fun {k} rel xs ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom xs
        have hcomp : gFun ∘ xs = p.g ∘ fun i ↦ (⟨(xs i).val, hmem i⟩ : clPowV K A b₁ p.V) :=
          funext fun i ↦ hgFun_eq p hp (xs i) (hmem i)
        rw [hcomp]
        exact p.g.map_rel rel (fun i ↦ ⟨(xs i).val, hmem i⟩) }
  have hgUb_eq : ∀ (p : InnerExt K A f b₁ b₁') (_ : p ∈ c)
      (x : clPowV K A b₁ Vub) (hx : x.val ∈ clPowV K A b₁ p.V),
      gUb x = p.g ⟨x.val, hx⟩ := hgFun_eq
  let pub : InnerExt K A f b₁ b₁' :=
    { V := Vub
      g := gUb
      agree_A := fun a ↦
        (hgUb_eq p₀ hp₀ ⟨a.val, Substructure.subset_closure (Or.inl a.property)⟩
          (Substructure.subset_closure (Or.inl a.property))).trans (p₀.agree_A a)
      agree_pow := fun r ↦ by
        rcases Set.mem_iUnion₂.mp r.property with ⟨p, hp, hrp⟩
        exact (hgUb_eq p hp ⟨mPowK K r.val b₁, Substructure.subset_closure
            (Or.inr ⟨r.val, r.property, rfl⟩)⟩
          (Substructure.subset_closure (Or.inr ⟨r.val, hrp, rfl⟩))).trans
              (p.agree_pow ⟨r.val, hrp⟩) }
  exact ⟨pub, fun p hp ↦ ⟨hV_le p hp, fun x ↦ hgUb_eq p hp _ x.property⟩⟩

private lemma innerExt_cut_eq {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [M ⊨ anPowerTheory K] [N ⊨ anPowerTheory K]
    {A : (anPowerLang K).Substructure M} {f : A ↪[anPowerLang K] N}
    {b₁ : M} {b₁' : N} (hb₁_pos : mLt (mConst 0) b₁) (hb₁'_pos : mLt (mConst 0) b₁')
    (hb₁_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b₁ a)
    (hcut_lt : ∀ a : A, mLt a.val b₁ ↔ mLt (f a) b₁')
    (hcut_gt : ∀ a : A, mLt b₁ a.val ↔ mLt b₁' (f a))
    (m : InnerExt K A f b₁ b₁') {r : K} (hrV : r ∉ m.V) :
    ∀ x : clPowV K A b₁ m.V,
      (mLe x.val (mPowK K r b₁) ↔ mLe (m.g x) (mPowK K r b₁')) ∧
      (mLe (mPowK K r b₁) x.val ↔ mLe (mPowK K r b₁') (m.g x)) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have _ : N ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hb₁_notMem : b₁ ∉ A := fun h ↦ hb₁_val b₁ h hb₁_pos.2.symm (anBotArchEq_refl b₁)
  have h0A : mConst (N := M) 0 ∈ A := substructure_mConst_mem (substructureToBot (K := K) A) 0
  let y : M := mPowK K r b₁
  let y' : N := mPowK K r b₁'
  have hy_pos : (0 : M) < y := mPowK_pos r hb₁_pos
  have hy'_pos : (0 : N) < y' := mPowK_pos r hb₁'_pos
  intro x
  rcases le_or_gt x.val (0 : M) with hx_nonpos | hx_pos
  · have hgx_nonpos : m.g x ≤ (0 : N) := by
      have h := (subEmb_mLe_iff m.g x ⟨mConst 0, substructure_mConst_mem _ 0⟩).mpr hx_nonpos
      rwa [subEmb_mConst m.g 0] at h
    have h1 : x.val < y := lt_of_le_of_lt hx_nonpos hy_pos
    have h2 : m.g x < y' := lt_of_le_of_lt hgx_nonpos hy'_pos
    exact ⟨⟨fun _ ↦ h2.le, fun _ ↦ h1.le⟩,
      ⟨fun h ↦ (not_le.mpr h1 h).elim, fun h ↦ (not_le.mpr h2 h).elim⟩⟩
  · obtain ⟨a₁, s, hsV, ha₁_pos, harch⟩ :=
      valGroup_closure_submodule A hb₁_pos hb₁_val m.V x.property hx_pos.ne'
    let z : M := mMul a₁.val (mPowK K s b₁)
    let z' : N := mMul (f a₁) (mPowK K s b₁')
    have hz_mem : z ∈ clPowV K A b₁ m.V :=
      substructure_mMul_mem (clPowV K A b₁ m.V) (Substructure.subset_closure (Or.inl a₁.property))
        (Substructure.subset_closure (Or.inr ⟨s, hsV, rfl⟩))
    have hgz : m.g ⟨z, hz_mem⟩ = z' := by
      rw [subEmb_mMul m.g ⟨a₁.val, Substructure.subset_closure (Or.inl a₁.property)⟩
        ⟨mPowK K s b₁, Substructure.subset_closure (Or.inr ⟨s, hsV, rfl⟩)⟩,
        m.agree_A a₁, m.agree_pow ⟨s, hsV⟩]
    obtain ⟨C₁, hC₁, hle1⟩ := harch.1
    obtain ⟨C₂, hC₂, hle2⟩ := harch.2
    let C : ℝ := max C₁ C₂ + 1
    have hC_gt1 : 1 < C := by
      dsimp only [C]; linarith [le_max_left C₁ C₂]
    have hC_pos : 0 < C := zero_lt_one.trans hC_gt1
    have hz_pos : (0 : M) < z := mul_pos ha₁_pos (mPowK_pos s hb₁_pos)
    have hx_lt_Cz : x.val < mConst C * z := by
      change mAbs x.val ≤ mConst C₁ * mAbs z at hle1
      rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hx_pos, abs_of_pos hz_pos] at hle1
      have hltC : mConst (N := M) C₁ < mConst C :=
        (mConst_lt_iff C₁ C).mpr (by dsimp only [C]; linarith [le_max_left C₁ C₂])
      exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_right hltC hz_pos)
    have hCinv_lt_x : mConst C⁻¹ * z < x.val := by
      change mAbs z ≤ mConst C₂ * mAbs x.val at hle2
      rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hz_pos, abs_of_pos hx_pos] at hle2
      have hltC : mConst (N := M) C₂ < mConst C :=
        (mConst_lt_iff C₂ C).mpr (by dsimp only [C]; linarith [le_max_right C₁ C₂])
      have h1 : z < mConst C * x.val :=
        lt_of_le_of_lt hle2 (mul_lt_mul_of_pos_right hltC hx_pos)
      have hCM : (0 : M) < mConst C := (mConst_lt_iff 0 C).mpr hC_pos
      rw [mConst_inv]
      exact (inv_mul_lt_iff₀ hCM).mpr h1
    have hgx_lt_Cz' : m.g x < mConst C * z' := by
      have h := (subEmb_mLt_iff m.g x ⟨mMul (mConst C) z,
        substructure_mMul_mem _ (substructure_mConst_mem _ C) hz_mem⟩).mpr hx_lt_Cz
      rw [subEmb_mMul m.g ⟨mConst C, substructure_mConst_mem _ C⟩ ⟨z, hz_mem⟩,
        subEmb_mConst m.g C, hgz] at h
      exact h
    have hCinv_lt_gx : mConst C⁻¹ * z' < m.g x := by
      have h := (subEmb_mLt_iff m.g ⟨mMul (mConst C⁻¹) z,
        substructure_mMul_mem _ (substructure_mConst_mem _ C⁻¹) hz_mem⟩ x).mpr hCinv_lt_x
      rw [subEmb_mMul m.g ⟨mConst C⁻¹, substructure_mConst_mem _ C⁻¹⟩ ⟨z, hz_mem⟩,
        subEmb_mConst m.g C⁻¹, hgz] at h
      exact h
    have hfa₁_pos : mLt (mConst 0) (f a₁) := by
      have h := (subEmb_mLt_iff (embeddingToBot f) ⟨mConst 0, h0A⟩ a₁).mpr ha₁_pos
      rwa [subEmb_mConst (embeddingToBot f) 0] at h
    have hrs_ne : r.val ≠ s.val := fun h ↦ hrV (Subtype.ext h ▸ hsV)
    have hcmp : ∀ D : ℝ, 0 < D →
        (mLt (mConst D * z) y ∧ mLt (mConst D * z') y') ∨
        (mLt y (mConst D * z) ∧ mLt y' (mConst D * z')) := by
      intro D hD
      rcases lt_or_gt_of_ne hrs_ne with hlt_rs | hgt_rs
      · let u : K := (s - r)⁻¹
        let wA : A := ⟨mMul (mConst (D⁻¹ ^ u.val)) (mPowK K u (mInv a₁.val)),
          substructure_mMul_mem (substructureToBot (K := K) A)
            (substructure_mConst_mem _ _)
            (substructure_mem_mPowK A u
              (substructure_mInv_mem (substructureToBot (K := K) A) a₁.property))⟩
        have hfwA : f wA = mMul (mConst (D⁻¹ ^ u.val)) (mPowK K u (mInv (f a₁))) := by
          change (embeddingToBot f) ⟨mMul (mConst (D⁻¹ ^ u.val)) (mPowK K u (mInv a₁.val)), _⟩ = _
          rw [subEmb_mMul (embeddingToBot f)
            ⟨mConst (D⁻¹ ^ u.val), substructure_mConst_mem _ _⟩
            ⟨mPowK K u (mInv a₁.val), substructure_mem_mPowK A u
              (substructure_mInv_mem (substructureToBot (K := K) A) a₁.property)⟩,
            subEmb_mConst (embeddingToBot f)]
          congr 1
          change f ⟨mPowK K u (mInv a₁.val), _⟩ = _
          rw [subEmb_mPowK f u ⟨mInv a₁.val,
            substructure_mInv_mem (substructureToBot (K := K) A) a₁.property⟩]
          congr 1
          exact subEmb_mInv (embeddingToBot f) a₁
        obtain ⟨hiffM, hneM'⟩ := pow_cmp_lt_of_lt hlt_rs hD ha₁_pos hb₁_pos
        obtain ⟨hiffN, hneN'⟩ := pow_cmp_lt_of_lt hlt_rs hD hfa₁_pos hb₁'_pos
        rw [← hfwA] at hiffN hneN'
        have hne_w : b₁ ≠ wA.val := fun h ↦ hb₁_notMem (h ▸ wA.property)
        rcases lt_or_gt_of_ne hne_w with hlt_b | hgt_b
        · exact Or.inl ⟨hiffM.mpr hlt_b, hiffN.mpr ((hcut_gt wA).mp hlt_b)⟩
        · have hnotM : ¬ mLt (mConst D * z) y := fun h ↦
            not_lt.mpr hgt_b.le (hiffM.mp h)
          have hnotN : ¬ mLt (mConst D * z') y' := fun h ↦
            (hiffN.mp h).2 (mLe_antisymm (hiffN.mp h).1 ((hcut_lt wA).mp hgt_b).1)
          exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hnotM) (fun h ↦ hne_w (hneM' h)),
            lt_of_le_of_ne (not_lt.mp hnotN) (fun h ↦ ((hcut_lt wA).mp hgt_b).2 (hneN' h).symm)⟩
      · let u : K := (r - s)⁻¹
        let wA : A := ⟨mMul (mConst (D ^ u.val)) (mPowK K u a₁.val),
          substructure_mMul_mem (substructureToBot (K := K) A)
            (substructure_mConst_mem _ _) (substructure_mem_mPowK A u a₁.property)⟩
        have hfwA : f wA = mMul (mConst (D ^ u.val)) (mPowK K u (f a₁)) := by
          change (embeddingToBot f) ⟨mMul (mConst (D ^ u.val)) (mPowK K u a₁.val), _⟩ = _
          rw [subEmb_mMul (embeddingToBot f) ⟨mConst (D ^ u.val), substructure_mConst_mem _ _⟩
            ⟨mPowK K u a₁.val, substructure_mem_mPowK A u a₁.property⟩,
            subEmb_mConst (embeddingToBot f)]
          congr 1; exact subEmb_mPowK f u a₁
        obtain ⟨hiffM, hneM'⟩ := pow_cmp_lt_of_gt hgt_rs hD ha₁_pos hb₁_pos
        obtain ⟨hiffN, hneN'⟩ := pow_cmp_lt_of_gt hgt_rs hD hfa₁_pos hb₁'_pos
        rw [← hfwA] at hiffN hneN'
        have hne_w : wA.val ≠ b₁ := fun h ↦ hb₁_notMem (h ▸ wA.property)
        rcases lt_or_gt_of_ne hne_w with hlt_b | hgt_b
        · exact Or.inl ⟨hiffM.mpr hlt_b, hiffN.mpr ((hcut_lt wA).mp hlt_b)⟩
        · have hnotM : ¬ mLt (mConst D * z) y := fun h ↦
            not_lt.mpr hgt_b.le (hiffM.mp h)
          have hnotN : ¬ mLt (mConst D * z') y' := fun h ↦
            (hiffN.mp h).2 (mLe_antisymm (hiffN.mp h).1 ((hcut_gt wA).mp hgt_b).1)
          exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hnotM) (fun h ↦ hne_w (hneM' h).symm),
            lt_of_le_of_ne (not_lt.mp hnotN) (fun h ↦ ((hcut_gt wA).mp hgt_b).2 (hneN' h))⟩
    rcases hcmp C hC_pos with ⟨hCzM, hCzN⟩ | ⟨hyCzM, _⟩
    · have hxM : x.val < y := lt_trans hx_lt_Cz hCzM
      have hxN : m.g x < y' := lt_trans hgx_lt_Cz' hCzN
      exact ⟨⟨fun _ ↦ hxN.le, fun _ ↦ hxM.le⟩,
        ⟨fun h ↦ (not_le.mpr hxM h).elim, fun h ↦ (not_le.mpr hxN h).elim⟩⟩
    · rcases hcmp C⁻¹ (inv_pos.mpr hC_pos) with ⟨hloM, _⟩ | ⟨hhiM, hhiN⟩
      · exfalso
        have hyz : AnBotArchEq y z := by
          refine ⟨⟨C, hC_pos, ?_⟩, ⟨C, hC_pos, ?_⟩⟩
          · change mAbs y ≤ mConst C * mAbs z
            rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hy_pos, abs_of_pos hz_pos]
            exact hyCzM.1
          · change mAbs z ≤ mConst C * mAbs y
            rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hz_pos, abs_of_pos hy_pos]
            have hCM : (0 : M) < mConst C := (mConst_lt_iff 0 C).mpr hC_pos
            have h1 : mInv (mConst C) * z < y := by rw [← mConst_inv]; exact hloM
            change (mConst C)⁻¹ * z < y at h1
            exact ((inv_mul_lt_iff₀ hCM).mp h1).le
        have h2 := anBotArchEq_mul hyz (anBotArchEq_refl (mPowK K (-s) b₁))
        have hL : mMul y (mPowK K (-s) b₁) = mPowK K (r - s) b₁ := by
          rw [← mPowK_add_exp r (-s) hb₁_pos, sub_eq_add_neg]
        have hR : mMul z (mPowK K (-s) b₁) = a₁.val := by
          rw [mMul_assoc, ← mPowK_add_exp s (-s) hb₁_pos, add_neg_cancel,
            mPowK_zero hb₁_pos, mMul_comm, mOne_mul]
        rw [hL, hR] at h2
        have hrs_ne' : r - s ≠ 0 :=
          sub_ne_zero.mpr (fun h ↦ hrs_ne (congrArg (Subtype.val : K → ℝ) h))
        have h3 := anBotArchEq_mPowK (r - s)⁻¹ (mPowK_pos (r - s) hb₁_pos) ha₁_pos h2
        rw [← mPowK_mul_exp (r - s)⁻¹ (r - s) hb₁_pos, inv_mul_cancel₀ hrs_ne',
          mPowK_one hb₁_pos] at h3
        exact hb₁_val (mPowK K (r - s)⁻¹ a₁.val) (substructure_mem_mPowK A _ a₁.property)
          (mPowK_pos (r - s)⁻¹ ha₁_pos).2.symm h3
      · have hyM : y < x.val := lt_trans hhiM hCinv_lt_x
        have hyN : y' < m.g x := lt_trans hhiN hCinv_lt_gx
        exact ⟨⟨fun h ↦ (not_le.mpr hyM h).elim, fun h ↦ (not_le.mpr hyN h).elim⟩,
          ⟨fun _ ↦ hyN.le, fun _ ↦ hyM.le⟩⟩

/-- **Non-Valuative Power-Orbit Extension**: given `M, N ⊨ anPowerTheory K`, an `L_K`-substructure
`A ≤ M`, `f : A ↪[L_K] N`, and `b₁ ∈ M, b₁' ∈ N` with `0 < b₁`, `v(b₁) ∉ v(A)`, and `b₁, b₁'`
realizing the exact same order cut over `A`, `A` extends to an `L_K`-substructure `A_K` with
carrier `cl_{L₀}(A ∪ {b₁^r | r ∈ K})` and `f` extends to `g_K : A_K ↪[L_K] N` sending
`b₁^r ↦ (b₁')^r` for all `r : K`. -/
theorem exists_anPowerK_extension_over_substructure {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [M ⊨ anPowerTheory K] [N ⊨ anPowerTheory K]
    (A : (anPowerLang K).Substructure M) (f : A ↪[anPowerLang K] N)
    (b₁ : M) (b₁' : N) (hb₁_pos : mLt (mConst 0) b₁)
    (hb₁_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b₁ a)
    (hcut_le : ∀ a : A, mLe a.val b₁ ↔ mLe (f a) b₁')
    (hcut_ge : ∀ a : A, mLe b₁ a.val ↔ mLe b₁' (f a)) :
    ∃ (A_K : (anPowerLang K).Substructure M) (g_K : A_K ↪[anPowerLang K] N),
      (A_K : Set M) =
        (Substructure.closure anPowerBotLang
          ((A : Set M) ∪ Set.range (fun r : K ↦ mPowK K r b₁)) : Set M) ∧
      (∀ a : A, ∃ ha : a.val ∈ A_K, g_K ⟨a.val, ha⟩ = f a) ∧
      (∀ r : K, ∃ hr : mPowK K r b₁ ∈ A_K, g_K ⟨mPowK K r b₁, hr⟩ = mPowK K r b₁') := by
  classical
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have _ : N ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have hb₁_notMem : b₁ ∉ A := fun h ↦ hb₁_val b₁ h hb₁_pos.2.symm (anBotArchEq_refl b₁)
  have hcut_lt : ∀ a : A, mLt a.val b₁ ↔ mLt (f a) b₁' := fun a ↦ by
    have hne : a.val ≠ b₁ := fun h ↦ hb₁_notMem (h ▸ a.property)
    have hne' : f a ≠ b₁' := fun h ↦ by
      have h1 : mLe a.val b₁ := (hcut_le a).mpr (h ▸ mLe_refl _)
      have h2 : mLe b₁ a.val := (hcut_ge a).mpr (h ▸ mLe_refl _)
      exact hne (mLe_antisymm h1 h2)
    exact ⟨fun h ↦ ⟨(hcut_le a).mp h.1, hne'⟩, fun h ↦ ⟨(hcut_le a).mpr h.1, hne⟩⟩
  have hcut_gt : ∀ a : A, mLt b₁ a.val ↔ mLt b₁' (f a) := fun a ↦ by
    have hne : b₁ ≠ a.val := fun h ↦ hb₁_notMem (h.symm ▸ a.property)
    have hne' : b₁' ≠ f a := fun h ↦ by
      have h1 : mLe a.val b₁ := (hcut_le a).mpr (h ▸ mLe_refl _)
      have h2 : mLe b₁ a.val := (hcut_ge a).mpr (h ▸ mLe_refl _)
      exact hne (mLe_antisymm h2 h1)
    exact ⟨fun h ↦ ⟨(hcut_ge a).mp h.1, hne'⟩, fun h ↦ ⟨(hcut_ge a).mpr h.1, hne⟩⟩
  have h0A : mConst (N := M) 0 ∈ A := substructure_mConst_mem (substructureToBot (K := K) A) 0
  have hb₁'_pos : mLt (mConst 0) b₁' := by
    have h := (hcut_lt ⟨mConst 0, h0A⟩).mp hb₁_pos
    have hf0 : f ⟨mConst 0, h0A⟩ = mConst 0 := subEmb_mConst (embeddingToBot f) 0
    rwa [hf0] at h
  have hcl_bot : clPowV K A b₁ ⊥ = substructureToBot (K := K) A := by
    refine Substructure.closure_eq_of_le ?_ (Substructure.subset_closure.trans
      (Substructure.closure_mono Set.subset_union_left))
    rintro z (hzA | ⟨r, hr, rfl⟩)
    · exact hzA
    · have hr0 : r = 0 := (Submodule.mem_bot ℚ).mp hr
      dsimp only
      rw [hr0, mPowK_zero hb₁_pos]
      exact substructure_mConst_mem (substructureToBot (K := K) A) 1
  let base : InnerExt K A f b₁ b₁' :=
    { V := ⊥
      g := (embeddingToBot f).comp
        { toFun := fun x ↦ ⟨x.val, hcl_bot.le x.property⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_fun' := fun _ _ ↦ rfl
          map_rel' := fun _ _ ↦ Iff.rfl }
      agree_A := fun _ ↦ rfl
      agree_pow := fun r ↦ by
        have hr0 : r.val = 0 := (Submodule.mem_bot ℚ).mp r.property
        have h1 : (⟨mPowK K r.val b₁, hcl_bot.le
            (Substructure.subset_closure (Or.inr ⟨r.val, r.property, rfl⟩))⟩ :
            substructureToBot (K := K) A) =
            ⟨mConst 1, substructure_mConst_mem (substructureToBot (K := K) A) 1⟩ :=
          Subtype.ext (by change mPowK K r.val b₁ = mConst 1; rw [hr0, mPowK_zero hb₁_pos])
        exact (congrArg (embeddingToBot f) h1).trans (by
          rw [subEmb_mConst (embeddingToBot f) 1, hr0, mPowK_zero hb₁'_pos]) }
  have _ : Nonempty (InnerExt K A f b₁ b₁') := ⟨base⟩
  obtain ⟨m, hm_max⟩ := zorn_le_nonempty (innerExt_chain_bddAbove A f b₁ b₁')
  -- Step 2: Prove `m.V = ⊤` by contradiction using `innerExt_cut_eq` + cut embedding.
  have hm_top : m.V = ⊤ := by
    by_contra hne_top
    have hex_r : ∃ r : K, r ∉ m.V := by
      by_contra hall
      push Not at hall
      exact hne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨r, hrV⟩ := hex_r
    let y : M := mPowK K r b₁
    let y' : N := mPowK K r b₁'
    have hcut_y := innerExt_cut_eq hb₁_pos hb₁'_pos hb₁_val hcut_lt hcut_gt m hrV
    obtain ⟨g', hg'_ext, hg'_y⟩ :=
      anBot_oMinimal_cut_embedding (clPowV K A b₁ m.V) m.g y y'
        (fun x ↦ (hcut_y x).1) (fun x ↦ (hcut_y x).2)
    let V' : Submodule ℚ K := m.V ⊔ (ℚ ∙ r)
    let B' : anPowerBotLang.Substructure M :=
      Substructure.closure anPowerBotLang ((clPowV K A b₁ m.V : Set M) ∪ {y})
    let W' : Submodule ℚ K :=
      { carrier := {t : K | ∃ ht : mPowK K t b₁ ∈ B', g' ⟨mPowK K t b₁, ht⟩ = mPowK K t b₁'}
        zero_mem' := by
          have hmem : mPowK K 0 b₁ ∈ B' := by
            rw [mPowK_zero hb₁_pos]; exact substructure_mConst_mem B' 1
          refine ⟨hmem, ?_⟩
          have h1 : (⟨mPowK K 0 b₁, hmem⟩ : B') =
              ⟨mConst 1, substructure_mConst_mem B' 1⟩ := Subtype.ext (mPowK_zero hb₁_pos)
          rw [h1, subEmb_mConst g' 1, mPowK_zero hb₁'_pos]
        add_mem' := fun {t₁ t₂} ⟨h₁, hg₁⟩ ⟨h₂, hg₂⟩ ↦ by
          have hmem : mPowK K (t₁ + t₂) b₁ ∈ B' := by
            rw [mPowK_add_exp t₁ t₂ hb₁_pos]; exact substructure_mMul_mem B' h₁ h₂
          refine ⟨hmem, ?_⟩
          have heq : (⟨mPowK K (t₁ + t₂) b₁, hmem⟩ : B') =
              ⟨mMul (mPowK K t₁ b₁) (mPowK K t₂ b₁), substructure_mMul_mem B' h₁ h₂⟩ :=
            Subtype.ext (mPowK_add_exp t₁ t₂ hb₁_pos)
          rw [heq, subEmb_mMul g' ⟨mPowK K t₁ b₁, h₁⟩ ⟨mPowK K t₂ b₁, h₂⟩, hg₁, hg₂,
            mPowK_add_exp t₁ t₂ hb₁'_pos]
        smul_mem' := fun q {t} ⟨ht, hgt⟩ ↦ by
          have hmem : mPowK K (q • t) b₁ ∈ B' := by
            rw [mPowK_smul_exp q t hb₁_pos]; exact substructure_mPow_mem B' q ht
          refine ⟨hmem, ?_⟩
          have heq : (⟨mPowK K (q • t) b₁, hmem⟩ : B') =
              ⟨mPow q (mPowK K t b₁), substructure_mPow_mem B' q ht⟩ :=
            Subtype.ext (mPowK_smul_exp q t hb₁_pos)
          rw [heq, subEmb_mPow g' q ⟨mPowK K t b₁, ht⟩, hgt, mPowK_smul_exp q t hb₁'_pos] }
    have hV'_le_W' : V' ≤ W' := by
      refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem r W').mpr ?_)
      · intro s hs
        refine ⟨Substructure.subset_closure
          (Or.inl (Substructure.subset_closure (Or.inr ⟨s, hs, rfl⟩))), ?_⟩
        rw [hg'_ext ⟨mPowK K s b₁, Substructure.subset_closure (Or.inr ⟨s, hs, rfl⟩)⟩]
        exact m.agree_pow ⟨s, hs⟩
      · exact ⟨Substructure.subset_closure (Or.inr rfl), hg'_y⟩
    have hcl_V'_eq : clPowV K A b₁ V' = B' := by
      refine le_antisymm ?_ ?_
      · rw [Substructure.closure_le]
        rintro z (hzA | ⟨t, htV', rfl⟩)
        · exact Substructure.subset_closure (Or.inl (Substructure.subset_closure (Or.inl hzA)))
        · exact (hV'_le_W' htV').1
      · rw [Substructure.closure_le]
        rintro z (hzV | rfl)
        · exact clPowV_mono le_sup_left hzV
        · exact Substructure.subset_closure
            (Or.inr ⟨r, Submodule.mem_sup_right (Submodule.mem_span_singleton_self r), rfl⟩)
    let m' : InnerExt K A f b₁ b₁' :=
      { V := V'
        g := g'.comp
          { toFun := fun x ↦ ⟨x.val, hcl_V'_eq.le x.property⟩
            inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
            map_fun' := fun _ _ ↦ rfl
            map_rel' := fun _ _ ↦ Iff.rfl }
        agree_A := fun a ↦
          (hg'_ext ⟨a.val, Substructure.subset_closure (Or.inl a.property)⟩).trans (m.agree_A a)
        agree_pow := fun t ↦ (hV'_le_W' t.property).2 }
    have hm_le_m' : m ≤ m' := ⟨le_sup_left, fun x ↦ hg'_ext x⟩
    obtain ⟨hV_back, _⟩ := hm_max hm_le_m'
    exact hrV (hV_back (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r)))
  -- Step 3: Lift `(clPowV K A b₁ m.V, m.g)` at `m.V = ⊤` to an `L_K`-substructure and embedding.
  have hvg_top : ∀ x : clPowV K A b₁ m.V, mLt (mConst 0) x.val →
      ∃ (a : A) (y : M), mLt (mConst 0) a.val ∧ mLt (mConst 0) y ∧
        AnBotArchEq x.val (mMul a.val y) ∧
        (∃ hy : y ∈ clPowV K A b₁ m.V, ∀ t : K, ∃ hyt : mPowK K t y ∈ clPowV K A b₁ m.V,
          m.g ⟨mPowK K t y, hyt⟩ = mPowK K t (m.g ⟨y, hy⟩)) := by
    intro x hx_pos
    obtain ⟨a₁, s, hsV, ha₁_pos, harch⟩ :=
      valGroup_closure_submodule A hb₁_pos hb₁_val m.V x.property hx_pos.2.symm
    have hts : ∀ t : K, t * s ∈ m.V := fun t ↦ hm_top.symm ▸ trivial
    refine ⟨a₁, mPowK K s b₁, ha₁_pos, mPowK_pos s hb₁_pos, harch,
      Substructure.subset_closure (Or.inr ⟨s, hsV, rfl⟩), fun t ↦ ?_⟩
    have hmem : mPowK K t (mPowK K s b₁) ∈ clPowV K A b₁ m.V := by
      rw [← mPowK_mul_exp t s hb₁_pos]
      exact Substructure.subset_closure (Or.inr ⟨t * s, hts t, rfl⟩)
    refine ⟨hmem, ?_⟩
    have heq : (⟨mPowK K t (mPowK K s b₁), hmem⟩ : clPowV K A b₁ m.V) =
        ⟨mPowK K (t * s) b₁, Substructure.subset_closure (Or.inr ⟨t * s, hts t, rfl⟩)⟩ :=
      Subtype.ext (mPowK_mul_exp t s hb₁_pos).symm
    rw [heq, m.agree_pow ⟨t * s, hts t⟩, m.agree_pow ⟨s, hsV⟩, mPowK_mul_exp t s hb₁'_pos]
  obtain ⟨hpow_top, hmap_top⟩ := liftSubstructure_of_valGroup A f (clPowV K A b₁ m.V)
    (fun z hz ↦ Substructure.subset_closure (Or.inl hz)) m.g m.agree_A hvg_top
  refine ⟨liftSubstructureFromBot (clPowV K A b₁ m.V) hpow_top,
    liftEmbeddingFromBot hpow_top m.g hmap_top, ?_, ?_, ?_⟩
  · change (clPowV K A b₁ m.V : Set M) = _
    dsimp only [clPowV]
    rw [hm_top, Submodule.top_coe, Set.image_univ]
  · intro a
    exact ⟨Substructure.subset_closure (Or.inl a.property), m.agree_A a⟩
  · intro r
    have hrV : r ∈ m.V := hm_top.symm ▸ trivial
    exact ⟨Substructure.subset_closure (Or.inr ⟨r, hrV, rfl⟩), m.agree_pow ⟨r, hrV⟩⟩

private structure OuterExt (K : Subfield ℝ) {M N : Type*}
    [(anPowerLang K).Structure M] [(anPowerLang K).Structure N]
    (S : (anPowerLang K).Substructure M) (f₀ : S ↪[anPowerLang K] N) where
  A : (anPowerLang K).Substructure M
  f : A ↪[anPowerLang K] N
  le_A : S ≤ A
  agree_S : ∀ x : S, f ⟨x.val, le_A x.property⟩ = f₀ x

private instance {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [(anPowerLang K).Structure N]
    {S : (anPowerLang K).Substructure M} {f₀ : S ↪[anPowerLang K] N} :
    Preorder (OuterExt K S f₀) where
  le p q := ∃ hA : p.A ≤ q.A, ∀ x : p.A, q.f ⟨x.val, hA x.property⟩ = p.f x
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨h12, hf12⟩ ⟨h23, hf23⟩ ↦
    ⟨h12.trans h23, fun x ↦ (hf23 ⟨x.val, h12 x.property⟩).trans (hf12 x)⟩

private lemma outerExt_chain_bddAbove {K : Subfield ℝ} {M N : Type*}
    [(anPowerLang K).Structure M] [(anPowerLang K).Structure N]
    (S : (anPowerLang K).Substructure M) (f₀ : S ↪[anPowerLang K] N) :
    ∀ c : Set (OuterExt K S f₀), IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
  classical
  intro c hc ⟨p₀, hp₀⟩
  have hfin_dom : ∀ {k : ℕ} (xs : Fin k → M),
      (∀ i : Fin k, xs i ∈ ⋃ p ∈ c, (p.A : Set M)) →
      ∃ p ∈ c, ∀ i : Fin k, xs i ∈ p.A := by
    intro k
    induction k with
    | zero => intro _ _; exact ⟨p₀, hp₀, fun i ↦ i.elim0⟩
    | succ k ihk =>
      intro xs hxs
      obtain ⟨p₁, hp₁, h1⟩ := ihk (fun i : Fin k ↦ xs i.castSucc) (fun i ↦ hxs i.castSucc)
      rcases Set.mem_iUnion₂.mp (hxs (Fin.last k)) with ⟨p₂, hp₂, h2⟩
      rcases hc.total hp₁ hp₂ with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact ⟨p₂, hp₂, fun i ↦ Fin.lastCases h2 (fun j ↦ hA (h1 j)) i⟩
      · exact ⟨p₁, hp₁, fun i ↦ Fin.lastCases (hA h2) h1 i⟩
  let Aub : (anPowerLang K).Substructure M :=
    { carrier := ⋃ p ∈ c, (p.A : Set M)
      fun_mem := fun {k} fn xs hxs ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom xs hxs
        exact Set.mem_biUnion hp (p.A.fun_mem fn xs hmem) }
  have hagree : ∀ (p q : OuterExt K S f₀), p ∈ c → q ∈ c →
      ∀ (x : M) (hxp : x ∈ p.A) (hxq : x ∈ q.A), p.f ⟨x, hxp⟩ = q.f ⟨x, hxq⟩ := by
    intro p q hp hq x hxp hxq
    rcases hc.total hp hq with ⟨_, hf⟩ | ⟨_, hf⟩
    · exact (hf ⟨x, hxp⟩).symm
    · exact hf ⟨x, hxq⟩
  let fFun : Aub → N := fun x ↦
    let h := Set.mem_iUnion₂.mp x.property
    let p := Classical.choose h
    let hp := Classical.choose_spec h
    p.f ⟨x.val, hp.2⟩
  have hfFun_eq : ∀ (p : OuterExt K S f₀) (_ : p ∈ c) (x : Aub) (hx : x.val ∈ p.A),
      fFun x = p.f ⟨x.val, hx⟩ := fun p hp x hx ↦
    hagree _ p (Classical.choose_spec (Set.mem_iUnion₂.mp x.property)).1 hp x.val
      (Classical.choose_spec (Set.mem_iUnion₂.mp x.property)).2 hx
  let fUb : Aub ↪[anPowerLang K] N :=
    { toFun := fFun
      inj' := fun x y hxy ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom ![x.val, y.val]
          (fun i ↦ match i with | 0 => x.property | 1 => y.property)
        rw [hfFun_eq p hp x (hmem 0), hfFun_eq p hp y (hmem 1)] at hxy
        exact Subtype.ext (Subtype.mk.inj (p.f.injective hxy))
      map_fun' := fun {k} fn xs ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom (fun i ↦ (xs i).val) (fun i ↦ (xs i).property)
        have hfx : Structure.funMap (L := anPowerLang K) fn (fun i ↦ (xs i).val) ∈ p.A :=
          p.A.fun_mem fn (fun i ↦ (xs i).val) hmem
        rw [hfFun_eq p hp _ hfx]
        have hcomp : fFun ∘ xs = p.f ∘ fun i ↦ (⟨(xs i).val, hmem i⟩ : p.A) :=
          funext fun i ↦ hfFun_eq p hp (xs i) (hmem i)
        rw [hcomp]
        exact p.f.map_fun fn (fun i ↦ ⟨(xs i).val, hmem i⟩)
      map_rel' := fun {k} rel xs ↦ by
        obtain ⟨p, hp, hmem⟩ := hfin_dom (fun i ↦ (xs i).val) (fun i ↦ (xs i).property)
        have hcomp : fFun ∘ xs = p.f ∘ fun i ↦ (⟨(xs i).val, hmem i⟩ : p.A) :=
          funext fun i ↦ hfFun_eq p hp (xs i) (hmem i)
        rw [hcomp]
        exact p.f.map_rel rel (fun i ↦ ⟨(xs i).val, hmem i⟩) }
  have hfUb_eq : ∀ (p : OuterExt K S f₀) (_ : p ∈ c) (x : Aub) (hx : x.val ∈ p.A),
      fUb x = p.f ⟨x.val, hx⟩ := hfFun_eq
  let pub : OuterExt K S f₀ :=
    { A := Aub
      f := fUb
      le_A := fun z hz ↦ Set.mem_biUnion hp₀ (p₀.le_A hz)
      agree_S := fun x ↦
        (hfUb_eq p₀ hp₀ ⟨x.val, Set.mem_biUnion hp₀ (p₀.le_A x.property)⟩
            (p₀.le_A x.property)).trans
          (p₀.agree_S x) }
  exact ⟨pub, fun p hp ↦ ⟨fun z hz ↦ Set.mem_biUnion hp hz, fun x ↦ hfUb_eq p hp _ x.property⟩⟩

/-- **Embedding Extension Theorem for $\mathbb{R}_{\mathrm{an}}^K$**: for every `K : Subfield ℝ`,
models `M, N` of `anPowerTheory K` in `Type 0`, substructure `S ≤ M`, and `L_K`-embedding
`f₀ : S ↪ N`, there exist an elementary extension `e : N ↪ₑ N*` and a full `L_K`-embedding
`g : M ↪ N*` extending `e ∘ f₀` on `S`. -/
theorem exists_anPowerK_embedding_extend (K : Subfield ℝ)
    (M N : (anPowerTheory K).ModelType.{0, 0, 0})
    (S : (anPowerLang K).Substructure M) (f₀ : S ↪[anPowerLang K] N) :
    ∃ (N' : Type 0) (_ : (anPowerLang K).Structure N') (e : N ↪ₑ[anPowerLang K] N')
      (g : M ↪[anPowerLang K] N'), ∀ x : S, g x.val = e (f₀ x) := by
  classical
  let κ : Cardinal.{0} := Order.succ #M
  obtain ⟨N', sN', e, hsat⟩ := (anPowerLang K).exists_elementaryEmbedding_isLambdaSaturated N κ
  have _ : N' ⊨ anPowerTheory K := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (e.map_sentence σ).mp (Theory.realize_sentence_of_mem (anPowerTheory K) hσ)
  let _ : anPowerBotLang.Structure M := (anPowerBotToK K).reduct M
  have _ : (anPowerBotToK K).IsExpansionOn M := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let _ : anPowerBotLang.Structure N' := (anPowerBotToK K).reduct N'
  have _ : (anPowerBotToK K).IsExpansionOn N' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have _ : N' ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  let fStart : S ↪[anPowerLang K] N' := e.toEmbedding.comp f₀
  have _ : Nonempty (OuterExt K S fStart) := ⟨⟨S, fStart, le_rfl, fun _ ↦ rfl⟩⟩
  obtain ⟨m, hm_max⟩ := zorn_le_nonempty (outerExt_chain_bddAbove S fStart)
  -- Show `m.A = ⊤`: otherwise pick `b ∉ m.A` and strictly enlarge via Case 1 or Case 2.
  have hm_all : ∀ b : M, b ∈ m.A := by
    intro b
    by_contra hb
    let B₀ : anPowerBotLang.Substructure M :=
      Substructure.closure anPowerBotLang ((substructureToBot (K := K) m.A : Set M) ∪ {b})
    have hcard : #(↥(substructureToBot (K := K) m.A)) < κ :=
      lt_of_le_of_lt (Cardinal.mk_subtype_le _) (Order.lt_succ #M)
    by_cases hcase : ∀ x ∈ B₀, x ≠ mConst 0 → ∃ a : m.A, a.val ≠ mConst 0 ∧ AnBotArchEq x a.val
    · -- Case 1: no new Archimedean class in `B₀`.
      obtain ⟨b', hcut_le, hcut_ge⟩ :=
        exists_realize_order_cut hsat (substructureToBot (K := K) m.A) hcard (embeddingToBot m.f) b
      obtain ⟨g, hg_ext, _⟩ :=
        anBot_oMinimal_cut_embedding (substructureToBot (K := K) m.A) (embeddingToBot m.f)
          b b' hcut_le hcut_ge
      have hvg1 : ∀ x : B₀, mLt (mConst 0) x.val →
          ∃ (a : m.A) (y : M), mLt (mConst 0) a.val ∧ mLt (mConst 0) y ∧
            AnBotArchEq x.val (mMul a.val y) ∧
            (∃ hy : y ∈ B₀, ∀ t : K, ∃ hyt : mPowK K t y ∈ B₀,
              g ⟨mPowK K t y, hyt⟩ = mPowK K t (g ⟨y, hy⟩)) := by
        intro x hx_pos
        obtain ⟨a, ha_ne, harch⟩ := hcase x.val x.property hx_pos.2.symm
        have ha_abs_mem : mAbs a.val ∈ m.A :=
          substructure_mAbs_mem (substructureToBot (K := K) m.A) a.property
        have ha_abs_pos : mLt (mConst 0) (mAbs a.val) := by
          change (0 : M) < mAbs a.val; rw [mAbs_eq_abs]; exact abs_pos.mpr ha_ne
        have h1pos : mLt (mConst 0) (mConst (N := M) 1) := (mConst_lt_iff 0 1).mpr zero_lt_one
        refine ⟨⟨mAbs a.val, ha_abs_mem⟩, mConst 1, ha_abs_pos, h1pos, ?_,
          substructure_mConst_mem B₀ 1, fun t ↦ ?_⟩
        · rw [mMul_comm, mOne_mul]
          exact anBotArchEq_trans harch (anBotArchEq_abs a.val)
        · have h1pow : mPowK K t (mConst (N := M) 1) = mConst 1 := by
            rw [mPowK_mConst t zero_lt_one, Real.one_rpow]
          have hmem1 : mPowK K t (mConst (N := M) 1) ∈ B₀ := by
            rw [h1pow]; exact substructure_mConst_mem B₀ 1
          refine ⟨hmem1, ?_⟩
          have heq1 : (⟨mPowK K t (mConst 1), hmem1⟩ : B₀) =
              ⟨mConst 1, substructure_mConst_mem B₀ 1⟩ := Subtype.ext h1pow
          exact (congrArg g heq1).trans (by
            rw [subEmb_mConst g 1, mPowK_mConst t zero_lt_one, Real.one_rpow])
      obtain ⟨hpow1, hmap1⟩ := liftSubstructure_of_valGroup m.A m.f B₀
        (fun z hz ↦ Substructure.subset_closure (Or.inl hz)) g hg_ext hvg1
      let m' : OuterExt K S fStart :=
        { A := liftSubstructureFromBot B₀ hpow1
          f := liftEmbeddingFromBot hpow1 g hmap1
          le_A := fun z hz ↦ Substructure.subset_closure (Or.inl (m.le_A hz))
          agree_S := fun x ↦ by
            change g ⟨x.val, Substructure.subset_closure (Or.inl (m.le_A x.property))⟩ = fStart x
            rw [hg_ext ⟨x.val, m.le_A x.property⟩]
            exact m.agree_S x }
      have hm_le : m ≤ m' := ⟨fun z hz ↦ Substructure.subset_closure (Or.inl hz),
        fun x ↦ hg_ext x⟩
      obtain ⟨hback, _⟩ := hm_max hm_le
      exact hb (hback (Substructure.subset_closure (Or.inr rfl)))
    · -- Case 2: some nonzero `x ∈ B₀` has `v(x) ∉ v(m.A)`.
      push Not at hcase
      obtain ⟨x, _, hx_ne, hx_val⟩ := hcase
      let b₁ : M := mAbs x
      have hb₁_pos : mLt (mConst 0) b₁ := by
        change (0 : M) < mAbs x; rw [mAbs_eq_abs]; exact abs_pos.mpr hx_ne
      have hb₁_val : ∀ a ∈ m.A, a ≠ mConst 0 → ¬ AnBotArchEq b₁ a := fun a ha hane harch ↦
        hx_val ⟨a, ha⟩ hane (anBotArchEq_trans (anBotArchEq_abs x) harch)
      obtain ⟨b₁', hcut_le, hcut_ge⟩ :=
        exists_realize_order_cut hsat (substructureToBot (K := K) m.A) hcard (embeddingToBot m.f) b₁
      obtain ⟨A_K, g_K, _, hg_A, hg_pow⟩ :=
        exists_anPowerK_extension_over_substructure m.A m.f b₁ b₁' hb₁_pos hb₁_val hcut_le hcut_ge
      have hmA_le : m.A ≤ A_K := fun z hz ↦ (hg_A ⟨z, hz⟩).1
      let m' : OuterExt K S fStart :=
        { A := A_K
          f := g_K
          le_A := m.le_A.trans hmA_le
          agree_S := fun x ↦ by
            obtain ⟨_, hgx⟩ := hg_A ⟨x.val, m.le_A x.property⟩
            exact hgx.trans (m.agree_S x) }
      have hm_le : m ≤ m' := ⟨hmA_le, fun x ↦ (hg_A x).2⟩
      obtain ⟨hback, _⟩ := hm_max hm_le
      obtain ⟨hb₁_mem, _⟩ := hg_pow 1
      rw [mPowK_one hb₁_pos] at hb₁_mem
      exact hb₁_val b₁ (hback hb₁_mem) hb₁_pos.2.symm (anBotArchEq_refl b₁)
  -- Package `m.f` on `m.A = ⊤` as a full embedding `M ↪[anPowerLang K] N'`.
  let gFull : M ↪[anPowerLang K] N' :=
    { toFun := fun x ↦ m.f ⟨x, hm_all x⟩
      inj' := fun _ _ h ↦ Subtype.mk.inj (m.f.injective h)
      map_fun' := fun fn xs ↦ m.f.map_fun fn (fun i ↦ ⟨xs i, hm_all (xs i)⟩)
      map_rel' := fun rel xs ↦ m.f.map_rel rel (fun i ↦ ⟨xs i, hm_all (xs i)⟩) }
  exact ⟨N', sN', e, gFull, fun x ↦ m.agree_S x⟩

end Real

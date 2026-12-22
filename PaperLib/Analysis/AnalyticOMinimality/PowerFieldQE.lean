module

public import PaperLib.Analysis.AnalyticOMinimality.PowerFieldExtend
public import PaperLib.Analysis.AnalyticOMinimality.StrongOMinimality
public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

/-!
# Quantifier Elimination, O-Minimality, and Polynomial Boundedness for $\mathbb{R}_{\mathrm{an}}^K$

Completes the pure-proof under standard Lean axioms of Miller's theorem
(`Real.miller_analyticPowerField_oMinimal_proof`)
for every subfield `K : Subfield ℝ`:

1. Model completeness, substructure completeness, quantifier elimination, and complement closure
   for existentially definable sets of `realExpansion (anPowerFamily K)`;
2. First-order o-minimality of `realExpansion (anPowerFamily K)` on `ℝ`;
3. Polynomial boundedness and exact exponent field `(K : Set ℝ)` of the induced geometric
   o-minimal structure `toOMinimalStructureOfRealExpansion`.

## Main declarations

- `Real.isModelComplete_anPowerTheory`: model completeness of `anPowerTheory K`.
- `Real.isSubstructureComplete_anPowerTheory`: substructure completeness of `anPowerTheory K`.
- `Real.hasQuantifierElimination_anPowerTheory`: quantifier elimination for `anPowerTheory K`.
- `Real.isExistentialDefinableIn_anPower_compl`: complement closure for existentially definable
  sets in `anPowerFamily K`.
- `Real.isOMinimal_anPower_proof`: first-order o-minimality of `anPowerLang K` on `ℝ`.
- `Real.isPolynomiallyBounded_anPower_proof`: polynomial boundedness of the induced geometric
  o-minimal structure on `ℝ`.
- `Real.definableExponents_anPower_proof`: exact exponent field `(K : Set ℝ)`.
- `Real.miller_analyticPowerField_oMinimal_proof`: complete proof under standard Lean axioms of
  Miller's theorem.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set Cardinal

/-! ### 1. Model Completeness, Substructure Completeness, and Quantifier Elimination -/

/-- Model completeness of `anPowerTheory K` for every subfield `K : Subfield ℝ`. -/
theorem isModelComplete_anPowerTheory (K : Subfield ℝ) : (anPowerTheory K).IsModelComplete := by
  classical
  rw [Theory.isModelComplete_iff_reflect_exs_isQF]
  intro M N f k m θ hθ a hN
  let S : (anPowerLang K).Substructure N :=
    { carrier := Set.range f
      fun_mem := fun {r} fn xs hxs ↦ by
        choose u hu using hxs
        refine ⟨Structure.funMap fn u, ?_⟩
        rw [f.map_fun]
        exact congrArg (Structure.funMap fn) (funext hu) }
  let fInvFun : S → M := fun x ↦ Classical.choose x.property
  have hfInv : ∀ x : S, f (fInvFun x) = x.val := fun x ↦ Classical.choose_spec x.property
  have hfInv_f : ∀ u : M, fInvFun ⟨f u, ⟨u, rfl⟩⟩ = u := fun u ↦ f.injective (hfInv _)
  let fInv : S ↪[anPowerLang K] M :=
    { toFun := fInvFun
      inj' := fun x y h ↦ Subtype.ext ((hfInv x).symm.trans ((congrArg f h).trans (hfInv y)))
      map_fun' := fun {r} fn xs ↦ f.injective <| by
        rw [hfInv, f.map_fun]
        exact congrArg (Structure.funMap fn) (funext fun i ↦ (hfInv (xs i)).symm)
      map_rel' := fun {r} rel xs ↦ by
        have h1 := f.map_rel rel (fInvFun ∘ xs)
        have hcomp : f ∘ (fInvFun ∘ xs) = Subtype.val ∘ xs := funext fun i ↦ hfInv (xs i)
        rw [hcomp] at h1
        exact h1.symm }
  obtain ⟨M', sM', e, g, hg⟩ := exists_anPowerK_embedding_extend K N M S fInv
  obtain ⟨ys, hys⟩ := BoundedFormula.realize_exs.mp hN
  have hys' : θ.Realize (g ∘ f ∘ a) (g ∘ ys) := (hθ.realize_embedding g).mpr hys
  have hcomp_a : g ∘ f ∘ a = e ∘ a := funext fun i ↦
    (hg ⟨f (a i), ⟨a i, rfl⟩⟩).trans (congrArg e (hfInv_f (a i)))
  rw [hcomp_a] at hys'
  exact (e.map_formula θ.exs a).mp (BoundedFormula.realize_exs.mpr ⟨g ∘ ys, hys'⟩)

/-- Substructure completeness of `anPowerTheory K` for every subfield `K : Subfield ℝ`. -/
theorem isSubstructureComplete_anPowerTheory (K : Subfield ℝ) :
    (anPowerTheory K).IsSubstructureComplete := by
  rw [Theory.isSubstructureComplete_iff]
  intro M N S f
  obtain ⟨N', sN', e, g, hg⟩ := exists_anPowerK_embedding_extend K M N S f
  have _ : N' ⊨ anPowerTheory K := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (e.map_sentence σ).mp (Theory.realize_sentence_of_mem (anPowerTheory K) hσ)
  have _ : Nonempty N' := ⟨e (Classical.arbitrary N)⟩
  let gE : M ↪ₑ[anPowerLang K] N' :=
    (isModelComplete_anPowerTheory K).elementaryEmbeddingOfEmbedding g
  rw [isPartialElementaryMap_iff]
  intro n φ x
  have h1 : φ.Realize (Subtype.val ∘ x) ↔ φ.Realize (gE ∘ Subtype.val ∘ x) :=
    (gE.map_formula φ (Subtype.val ∘ x)).symm
  have h2 : φ.Realize (e ∘ f ∘ x) ↔ φ.Realize (f ∘ x) := e.map_formula φ (f ∘ x)
  have hcomp : gE ∘ Subtype.val ∘ x = e ∘ f ∘ x := funext fun i ↦ hg (x i)
  rw [hcomp] at h1
  exact h1.trans h2

/-- Full quantifier elimination for `anPowerTheory K` for every subfield `K : Subfield ℝ`. -/
theorem hasQuantifierElimination_anPowerTheory (K : Subfield ℝ) :
    (anPowerTheory K).HasQuantifierElimination :=
  Theory.hasQuantifierElimination_iff_isSubstructureComplete.mpr
    (isSubstructureComplete_anPowerTheory K)

/-- Existentially definable subsets of `ℝ^n` in `anPowerFamily K` are closed under complement. -/
theorem isExistentialDefinableIn_anPower_compl (K : Subfield ℝ) :
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (anPowerFamily K) S →
        IsExistentialDefinableIn (anPowerFamily K) Sᶜ :=
  hasExistentialDefinableElimination_iff_compl_closed.mp
    (hasExistentialDefinableElimination_of_hasQuantifierElimination
      (hasQuantifierElimination_anPowerTheory K))

/-! ### 2. Elementary Extensions of `ℝ`, Indiscernibility, and First-Order O-Minimality -/

private lemma card_empty_lt_succ_real : (#Empty : Cardinal.{0}) < Order.succ #ℝ := by
  rw [Cardinal.mk_empty]; exact lt_of_le_of_lt bot_le (Order.lt_succ #ℝ)

private lemma mAbs_mConst_eq {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]
    (r : ℝ) : mAbs (mConst (N := N) r) = mConst |r| := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rw [mAbs_eq_abs]
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg ((mConst_le_iff 0 r).mpr hr)]
  · rw [abs_of_neg hr, abs_of_neg ((mConst_lt_iff r 0).mpr hr)]
    exact (mConst_neg r).symm

private lemma elemEmb_eq_mConst {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    (e : ℝ ↪ₑ[anPowerLang K] N) (r : ℝ) : e r = mConst r := by
  have h := e.map_fun (RealExpansionFunc.constSym r) Fin.elim0
  have hcomp : (e : ℝ → N) ∘ (Fin.elim0 : Fin 0 → ℝ) = Fin.elim0 := Subsingleton.elim _ _
  rw [hcomp] at h
  have hbot := (anPowerBotToK K).map_onFunction (M := N) (RealExpansionFunc.constSym r) Fin.elim0
  simp only [anPowerBotToK_onFunction_constSym] at hbot
  exact h.trans hbot

private noncomputable def elemEmbRangeSubstructure {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] (e : ℝ ↪ₑ[anPowerLang K] N) :
    (anPowerLang K).Substructure N where
  carrier := Set.range e
  fun_mem := fun {_} fn xs hxs ↦ by
    classical
    choose u hu using hxs
    refine ⟨Structure.funMap fn u, ?_⟩
    rw [e.map_fun]
    exact congrArg (Structure.funMap fn) (funext hu)

private lemma mem_elemEmbRange_iff {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    (e : ℝ ↪ₑ[anPowerLang K] N) (x : N) :
    x ∈ elemEmbRangeSubstructure e ↔ ∃ r : ℝ, mConst r = x := by
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, (elemEmb_eq_mConst e r).symm⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, elemEmb_eq_mConst e r⟩

private lemma models_anPowerTheory_of_elemEmb {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] (e : ℝ ↪ₑ[anPowerLang K] N) : N ⊨ anPowerTheory K := by
  rw [Theory.model_iff]
  intro σ hσ
  exact (e.map_sentence σ).mp (mem_realExpansionTheory_iff.mp hσ)

private lemma not_archEq_of_pos_infinitesimal {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerBotTheory] (e : ℝ ↪ₑ[anPowerLang K] N) {b : N}
    (hb_pos : mLt (mConst 0) b) (hb_inf : ∀ r : ℝ, 0 < r → mLt b (mConst r)) :
    ∀ x ∈ elemEmbRangeSubstructure e, x ≠ mConst 0 → ¬ AnBotArchEq b x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  intro x hx hx_ne harch
  rcases (mem_elemEmbRange_iff e x).mp hx with ⟨r, rfl⟩
  have hr_ne : r ≠ 0 := fun h ↦ hx_ne (by rw [h])
  obtain ⟨C, hC, hle⟩ := harch.2
  have hb_pos' : (0 : N) < b := hb_pos
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hr_ne
  have hle' : mAbs (mConst r) ≤ mConst C * mAbs b := hle
  rw [mAbs_mConst_eq, mAbs_eq_abs, abs_of_pos hb_pos'] at hle'
  have hlt : b < mConst (|r| / C) := hb_inf (|r| / C) (div_pos hr_abs_pos hC)
  have hCM : (0 : N) < mConst C := (mConst_lt_iff 0 C).mpr hC
  have hmul : mConst C * b < mConst |r| := by
    have h1 := mul_lt_mul_of_pos_left hlt hCM
    have h2 : mConst (N := N) C * mConst (|r| / C) = mConst |r| := by
      change mMul (mConst C) (mConst (|r| / C)) = mConst |r|
      rw [← mConst_mul, mul_div_cancel₀ _ hC.ne']
    rwa [h2] at h1
  exact not_lt.mpr hle' hmul

private lemma not_archEq_of_pos_infinite {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerBotTheory] (e : ℝ ↪ₑ[anPowerLang K] N) {b : N}
    (hb_inf : ∀ r : ℝ, mLt (mConst r) b) :
    ∀ x ∈ elemEmbRangeSubstructure e, x ≠ mConst 0 → ¬ AnBotArchEq b x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  intro x hx _ harch
  rcases (mem_elemEmbRange_iff e x).mp hx with ⟨r, rfl⟩
  obtain ⟨C, hC, hle⟩ := harch.1
  have hb_pos : (0 : N) < b := hb_inf 0
  have hle' : mAbs b ≤ mConst C * mAbs (mConst r) := hle
  rw [mAbs_eq_abs, abs_of_pos hb_pos, mAbs_mConst_eq] at hle'
  have hmul : mConst (N := N) C * mConst |r| = mConst (C * |r|) := (mConst_mul C |r|).symm
  rw [hmul] at hle'
  have hlt : mConst (C * |r|) < b := hb_inf (C * |r|)
  exact not_lt.mpr hle' hlt

private lemma subEmb_mNeg {M N : Type*} [anPowerBotLang.Structure M] [anPowerBotLang.Structure N]
    {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x : B) :
    g ⟨mNeg x.val, substructure_mNeg_mem B x.property⟩ = mNeg (g x) := by
  have h : (⟨mNeg x.val, substructure_mNeg_mem B x.property⟩ : B) = mNeg x :=
    Subtype.ext (map_mNeg B.subtype x).symm
  rw [h, map_mNeg g]

private lemma subEmb_mSub {M N : Type*} [anPowerBotLang.Structure M] [anPowerBotLang.Structure N]
    {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x y : B) :
    g ⟨mSub x.val y.val, substructure_mSub_mem B x.property y.property⟩ = mSub (g x) (g y) := by
  have h : (⟨mSub x.val y.val, substructure_mSub_mem B x.property y.property⟩ : B) = mSub x y :=
    Subtype.ext (map_mSub B.subtype x y).symm
  rw [h, map_mSub g]

private lemma realize_iff_of_partialElem₁ {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] {A : (anPowerLang K).Substructure N}
    {g : A ↪[anPowerLang K] N} (hpe : (anPowerLang K).IsPartialElementaryMap (g : A → N))
    (φ : (anPowerLang K).Formula (Fin 1)) (x : A) {y : N} (hgy : g x = y) :
    φ.Realize ![x.val] ↔ φ.Realize ![y] :=
  (iff_of_eq (congrArg φ.Realize (funext fun i ↦ by fin_cases i; rfl))).trans
    (((isPartialElementaryMap_iff.mp hpe) 1 φ ![x]).trans
      (iff_of_eq (congrArg φ.Realize (funext fun i ↦ by fin_cases i; exact hgy))))

private lemma realize_iff_of_pos_infinitesimals {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory] (e : ℝ ↪ₑ[anPowerLang K] N)
    {b₁ b₂ : N} (hb₁_pos : mLt (mConst 0) b₁) (hb₂_pos : mLt (mConst 0) b₂)
    (hb₁_inf : ∀ r : ℝ, 0 < r → mLt b₁ (mConst r))
    (hb₂_inf : ∀ r : ℝ, 0 < r → mLt b₂ (mConst r))
    (a : ℝ) (φ : (anPowerLang K).Formula (Fin 1)) :
    (φ.Realize ![mAdd (mConst a) b₁] ↔ φ.Realize ![mAdd (mConst a) b₂]) ∧
    (φ.Realize ![mSub (mConst a) b₁] ↔ φ.Realize ![mSub (mConst a) b₂]) := by
  have _ : Nonempty N := ⟨e 0⟩
  let A := elemEmbRangeSubstructure e
  have hcut : ∀ x : A, (mLe x.val b₁ ↔ mLe x.val b₂) ∧ (mLe b₁ x.val ↔ mLe b₂ x.val) := by
    intro x
    rcases (mem_elemEmbRange_iff e x.val).mp x.property with ⟨r, hr⟩
    rw [← hr]
    rcases le_or_gt r 0 with hr0 | hr0
    · have hle0 : mLe (mConst (N := N) r) (mConst 0) := (mConst_le_iff r 0).mpr hr0
      have h1 : mLt (mConst r) b₁ :=
        ⟨mLe_trans hle0 hb₁_pos.1,
          fun h ↦ hb₁_pos.2 (mLe_antisymm hb₁_pos.1 (h ▸ hle0))⟩
      have h2 : mLt (mConst r) b₂ :=
        ⟨mLe_trans hle0 hb₂_pos.1,
          fun h ↦ hb₂_pos.2 (mLe_antisymm hb₂_pos.1 (h ▸ hle0))⟩
      exact ⟨⟨fun _ ↦ h2.1, fun _ ↦ h1.1⟩,
        ⟨fun h ↦ (h1.2 (mLe_antisymm h1.1 h)).elim,
          fun h ↦ (h2.2 (mLe_antisymm h2.1 h)).elim⟩⟩
    · have h1 : mLt b₁ (mConst r) := hb₁_inf r hr0
      have h2 : mLt b₂ (mConst r) := hb₂_inf r hr0
      exact ⟨⟨fun h ↦ (h1.2 (mLe_antisymm h1.1 h)).elim,
          fun h ↦ (h2.2 (mLe_antisymm h2.1 h)).elim⟩,
        ⟨fun _ ↦ h2.1, fun _ ↦ h1.1⟩⟩
  obtain ⟨A_K, g_K, _, hg_A, hg_pow⟩ := exists_anPowerK_extension_over_substructure A A.subtype
    b₁ b₂ hb₁_pos (not_archEq_of_pos_infinitesimal e hb₁_pos hb₁_inf)
    (fun x ↦ (hcut x).1) (fun x ↦ (hcut x).2)
  obtain ⟨hb₁_mem0, hgb₁0⟩ := hg_pow 1
  have hb₁_mem : b₁ ∈ A_K := mPowK_one (K := K) hb₁_pos ▸ hb₁_mem0
  have hgb₁ : g_K ⟨b₁, hb₁_mem⟩ = b₂ := by
    have heq : (⟨b₁, hb₁_mem⟩ : A_K) = ⟨mPowK K 1 b₁, hb₁_mem0⟩ :=
      Subtype.ext (mPowK_one (K := K) hb₁_pos).symm
    rw [heq, hgb₁0, mPowK_one (K := K) hb₂_pos]
  have ha_A : mConst (N := N) a ∈ A := (mem_elemEmbRange_iff e (mConst a)).mpr ⟨a, rfl⟩
  obtain ⟨ha_mem, hga⟩ := hg_A ⟨mConst a, ha_A⟩
  have hpe := (hasQuantifierElimination_anPowerTheory K).isPartialElementaryMap g_K
  let gBot := embeddingToBot g_K
  constructor
  · have hadd_mem : mAdd (mConst a) b₁ ∈ A_K :=
      substructure_mAdd_mem (substructureToBot (K := K) A_K) ha_mem hb₁_mem
    have hgadd : g_K ⟨mAdd (mConst a) b₁, hadd_mem⟩ = mAdd (mConst a) b₂ := by
      change gBot ⟨mAdd (mConst a) b₁, hadd_mem⟩ = mAdd (mConst a) b₂
      rw [subEmb_mAdd gBot ⟨mConst a, ha_mem⟩ ⟨b₁, hb₁_mem⟩]
      exact congrArg₂ mAdd hga hgb₁
    exact realize_iff_of_partialElem₁ hpe φ ⟨mAdd (mConst a) b₁, hadd_mem⟩ hgadd
  · have hsub_mem : mSub (mConst a) b₁ ∈ A_K :=
      substructure_mSub_mem (substructureToBot (K := K) A_K) ha_mem hb₁_mem
    have hgsub : g_K ⟨mSub (mConst a) b₁, hsub_mem⟩ = mSub (mConst a) b₂ := by
      change gBot ⟨mSub (mConst a) b₁, hsub_mem⟩ = mSub (mConst a) b₂
      rw [subEmb_mSub gBot ⟨mConst a, ha_mem⟩ ⟨b₁, hb₁_mem⟩]
      exact congrArg₂ mSub hga hgb₁
    exact realize_iff_of_partialElem₁ hpe φ ⟨mSub (mConst a) b₁, hsub_mem⟩ hgsub

private lemma realize_iff_of_pos_infinites {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory] (e : ℝ ↪ₑ[anPowerLang K] N)
    {b₁ b₂ : N} (hb₁_inf : ∀ r : ℝ, mLt (mConst r) b₁)
    (hb₂_inf : ∀ r : ℝ, mLt (mConst r) b₂) (φ : (anPowerLang K).Formula (Fin 1)) :
    (φ.Realize ![b₁] ↔ φ.Realize ![b₂]) ∧
    (φ.Realize ![mNeg b₁] ↔ φ.Realize ![mNeg b₂]) := by
  have _ : Nonempty N := ⟨e 0⟩
  let A := elemEmbRangeSubstructure e
  have hcut : ∀ x : A, (mLe x.val b₁ ↔ mLe x.val b₂) ∧ (mLe b₁ x.val ↔ mLe b₂ x.val) := by
    intro x
    rcases (mem_elemEmbRange_iff e x.val).mp x.property with ⟨r, hr⟩
    rw [← hr]
    have h1 : mLt (mConst r) b₁ := hb₁_inf r
    have h2 : mLt (mConst r) b₂ := hb₂_inf r
    exact ⟨⟨fun _ ↦ h2.1, fun _ ↦ h1.1⟩,
      ⟨fun h ↦ (h1.2 (mLe_antisymm h1.1 h)).elim,
        fun h ↦ (h2.2 (mLe_antisymm h2.1 h)).elim⟩⟩
  obtain ⟨A_K, g_K, _, _, hg_pow⟩ := exists_anPowerK_extension_over_substructure A A.subtype
    b₁ b₂ (hb₁_inf 0) (not_archEq_of_pos_infinite e hb₁_inf)
    (fun x ↦ (hcut x).1) (fun x ↦ (hcut x).2)
  obtain ⟨hb₁_mem0, hgb₁0⟩ := hg_pow 1
  have hb₁_mem : b₁ ∈ A_K := mPowK_one (K := K) (hb₁_inf 0) ▸ hb₁_mem0
  have hgb₁ : g_K ⟨b₁, hb₁_mem⟩ = b₂ := by
    have heq : (⟨b₁, hb₁_mem⟩ : A_K) = ⟨mPowK K 1 b₁, hb₁_mem0⟩ :=
      Subtype.ext (mPowK_one (K := K) (hb₁_inf 0)).symm
    rw [heq, hgb₁0, mPowK_one (K := K) (hb₂_inf 0)]
  have hpe := (hasQuantifierElimination_anPowerTheory K).isPartialElementaryMap g_K
  let gBot := embeddingToBot g_K
  constructor
  · exact realize_iff_of_partialElem₁ hpe φ ⟨b₁, hb₁_mem⟩ hgb₁
  · have hneg_mem : mNeg b₁ ∈ A_K :=
      substructure_mNeg_mem (substructureToBot (K := K) A_K) hb₁_mem
    have hgneg : g_K ⟨mNeg b₁, hneg_mem⟩ = mNeg b₂ := by
      change gBot ⟨mNeg b₁, hneg_mem⟩ = mNeg b₂
      rw [subEmb_mNeg gBot ⟨b₁, hb₁_mem⟩]
      exact congrArg mNeg hgb₁
    exact realize_iff_of_partialElem₁ hpe φ ⟨mNeg b₁, hneg_mem⟩ hgneg

private lemma realize_formula_mConst {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    (e : ℝ ↪ₑ[anPowerLang K] N) (φ : (anPowerLang K).Formula (Fin 1)) (x : ℝ) :
    φ.Realize ![mConst (N := N) x] ↔ φ.Realize ![x] := by
  have h := e.map_formula φ ![x]
  have hcomp : (e : ℝ → N) ∘ ![x] = ![mConst (N := N) x] := by
    ext i; fin_cases i; exact elemEmb_eq_mConst e x
  rwa [hcomp] at h

private lemma locally_constant_right_of_formula {K : Subfield ℝ}
    {N : Type 0} [(anPowerLang K).Structure N] [anPowerBotLang.Structure N]
    [(anPowerBotToK K).IsExpansionOn N] [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory]
    (e : ℝ ↪ₑ[anPowerLang K] N) (hsat : (anPowerLang K).IsLambdaSaturated N (Order.succ #ℝ))
    (φ : (anPowerLang K).Formula (Fin 1)) (a : ℝ) :
    ∃ δ > (0 : ℝ),
      (∀ x ∈ Ioo a (a + δ), φ.Realize ![x]) ∨
      (∀ x ∈ Ioo a (a + δ), ¬ φ.Realize ![x]) := by
  classical
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  by_contra hno
  push Not at hno
  have hcard0 := card_empty_lt_succ_real
  let v : (anPowerLang K).Term (Empty ⊕ Unit) := Term.var (Sum.inr ())
  let φ₁ : (anPowerLang K).Formula (Empty ⊕ Unit) := φ.relabel (fun _ ↦ Sum.inr ())
  let gtA : (anPowerLang K).Formula (Empty ⊕ Unit) := anKLtForm K (anKConstTerm K a) v
  let ltAR (r : ℝ) : (anPowerLang K).Formula (Empty ⊕ Unit) :=
    anKLtForm K v (anKConstTerm K (a + r))
  have hsat_sign : ∀ (ψ : (anPowerLang K).Formula (Empty ⊕ Unit)),
      (∀ δ > (0 : ℝ), ∃ x ∈ Ioo a (a + δ),
        ψ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x))) →
      ∃ y : N, ψ.Realize (Sum.elim Empty.elim (fun _ ↦ y)) ∧
        mLt (mConst a) y ∧ ∀ r : ℝ, 0 < r → mLt y (mConst (a + r)) := by
    intro ψ hψ
    let p : Set ((anPowerLang K).Formula (Empty ⊕ Unit)) :=
      {θ | θ = ψ ∨ θ = gtA ∨ ∃ r : ℝ, 0 < r ∧ θ = ltAR r}
    have hp_fin : (anPowerLang K).IsFinitelySatisfiableOver (Empty.elim : Empty → N) p := by
      intro s hs
      have hδ : ∃ δ > (0 : ℝ), ∀ x ∈ Ioo a (a + δ),
          ψ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x)) →
          ∀ θ ∈ s, θ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x)) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert θ s _ ih =>
          obtain ⟨δ₀, hδ₀, hih⟩ := ih (fun χ hχ ↦ hs (Finset.mem_insert_of_mem hχ))
          rcases hs (Finset.mem_insert_self θ s) with rfl | rfl | ⟨r₀, hr₀, rfl⟩
          · refine ⟨δ₀, hδ₀, fun x hxI hxψ χ hχ ↦ ?_⟩
            rcases Finset.mem_insert.mp hχ with rfl | hχs
            · exact hxψ
            · exact hih x hxI hxψ χ hχs
          · refine ⟨δ₀, hδ₀, fun x hxI hxψ χ hχ ↦ ?_⟩
            rcases Finset.mem_insert.mp hχ with rfl | hχs
            · simp only [gtA, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
                realize_anKConstTerm, mConst_lt_iff]
              exact hxI.1
            · exact hih x hxI hxψ χ hχs
          · refine ⟨min δ₀ r₀, lt_min hδ₀ hr₀, fun x hxI hxψ χ hχ ↦ ?_⟩
            rcases Finset.mem_insert.mp hχ with rfl | hχs
            · simp only [ltAR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
                realize_anKConstTerm, mConst_lt_iff]
              linarith [hxI.2, min_le_right δ₀ r₀]
            · exact hih x ⟨hxI.1, by linarith [hxI.2, min_le_left δ₀ r₀]⟩ hxψ χ hχs
      obtain ⟨δ, hδ_pos, hsat_s⟩ := hδ
      obtain ⟨x, hxI, hxψ⟩ := hψ δ hδ_pos
      exact ⟨fun _ ↦ mConst x, hsat_s x hxI hxψ⟩
    obtain ⟨y, hy⟩ :=
      (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard0 Empty.elim p hp_fin
    refine ⟨y, hy ψ (Or.inl rfl), ?_, fun r hr ↦ ?_⟩
    · have h := hy gtA (Or.inr (Or.inl rfl))
      simp only [gtA, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
        realize_anKConstTerm] at h
      exact h
    · have h := hy (ltAR r) (Or.inr (Or.inr ⟨r, hr, rfl⟩))
      simp only [ltAR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
        realize_anKConstTerm] at h
      exact h
  have hφ₁_iff : ∀ y : N,
      φ₁.Realize (Sum.elim Empty.elim (fun _ ↦ y)) ↔ φ.Realize ![y] := by
    intro y
    simp only [φ₁, Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun i ↦ by fin_cases i; rfl))
  obtain ⟨x₁, hx₁φ, hx₁_gt, hx₁_lt⟩ := hsat_sign φ₁ (fun δ hδ ↦ by
    obtain ⟨_, ⟨x, hxI, hx⟩⟩ := hno δ hδ
    exact ⟨x, hxI, (hφ₁_iff _).mpr ((realize_formula_mConst e φ x).mpr hx)⟩)
  obtain ⟨x₂, hx₂φ, hx₂_gt, hx₂_lt⟩ := hsat_sign (∼φ₁) (fun δ hδ ↦ by
    obtain ⟨⟨x, hxI, hx⟩, _⟩ := hno δ hδ
    exact ⟨x, hxI, by
      rw [Formula.realize_not, hφ₁_iff, realize_formula_mConst e φ x]; exact hx⟩)
  let b₁ : N := mSub x₁ (mConst a)
  let b₂ : N := mSub x₂ (mConst a)
  have hb₁_pos : mLt (mConst 0) b₁ := by
    change (0 : N) < x₁ - mConst a; have h : mConst a < x₁ := hx₁_gt; linarith
  have hb₂_pos : mLt (mConst 0) b₂ := by
    change (0 : N) < x₂ - mConst a; have h : mConst a < x₂ := hx₂_gt; linarith
  have hb₁_inf : ∀ r : ℝ, 0 < r → mLt b₁ (mConst r) := fun r hr ↦ by
    change x₁ - mConst a < mConst r
    have h : x₁ < mConst (a + r) := hx₁_lt r hr
    rw [mConst_add] at h
    change x₁ < mConst a + mConst r at h
    linarith
  have hb₂_inf : ∀ r : ℝ, 0 < r → mLt b₂ (mConst r) := fun r hr ↦ by
    change x₂ - mConst a < mConst r
    have h : x₂ < mConst (a + r) := hx₂_lt r hr
    rw [mConst_add] at h
    change x₂ < mConst a + mConst r at h
    linarith
  have hx₁_eq : mAdd (mConst a) b₁ = x₁ := by change mConst a + (x₁ - mConst a) = x₁; ring
  have hx₂_eq : mAdd (mConst a) b₂ = x₂ := by change mConst a + (x₂ - mConst a) = x₂; ring
  have hiff := (realize_iff_of_pos_infinitesimals e hb₁_pos hb₂_pos hb₁_inf hb₂_inf a φ).1
  rw [hx₁_eq, hx₂_eq] at hiff
  exact (Formula.realize_not.mp hx₂φ)
    ((hφ₁_iff x₂).mpr (hiff.mp ((hφ₁_iff x₁).mp hx₁φ)))

private lemma realize_subst_neg {K : Subfield ℝ}
    (φ : (anPowerLang K).Formula (Fin 1)) (x : ℝ) :
    Formula.Realize
        (φ.subst (fun _ ↦ anKMulTerm K (anKConstTerm K (-1)) (Term.var 0))) ![x] ↔
      φ.Realize ![-x] := by
  have h1 := BoundedFormula.realize_subst (M := ℝ) (φ := φ)
    (tf := fun _ ↦ anKMulTerm K (anKConstTerm K (-1)) (Term.var 0)) (v := ![x]) (xs := default)
  have hvec : (fun _ : Fin 1 ↦ (anKMulTerm K (anKConstTerm K (-1)) (Term.var 0)).realize ![x]) =
      ![-x] := by
    ext i; fin_cases i
    simp [realize_anKMulTerm, realize_anKConstTerm, mMul_real, mConst_real]
  rw [hvec] at h1
  rw [Formula.Realize, Formula.Realize]
  convert h1

private lemma locally_constant_left_of_formula {K : Subfield ℝ}
    {N : Type 0} [(anPowerLang K).Structure N] [anPowerBotLang.Structure N]
    [(anPowerBotToK K).IsExpansionOn N] [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory]
    (e : ℝ ↪ₑ[anPowerLang K] N) (hsat : (anPowerLang K).IsLambdaSaturated N (Order.succ #ℝ))
    (φ : (anPowerLang K).Formula (Fin 1)) (a : ℝ) :
    ∃ δ > (0 : ℝ),
      (∀ x ∈ Ioo (a - δ) a, φ.Realize ![x]) ∨
      (∀ x ∈ Ioo (a - δ) a, ¬ φ.Realize ![x]) := by
  let ψ : (anPowerLang K).Formula (Fin 1) :=
    φ.subst (fun _ ↦ anKMulTerm K (anKConstTerm K (-1)) (Term.var 0))
  obtain ⟨δ, hδ, hconst⟩ := locally_constant_right_of_formula e hsat ψ (-a)
  refine ⟨δ, hδ, ?_⟩
  rcases hconst with hpos | hneg
  · left
    intro x ⟨h1, h2⟩
    have h := (realize_subst_neg φ (-x)).mp (hpos (-x) ⟨by linarith, by linarith⟩)
    simpa only [neg_neg] using h
  · right
    intro x ⟨h1, h2⟩
    have h := mt (realize_subst_neg φ (-x)).mpr (hneg (-x) ⟨by linarith, by linarith⟩)
    simpa only [neg_neg] using h

private lemma eventually_constant_atTop_of_formula {K : Subfield ℝ}
    {N : Type 0} [(anPowerLang K).Structure N] [anPowerBotLang.Structure N]
    [(anPowerBotToK K).IsExpansionOn N] [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory]
    (e : ℝ ↪ₑ[anPowerLang K] N) (hsat : (anPowerLang K).IsLambdaSaturated N (Order.succ #ℝ))
    (φ : (anPowerLang K).Formula (Fin 1)) :
    ∃ M : ℝ, (∀ x > M, φ.Realize ![x]) ∨ (∀ x > M, ¬ φ.Realize ![x]) := by
  classical
  by_contra hno
  push Not at hno
  have hcard0 := card_empty_lt_succ_real
  let v : (anPowerLang K).Term (Empty ⊕ Unit) := Term.var (Sum.inr ())
  let φ₁ : (anPowerLang K).Formula (Empty ⊕ Unit) := φ.relabel (fun _ ↦ Sum.inr ())
  let gtR (r : ℝ) : (anPowerLang K).Formula (Empty ⊕ Unit) := anKLtForm K (anKConstTerm K r) v
  have hsat_sign : ∀ (ψ : (anPowerLang K).Formula (Empty ⊕ Unit)),
      (∀ M : ℝ, ∃ x > M, ψ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x))) →
      ∃ b : N, ψ.Realize (Sum.elim Empty.elim (fun _ ↦ b)) ∧
        ∀ r : ℝ, mLt (mConst r) b := by
    intro ψ hψ
    let p : Set ((anPowerLang K).Formula (Empty ⊕ Unit)) :=
      {θ | θ = ψ ∨ ∃ r : ℝ, θ = gtR r}
    have hp_fin : (anPowerLang K).IsFinitelySatisfiableOver (Empty.elim : Empty → N) p := by
      intro s hs
      have hM : ∃ M : ℝ, ∀ x > M,
          ψ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x)) →
          ∀ θ ∈ s, θ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) x)) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert θ s _ ih =>
          obtain ⟨M₀, hih⟩ := ih (fun χ hχ ↦ hs (Finset.mem_insert_of_mem hχ))
          rcases hs (Finset.mem_insert_self θ s) with rfl | ⟨r₀, rfl⟩
          · refine ⟨M₀, fun x hx hxψ χ hχ ↦ ?_⟩
            rcases Finset.mem_insert.mp hχ with rfl | hχs
            · exact hxψ
            · exact hih x hx hxψ χ hχs
          · refine ⟨max M₀ r₀, fun x hx hxψ χ hχ ↦ ?_⟩
            rcases Finset.mem_insert.mp hχ with rfl | hχs
            · simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
                realize_anKConstTerm, mConst_lt_iff]
              exact lt_of_le_of_lt (le_max_right M₀ r₀) hx
            · exact hih x (lt_of_le_of_lt (le_max_left M₀ r₀) hx) hxψ χ hχs
      obtain ⟨M, hsat_s⟩ := hM
      obtain ⟨x, hxM, hxψ⟩ := hψ M
      exact ⟨fun _ ↦ mConst x, hsat_s x hxM hxψ⟩
    obtain ⟨b, hb⟩ :=
      (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard0 Empty.elim p hp_fin
    refine ⟨b, hb ψ (Or.inl rfl), fun r ↦ ?_⟩
    have h := hb (gtR r) (Or.inr ⟨r, rfl⟩)
    simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
      realize_anKConstTerm] at h
    exact h
  have hφ₁_iff : ∀ y : N,
      φ₁.Realize (Sum.elim Empty.elim (fun _ ↦ y)) ↔ φ.Realize ![y] := by
    intro y
    simp only [φ₁, Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun i ↦ by fin_cases i; rfl))
  obtain ⟨b₁, hb₁φ, hb₁_inf⟩ := hsat_sign φ₁ (fun M ↦ by
    obtain ⟨_, ⟨x, hxM, hx⟩⟩ := hno M
    exact ⟨x, hxM, (hφ₁_iff _).mpr ((realize_formula_mConst e φ x).mpr hx)⟩)
  obtain ⟨b₂, hb₂φ, hb₂_inf⟩ := hsat_sign (∼φ₁) (fun M ↦ by
    obtain ⟨⟨x, hxM, hx⟩, _⟩ := hno M
    exact ⟨x, hxM, by
      rw [Formula.realize_not, hφ₁_iff, realize_formula_mConst e φ x]; exact hx⟩)
  have hiff := (realize_iff_of_pos_infinites e hb₁_inf hb₂_inf φ).1
  exact (Formula.realize_not.mp hb₂φ)
    ((hφ₁_iff b₂).mpr (hiff.mp ((hφ₁_iff b₁).mp hb₁φ)))

private lemma notMem_frontier_of_open_const {S U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U)
    (hconst : (∀ y ∈ U, y ∈ S) ∨ (∀ y ∈ U, y ∉ S)) : x ∉ frontier S := by
  rcases hconst with hsub | hdisj
  · intro hfr
    exact hfr.2 (mem_interior.mpr ⟨U, hsub, hU, hx⟩)
  · intro hfr
    have hsub : S ⊆ Uᶜ := fun y hyS hyU ↦ hdisj y hyU hyS
    exact closure_minimal hsub hU.isClosed_compl hfr.1 hx

private lemma exists_saturated_anPower_extension (K : Subfield ℝ) :
    ∃ (N : Type 0) (_ : (anPowerLang K).Structure N) (_ : anPowerBotLang.Structure N)
      (_ : (anPowerBotToK K).IsExpansionOn N) (_ : N ⊨ anPowerTheory K)
      (_ : N ⊨ anPowerBotTheory) (_ : ℝ ↪ₑ[anPowerLang K] N),
      (anPowerLang K).IsLambdaSaturated N (Order.succ #ℝ) := by
  obtain ⟨N, sN, e, hsat, _⟩ :=
    (anPowerLang K).exists_elementaryEmbedding_isLambdaSaturated_succ_mk ℝ
  let _ : anPowerBotLang.Structure N := (anPowerBotToK K).reduct N
  have _ : (anPowerBotToK K).IsExpansionOn N := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have _ : N ⊨ anPowerTheory K := models_anPowerTheory_of_elemEmb e
  have _ : N ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  exact ⟨N, sN, inferInstance, inferInstance, inferInstance, inferInstance, e, hsat⟩

/-- **First-Order O-Minimality of $\mathbb{R}_{\mathrm{an}}^K$**: for every subfield
`K : Subfield ℝ`, `realExpansion (anPowerFamily K)` is first-order o-minimal on `ℝ`. -/
theorem isOMinimal_anPower_proof (K : Subfield ℝ) : (anPowerLang K).IsOMinimal ℝ := by
  classical
  obtain ⟨N, sN, _, _, _, _, e, hsat⟩ := exists_saturated_anPower_extension K
  rw [isOMinimal_iff]
  intro S hS
  have hS_def : (Set.univ : Set ℝ).Definable (anPowerLang K) {x : Fin 1 → ℝ | x 0 ∈ S} := hS
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hS_def)
  have hS_eq : ∀ x : ℝ, x ∈ S ↔ φ.Realize ![x] := fun x ↦ by
    have h := congrArg (fun T : Set (Fin 1 → ℝ) ↦ ![x] ∈ T) hφ
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero] using iff_of_eq h
  obtain ⟨M₁, hM₁⟩ := eventually_constant_atTop_of_formula e hsat φ
  let φneg : (anPowerLang K).Formula (Fin 1) :=
    φ.subst (fun _ ↦ anKMulTerm K (anKConstTerm K (-1)) (Term.var 0))
  have hφneg : ∀ x : ℝ, φneg.Realize ![x] ↔ φ.Realize ![-x] := realize_subst_neg φ
  obtain ⟨M₂, hM₂⟩ := eventually_constant_atTop_of_formula e hsat φneg
  let M : ℝ := max (max M₁ M₂) 0 + 1
  have hFr_sub : frontier S ⊆ Icc (-M) M := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hconst : (∀ y ∈ Iio (-M₂), y ∈ S) ∨ (∀ y ∈ Iio (-M₂), y ∉ S) := by
        rcases hM₂ with hpos | hneg
        · left; intro y hy; rw [hS_eq]
          have h := (hφneg (-y)).mp (hpos (-y) (by simp only [mem_Iio] at hy; linarith))
          simpa only [neg_neg] using h
        · right; intro y hy; rw [hS_eq]
          have h := mt (hφneg (-y)).mpr (hneg (-y) (by simp only [mem_Iio] at hy; linarith))
          simpa only [neg_neg] using h
      have hxI : x ∈ Iio (-M₂) := by
        simp only [mem_Iio]
        have : M₂ ≤ max M₁ M₂ := le_max_right M₁ M₂
        have : max M₁ M₂ ≤ max (max M₁ M₂) 0 := le_max_left _ _
        linarith
      exact notMem_frontier_of_open_const isOpen_Iio hxI hconst hx
    · by_contra hgt
      push Not at hgt
      have hconst : (∀ y ∈ Ioi M₁, y ∈ S) ∨ (∀ y ∈ Ioi M₁, y ∉ S) := by
        rcases hM₁ with hpos | hneg
        · left; intro y hy; exact (hS_eq y).mpr (hpos y hy)
        · right; intro y hy; exact fun h ↦ hneg y hy ((hS_eq y).mp h)
      have hxI : x ∈ Ioi M₁ := by
        simp only [mem_Ioi]
        have : M₁ ≤ max M₁ M₂ := le_max_left M₁ M₂
        have : max M₁ M₂ ≤ max (max M₁ M₂) 0 := le_max_left _ _
        linarith
      exact notMem_frontier_of_open_const isOpen_Ioi hxI hconst hx
  have hcomp : IsCompact (frontier S) := isCompact_Icc.of_isClosed_subset isClosed_frontier hFr_sub
  have hloc : ∀ a : ℝ, ∃ δ > (0 : ℝ), frontier S ∩ Ioo (a - δ) (a + δ) ⊆ {a} := by
    intro a
    obtain ⟨δ₁, hδ₁, hR⟩ := locally_constant_right_of_formula e hsat φ a
    obtain ⟨δ₂, hδ₂, hL⟩ := locally_constant_left_of_formula e hsat φ a
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hxFr, hx1, hx2⟩ ↦ ?_⟩
    rw [mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hconst :
          (∀ y ∈ Ioo (a - δ₂) a, y ∈ S) ∨ (∀ y ∈ Ioo (a - δ₂) a, y ∉ S) := by
        rcases hL with hp | hn
        · left; intro y hy; exact (hS_eq y).mpr (hp y hy)
        · right; intro y hy; exact fun h ↦ hn y hy ((hS_eq y).mp h)
      have hxI : x ∈ Ioo (a - δ₂) a := ⟨by linarith [min_le_right δ₁ δ₂], hlt⟩
      exact notMem_frontier_of_open_const isOpen_Ioo hxI hconst hxFr
    · have hconst :
          (∀ y ∈ Ioo a (a + δ₁), y ∈ S) ∨ (∀ y ∈ Ioo a (a + δ₁), y ∉ S) := by
        rcases hR with hp | hn
        · left; intro y hy; exact (hS_eq y).mpr (hp y hy)
        · right; intro y hy; exact fun h ↦ hn y hy ((hS_eq y).mp h)
      have hxI : x ∈ Ioo a (a + δ₁) := ⟨hgt, by linarith [min_le_left δ₁ δ₂]⟩
      exact notMem_frontier_of_open_const isOpen_Ioo hxI hconst hxFr
  choose δ hδ_pos hδ_sub using hloc
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun a : ℝ ↦ Ioo (a - δ a) (a + δ a))
    (fun _ ↦ isOpen_Ioo) (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, by
      simp only [mem_Ioo]; constructor <;> linarith [hδ_pos a]⟩)
  have hFr_sub_F : frontier S ⊆ (F : Set ℝ) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨a, haF, hxU⟩
    have hxa : x = a := Set.mem_singleton_iff.mp (hδ_sub a ⟨hx, hxU⟩)
    exact hxa ▸ haF
  have hFr_fin : (frontier S).Finite := F.finite_toSet.subset hFr_sub_F
  have hcard : (frontier S).encard ≤ hFr_fin.toFinset.card := by
    rw [hFr_fin.encard_eq_coe_toFinset_card]
  exact (hasIntervalComplexityLe_of_frontier_encard_le hcard).isFiniteUnionOfPointsAndIntervals

/-! ### 3. Master Archimedean Valuation Lemma, Polynomial Boundedness, and Exponents -/

private lemma mPowK_lt_mPowK_of_gt_one {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerTheory K] {r s : K} (hrs : r.val < s.val) {x : N} (hx : mLt (mConst 1) x) :
    mLt (mPowK K r x) (mPowK K s x) := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := anPowerK_transfer_forall (M := N)
    ((anKLtForm K (anKConstTerm K 1) xT).imp
      (anKLtForm K (anPowKTerm K r xT) (anPowKTerm K s xT)))
    (fun v ↦ by
      simp only [Formula.realize_imp, realize_anKLtForm, realize_anPowKTerm, realize_anKConstTerm,
        xT, Term.realize_var, mLt_real, mConst_real, mPowK_real]
      intro hv
      have hpos : 0 < v 0 := zero_lt_one.trans hv
      simp only [hpos, ↓reduceIte]
      exact Real.rpow_lt_rpow_of_exponent_lt hv hrs) ![x]
  simp only [Formula.realize_imp, realize_anKLtForm, realize_anPowKTerm, realize_anKConstTerm,
    xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

private lemma exists_formula_graph_of_eventuallyDefinable {K : Subfield ℝ}
    (hOmin : (anPowerLang K).IsOMinimal ℝ) {f : ℝ → ℝ}
    (hf : (toOMinimalStructureOfRealExpansion hOmin).IsEventuallyDefinableFun f) :
    ∃ (a : ℝ) (ψ : (anPowerLang K).Formula (Fin 2)),
      ∀ x y : ℝ, ψ.Realize ![x, y] ↔ a < x ∧ y = f x := by
  obtain ⟨a, hdef⟩ := hf
  rw [OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
    at hdef
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hdef)
  refine ⟨a, ψ, fun x y ↦ ?_⟩
  have h := congrArg (fun T : Set (Fin 2 → ℝ) ↦ ![x, y] ∈ T) hψ
  have h0 : Fin.init ![x, y] 0 = x := rfl
  have h1 : ![x, y] (Fin.last 1) = y := rfl
  have hiff : ψ.Realize ![x, y] ↔ a < Fin.init ![x, y] 0 ∧ ![x, y] (Fin.last 1) =
      f (Fin.init ![x, y] 0) := by
    simpa only [mem_ofPred_eq] using iff_of_eq h.symm
  rwa [h0, h1] at hiff

private lemma graph_unique_transfer {K : Subfield ℝ} {N : Type*} [(anPowerLang K).Structure N]
    [N ⊨ anPowerTheory K] {f : ℝ → ℝ} {a : ℝ} {ψ : (anPowerLang K).Formula (Fin 2)}
    (hψ : ∀ x y : ℝ, ψ.Realize ![x, y] ↔ a < x ∧ y = f x) :
    ∀ x y₁ y₂ : N, ψ.Realize ![x, y₁] → ψ.Realize ![x, y₂] → y₁ = y₂ := by
  let θ : (anPowerLang K).Formula (Fin 3) :=
    (ψ.relabel ![0, 1] ⊓ ψ.relabel ![0, 2]).imp ((Term.var 1).equal (Term.var 2))
  have hR : ∀ v : Fin 3 → ℝ, θ.Realize v := by
    intro v
    simp only [θ, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_equal, Term.realize_var]
    rintro ⟨h1, h2⟩
    have hv1 : v ∘ ![0, 1] = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    have hv2 : v ∘ ![0, 2] = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv1] at h1; rw [hv2] at h2
    exact ((hψ _ _).mp h1).2.trans ((hψ _ _).mp h2).2.symm
  intro x y₁ y₂ h1 h2
  have hN := anPowerK_transfer_forall (M := N) θ hR ![x, y₁, y₂]
  simp only [θ, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_equal, Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_two] at hN
  have hv1 : ![x, y₁, y₂] ∘ ![0, 1] = ![x, y₁] := by ext i; fin_cases i <;> rfl
  have hv2 : ![x, y₁, y₂] ∘ ![0, 2] = ![x, y₂] := by ext i; fin_cases i <;> rfl
  rw [hv1, hv2] at hN
  exact hN ⟨h1, h2⟩

private lemma graph_exists_transfer {K : Subfield ℝ} {N : Type 0}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerTheory K] {f : ℝ → ℝ} {a : ℝ} {ψ : (anPowerLang K).Formula (Fin 2)}
    (hψ : ∀ x y : ℝ, ψ.Realize ![x, y] ↔ a < x ∧ y = f x) :
    ∀ x : N, mLt (mConst a) x → ∃ y : N, ψ.Realize ![x, y] := by
  let ψbody : (anPowerLang K).Formula (Fin 1 ⊕ Unit) :=
    ψ.relabel (fun i : Fin 2 ↦ match i with | 0 => Sum.inl 0 | 1 => Sum.inr ())
  let θ : (anPowerLang K).Formula (Fin 1) :=
    (anKLtForm K (anKConstTerm K a) (Term.var 0)).imp (ψbody.iExs Unit)
  have hbody : ∀ {P : Type 0} [(anPowerLang K).Structure P] (x y : P),
      ψbody.Realize (Sum.elim ![x] (fun _ : Unit ↦ y)) ↔ ψ.Realize ![x, y] := by
    intro P _ x y
    simp only [ψbody, Formula.realize_relabel]
    exact iff_of_eq (congrArg ψ.Realize (funext fun i ↦ by fin_cases i <;> rfl))
  have hR : ∀ v : Fin 1 → ℝ, θ.Realize v := by
    intro v
    simp only [θ, Formula.realize_imp, realize_anKLtForm, realize_anKConstTerm, Term.realize_var,
      mLt_real, mConst_real, Formula.realize_iExs]
    intro hv
    refine ⟨fun _ ↦ f (v 0), ?_⟩
    have hv' : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
    rw [← hv', hbody]
    exact (hψ (v 0) (f (v 0))).mpr ⟨hv, rfl⟩
  intro x hx
  have hN := anPowerK_transfer_forall (M := N) θ hR ![x]
  simp only [θ, Formula.realize_imp, realize_anKLtForm, realize_anKConstTerm, Term.realize_var,
    Matrix.cons_val_zero, Formula.realize_iExs] at hN
  obtain ⟨w, hw⟩ := hN hx
  have hw' : w = fun _ ↦ w () := funext fun _ ↦ rfl
  rw [hw', hbody] at hw
  exact ⟨w (), hw⟩

/-- **Master Valuation Lemma**: if `ψ` defines the graph of a unary function in `ℝ` and `b ∈ N`
is positive infinite in an elementary extension `e : ℝ ↪ₑ N`, then every nonzero `y ∈ N`
with `ψ(b, y)` is Archimedean-equivalent to `b^s` for some exponent `s : K`. -/
private lemma exists_archEq_mPowK_of_graph {K : Subfield ℝ} {N : Type*}
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]
    [N ⊨ anPowerTheory K] [N ⊨ anPowerBotTheory] (e : ℝ ↪ₑ[anPowerLang K] N)
    {ψ : (anPowerLang K).Formula (Fin 2)}
    (huniq : ∀ x y₁ y₂ : N, ψ.Realize ![x, y₁] → ψ.Realize ![x, y₂] → y₁ = y₂)
    {b y : N} (hb_inf : ∀ r : ℝ, mLt (mConst r) b)
    (hψ : ψ.Realize ![b, y]) (hy_ne : y ≠ mConst 0) :
    ∃ s : K, AnBotArchEq y (mPowK K s b) := by
  classical
  have _ : Nonempty N := ⟨e 0⟩
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  by_contra hno
  push Not at hno
  let A := elemEmbRangeSubstructure e
  have hb_pos : mLt (mConst 0) b := hb_inf 0
  have hb_val : ∀ x ∈ A, x ≠ mConst 0 → ¬ AnBotArchEq b x :=
    not_archEq_of_pos_infinite e hb_inf
  obtain ⟨A_K, _, hA_K_eq, _, hg_pow⟩ := exists_anPowerK_extension_over_substructure A A.subtype
    b b hb_pos hb_val (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  obtain ⟨hb_mem, _⟩ := hg_pow 1
  rw [mPowK_one hb_pos] at hb_mem
  let y₁ : N := mAbs y
  let y₂ : N := mMul (mConst 2) y₁
  have hy₁_pos : mLt (mConst 0) y₁ := by
    change (0 : N) < mAbs y; rw [mAbs_eq_abs]; exact abs_pos.mpr hy_ne
  have hy₁_val : ∀ x ∈ A_K, x ≠ mConst 0 → ¬ AnBotArchEq y₁ x := by
    intro x hx hx_ne harch
    have hx_cl : x ∈ Substructure.closure anPowerBotLang
        ((A : Set N) ∪ (fun r : K ↦ mPowK K r b) '' ((⊤ : Submodule ℚ K) : Set K)) := by
      rw [Submodule.top_coe, Set.image_univ]
      exact hA_K_eq.le hx
    obtain ⟨a₁, s, _, ha₁_pos, hx_arch⟩ :=
      valGroup_closure_submodule A hb_pos hb_val (⊤ : Submodule ℚ K) hx_cl hx_ne
    rcases (mem_elemEmbRange_iff e a₁.val).mp a₁.property with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      have h : mLt (mConst (N := N) 0) (mConst r) := hr.symm ▸ ha₁_pos
      exact (mConst_lt_iff 0 r).mp h
    have ha₁_one : AnBotArchEq a₁.val (mConst 1) := by
      rw [← hr]
      refine ⟨⟨r, hr_pos, ?_⟩, ⟨r⁻¹, inv_pos.mpr hr_pos, ?_⟩⟩
      · rw [mAbs_mConst_eq, mAbs_mConst_eq, abs_of_pos hr_pos, abs_of_pos zero_lt_one,
          ← mConst_mul, mul_one]
        exact mLe_refl _
      · rw [mAbs_mConst_eq, mAbs_mConst_eq, abs_of_pos hr_pos, abs_of_pos zero_lt_one,
          ← mConst_mul, inv_mul_cancel₀ hr_pos.ne']
        exact mLe_refl _
    have hmul_arch : AnBotArchEq (mMul a₁.val (mPowK K s b)) (mPowK K s b) := by
      have h := anBotArchEq_mul ha₁_one (anBotArchEq_refl (mPowK K s b))
      rwa [mOne_mul] at h
    exact hno s (anBotArchEq_trans (anBotArchEq_abs y)
      (anBotArchEq_trans harch (anBotArchEq_trans hx_arch hmul_arch)))
  have h1_lt_2 : (1 : N) < mConst 2 := (mConst_lt_iff 1 2).mpr (by norm_num)
  have hy₁_lt_y₂ : y₁ < y₂ := by
    change y₁ < mConst 2 * y₁
    have hpos : (0 : N) < y₁ := hy₁_pos
    nlinarith
  have hcut : ∀ x : A_K, (mLe x.val y₁ ↔ mLe x.val y₂) ∧ (mLe y₁ x.val ↔ mLe y₂ x.val) := by
    intro x
    rcases le_or_gt x.val (0 : N) with hx0 | hx0
    · have h1 : x.val < y₁ := lt_of_le_of_lt hx0 hy₁_pos
      have h2 : x.val < y₂ := lt_trans h1 hy₁_lt_y₂
      exact ⟨⟨fun _ ↦ h2.le, fun _ ↦ h1.le⟩,
        ⟨fun h ↦ (not_le.mpr h1 h).elim, fun h ↦ (not_le.mpr h2 h).elim⟩⟩
    · have hnot : ¬ AnBotArchEq y₁ x.val := hy₁_val x.val x.property hx0.ne'
      have hno_between : ¬ (y₁ ≤ x.val ∧ x.val ≤ y₂) := by
        rintro ⟨h1, h2⟩
        apply hnot
        refine ⟨⟨1, zero_lt_one, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
        · change mAbs y₁ ≤ mConst 1 * mAbs x.val
          rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hy₁_pos, abs_of_pos hx0,
            show mConst (N := N) 1 = 1 from rfl, one_mul]
          exact h1
        · change mAbs x.val ≤ mConst 2 * mAbs y₁
          rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hx0, abs_of_pos hy₁_pos]
          exact h2
      rcases lt_or_ge x.val y₁ with hlt | hge
      · have h2 : x.val < y₂ := lt_trans hlt hy₁_lt_y₂
        exact ⟨⟨fun _ ↦ h2.le, fun _ ↦ hlt.le⟩,
          ⟨fun h ↦ (not_le.mpr hlt h).elim, fun h ↦ (not_le.mpr h2 h).elim⟩⟩
      · have hgt : y₂ < x.val := lt_of_not_ge (fun hle ↦ hno_between ⟨hge, hle⟩)
        have h1 : y₁ < x.val := lt_trans hy₁_lt_y₂ hgt
        exact ⟨⟨fun h ↦ (not_le.mpr h1 h).elim, fun h ↦ (not_le.mpr hgt h).elim⟩,
          ⟨fun _ ↦ hgt.le, fun _ ↦ h1.le⟩⟩
  obtain ⟨A_K', g', _, hg'_A, hg'_pow⟩ :=
    exists_anPowerK_extension_over_substructure A_K A_K.subtype
      y₁ y₂ hy₁_pos hy₁_val (fun x ↦ (hcut x).1) (fun x ↦ (hcut x).2)
  obtain ⟨hb', hgb'⟩ := hg'_A ⟨b, hb_mem⟩
  obtain ⟨hy₁'0, hgy₁'0⟩ := hg'_pow 1
  have hy₁' : y₁ ∈ A_K' := mPowK_one (K := K) hy₁_pos ▸ hy₁'0
  have hgy₁' : g' ⟨y₁, hy₁'⟩ = y₂ := by
    have heq : (⟨y₁, hy₁'⟩ : A_K') = ⟨mPowK K 1 y₁, hy₁'0⟩ :=
      Subtype.ext (mPowK_one (K := K) hy₁_pos).symm
    rw [heq, hgy₁'0, mPowK_one (K := K) (lt_trans hy₁_pos hy₁_lt_y₂)]
  have hy_in : ∃ hy' : y ∈ A_K', g' ⟨y, hy'⟩ = mMul (mConst 2) y := by
    rcases lt_or_gt_of_ne hy_ne with hneg | hpos
    · have hy_eq : y = mNeg y₁ := by
        change y = -(mAbs y); rw [mAbs_eq_abs, abs_of_neg hneg]; ring
      have hy' : y ∈ A_K' := by
        rw [hy_eq]; exact substructure_mNeg_mem (substructureToBot (K := K) A_K') hy₁'
      refine ⟨hy', ?_⟩
      let gBot := embeddingToBot g'
      have heq : (⟨y, hy'⟩ : substructureToBot (K := K) A_K') =
          ⟨mNeg y₁, substructure_mNeg_mem (substructureToBot (K := K) A_K') hy₁'⟩ :=
        Subtype.ext hy_eq
      change gBot ⟨y, hy'⟩ = mMul (mConst 2) y
      rw [heq, subEmb_mNeg gBot ⟨y₁, hy₁'⟩]
      change -(g' ⟨y₁, hy₁'⟩) = mConst 2 * y
      rw [hgy₁', hy_eq]
      change -(mConst 2 * y₁) = mConst 2 * (-y₁)
      ring
    · have hy_eq : y = y₁ := by
        change y = mAbs y; rw [mAbs_eq_abs, abs_of_pos hpos]
      have hy' : y ∈ A_K' := hy_eq ▸ hy₁'
      refine ⟨hy', ?_⟩
      have heq : (⟨y, hy'⟩ : A_K') = ⟨y₁, hy₁'⟩ := Subtype.ext hy_eq
      rw [heq, hgy₁', hy_eq]
  obtain ⟨hy', hgy'⟩ := hy_in
  have hpe := (hasQuantifierElimination_anPowerTheory K).isPartialElementaryMap g'
  have hiff : ψ.Realize ![b, y] ↔ ψ.Realize ![b, mMul (mConst 2) y] :=
    (iff_of_eq (congrArg ψ.Realize (funext fun i ↦ by fin_cases i <;> rfl))).trans
      (((isPartialElementaryMap_iff.mp hpe) 2 ψ ![⟨b, hb'⟩, ⟨y, hy'⟩]).trans
        (iff_of_eq (congrArg ψ.Realize (funext fun i ↦ by
          fin_cases i
          · exact hgb'
          · exact hgy'))))
  have hy_eq_2y : y = mMul (mConst 2) y := huniq b y (mMul (mConst 2) y) hψ (hiff.mp hψ)
  have h2eq : mConst (N := N) 2 = 1 + 1 := by
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this, mConst_add]; rfl
  change y = mConst 2 * y at hy_eq_2y
  rw [h2eq] at hy_eq_2y
  exact hy_ne (by change y = 0; linarith)

/-- **Polynomial Boundedness of $\mathbb{R}_{\mathrm{an}}^K$**. -/
theorem isPolynomiallyBounded_anPower_proof (K : Subfield ℝ) :
    (toOMinimalStructureOfRealExpansion (isOMinimal_anPower_proof K)).IsPolynomiallyBounded := by
  classical
  intro f hf
  obtain ⟨a, ψ, hψ⟩ :=
    exists_formula_graph_of_eventuallyDefinable (isOMinimal_anPower_proof K) hf
  by_contra hno
  push Not at hno
  obtain ⟨N, sN, _, _, _, _, e, hsat⟩ := exists_saturated_anPower_extension K
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hcard0 := card_empty_lt_succ_real
  let v : (anPowerLang K).Term (Empty ⊕ Unit) := Term.var (Sum.inr ())
  let gtR (R : ℝ) : (anPowerLang K).Formula (Empty ⊕ Unit) := anKLtForm K (anKConstTerm K R) v
  let growK (k : ℕ) : (anPowerLang K).Formula (Empty ⊕ Unit) :=
    let xT : (anPowerLang K).Term ((Empty ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inr ()))
    let yT : (anPowerLang K).Term ((Empty ⊕ Unit) ⊕ Unit) := Term.var (Sum.inr ())
    let ψ' : (anPowerLang K).Formula ((Empty ⊕ Unit) ⊕ Unit) :=
      ψ.relabel (fun i : Fin 2 ↦ match i with | 0 => Sum.inl (Sum.inr ()) | 1 => Sum.inr ())
    let powT := anPowKTerm K (k : K) xT
    (ψ' ⊓ (anKLtForm K powT yT ⊔
      anKLtForm K powT (anKMulTerm K (anKConstTerm K (-1)) yT))).iExs Unit
  have hgrow_iff : ∀ {P : Type 0} [(anPowerLang K).Structure P] [anPowerBotLang.Structure P]
      [(anPowerBotToK K).IsExpansionOn P] (k : ℕ) (x : P),
      (growK k).Realize (Sum.elim Empty.elim (fun _ ↦ x)) ↔
        ∃ y : P, ψ.Realize ![x, y] ∧
          (mLt (mPowK K (k : K) x) y ∨ mLt (mPowK K (k : K) x) (mMul (mConst (-1)) y)) := by
    intro P _ _ _ k x
    simp only [growK, Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup,
      Formula.realize_relabel, realize_anKLtForm, realize_anPowKTerm, realize_anKMulTerm,
      realize_anKConstTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨w, h1, h2⟩
      refine ⟨w (), ?_, h2⟩
      have hvec : (Sum.elim (Sum.elim Empty.elim (fun _ ↦ x)) w ∘
          fun i : Fin 2 ↦ match i with | 0 => Sum.inl (Sum.inr ()) | 1 => Sum.inr ()) =
          ![x, w ()] := by ext i; fin_cases i <;> rfl
      rwa [hvec] at h1
    · rintro ⟨y, h1, h2⟩
      refine ⟨fun _ ↦ y, ?_, h2⟩
      have hvec : (Sum.elim (Sum.elim Empty.elim (fun _ ↦ x)) (fun _ ↦ y) ∘
          fun i : Fin 2 ↦ match i with | 0 => Sum.inl (Sum.inr ()) | 1 => Sum.inr ()) =
          ![x, y] := by ext i; fin_cases i <;> rfl
      rwa [hvec]
  let p : Set ((anPowerLang K).Formula (Empty ⊕ Unit)) :=
    {θ | (∃ R : ℝ, θ = gtR R) ∨ (∃ k : ℕ, θ = growK k)}
  have hp_fin : (anPowerLang K).IsFinitelySatisfiableOver (Empty.elim : Empty → N) p := by
    intro s hs
    have hreal_grow : ∀ (j : ℕ) (t : ℝ), a < t → 1 < t → t ^ j < |f t| →
        (growK j).Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) t)) := by
      intro j t hta ht1 htpow
      have hrealR : (growK j).Realize (Sum.elim Empty.elim (fun _ ↦ t)) := by
        rw [hgrow_iff]
        refine ⟨f t, (hψ t (f t)).mpr ⟨hta, rfl⟩, ?_⟩
        have ht_pos : 0 < t := zero_lt_one.trans ht1
        have hpow_eq : mPowK K (j : K) t = t ^ j := by
          simp only [mPowK_real, ht_pos, ↓reduceIte]
          change t ^ ((j : ℕ) : ℝ) = t ^ j
          exact Real.rpow_natCast t j
        rw [hpow_eq]
        simp only [mLt_real, mMul_real, mConst_real]
        rcases lt_or_ge (f t) 0 with hfn | hfp
        · right
          rw [abs_of_neg hfn] at htpow
          linarith
        · left
          rwa [abs_of_nonneg hfp] at htpow
      have hN := (e.map_formula (growK j) (Sum.elim Empty.elim (fun _ ↦ t))).mpr hrealR
      have hcomp : e ∘ Sum.elim Empty.elim (fun _ : Unit ↦ t) =
          Sum.elim Empty.elim (fun _ : Unit ↦ mConst (N := N) t) := by
        ext u; cases u with
        | inl z => exact z.elim
        | inr _ => exact elemEmb_eq_mConst e t
      rwa [hcomp] at hN
    have hbounds : ∃ (R : ℝ) (k : ℕ), ∀ t : ℝ, max R (max a 1) < t → t ^ k < |f t| →
        ∀ θ ∈ s, θ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) t)) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨a, 0, fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert θ s _ ih =>
        obtain ⟨R₀, k₀, hih⟩ := ih (fun χ hχ ↦ hs (Finset.mem_insert_of_mem hχ))
        rcases hs (Finset.mem_insert_self θ s) with ⟨r₀, rfl⟩ | ⟨j₀, rfl⟩
        · refine ⟨max R₀ r₀, k₀, fun t ht htpow χ hχ ↦ ?_⟩
          rcases Finset.mem_insert.mp hχ with rfl | hχs
          · simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
              realize_anKConstTerm, mConst_lt_iff]
            exact lt_of_le_of_lt ((le_max_right R₀ r₀).trans (le_max_left _ _)) ht
          · have ht₀ : max R₀ (max a 1) < t :=
              lt_of_le_of_lt (max_le_max_right (max a 1) (le_max_left R₀ r₀)) ht
            exact hih t ht₀ htpow χ hχs
        · refine ⟨R₀, max k₀ j₀, fun t ht htpow χ hχ ↦ ?_⟩
          have ht1 : 1 < t :=
            lt_of_le_of_lt ((le_max_right a 1).trans (le_max_right R₀ _)) ht
          have hta : a < t :=
            lt_of_le_of_lt ((le_max_left a 1).trans (le_max_right R₀ _)) ht
          rcases Finset.mem_insert.mp hχ with rfl | hχs
          · have hpow_j : t ^ j₀ < |f t| :=
              lt_of_le_of_lt (pow_le_pow_right₀ ht1.le (le_max_right k₀ j₀)) htpow
            exact hreal_grow j₀ t hta ht1 hpow_j
          · have hpow_k : t ^ k₀ < |f t| :=
              lt_of_le_of_lt (pow_le_pow_right₀ ht1.le (le_max_left k₀ j₀)) htpow
            exact hih t ht hpow_k χ hχs
    obtain ⟨R, k, hsat_s⟩ := hbounds
    have hex : ∃ t : ℝ, max R (max a 1) < t ∧ t ^ k < |f t| := by
      have hnot := hno k
      rw [Filter.frequently_atTop] at hnot
      obtain ⟨t, ht_ge, ht_gt⟩ := hnot (max R (max a 1) + 1)
      exact ⟨t, by linarith, ht_gt⟩
    obtain ⟨t, ht_gt, ht_pow⟩ := hex
    exact ⟨fun _ ↦ mConst t, hsat_s t ht_gt ht_pow⟩
  obtain ⟨b, hb⟩ :=
    (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard0 Empty.elim p hp_fin
  have hb_inf : ∀ R : ℝ, mLt (mConst R) b := fun R ↦ by
    have h := hb (gtR R) (Or.inl ⟨R, rfl⟩)
    simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
      realize_anKConstTerm] at h
    exact h
  have hgrow_b : ∀ k : ℕ, ∃ y : N, ψ.Realize ![b, y] ∧
      mLt (mPowK K (k : K) b) (mAbs y) := fun k ↦ by
    obtain ⟨y, hyψ, hlt⟩ := (hgrow_iff k b).mp (hb (growK k) (Or.inr ⟨k, rfl⟩))
    refine ⟨y, hyψ, ?_⟩
    change mPowK K (k : K) b < mAbs y
    rw [mAbs_eq_abs]
    rcases hlt with h1 | h2
    · exact lt_of_lt_of_le h1 (le_abs_self y)
    · have h2' : mPowK K (k : K) b < -y := by
        change mPowK K (k : K) b < mConst (-1) * y at h2
        have hm1 : mConst (N := N) (-1) = -1 := by
          have h := mConst_add (N := N) (-1) 1
          rw [neg_add_cancel] at h
          change (0 : N) = mConst (-1) + 1 at h
          linarith
        rw [hm1, neg_one_mul] at h2
        exact h2
      exact lt_of_lt_of_le h2' (neg_le_abs y)
  obtain ⟨y, hyψ, hy0⟩ := hgrow_b 0
  have hb_pos : mLt (mConst 0) b := hb_inf 0
  have hy_ne : y ≠ mConst 0 := by
    intro h0
    rw [h0, mAbs_mConst_eq, abs_zero, Nat.cast_zero, mPowK_zero hb_pos] at hy0
    have h10 : (1 : N) < 0 := hy0
    linarith [zero_lt_one (α := N)]
  have huniq := graph_unique_transfer (N := N) hψ
  obtain ⟨s, harch⟩ := exists_archEq_mPowK_of_graph e huniq hb_inf hyψ hy_ne
  obtain ⟨C, hC, hle⟩ := harch.1
  obtain ⟨k, hk⟩ := exists_nat_gt (s.val + 1)
  obtain ⟨y', hy'ψ, hyk⟩ := hgrow_b k
  have hy'_eq : y' = y := huniq b y' y hy'ψ hyψ
  rw [hy'_eq] at hyk
  have hs_pos : (0 : N) < mPowK K s b := mPowK_pos s hb_pos
  have hle' : mAbs y ≤ mConst C * mPowK K s b := by
    change mAbs y ≤ mConst C * mAbs (mPowK K s b) at hle
    rwa [mAbs_eq_abs (x := mPowK K s b), abs_of_pos hs_pos] at hle
  have hC_lt_b : mConst C < b := hb_inf C
  have hstep1 : mConst C * mPowK K s b < mPowK K (s + 1) b := by
    rw [mPowK_add_exp s 1 hb_pos, mPowK_one hb_pos]
    change mConst C * mPowK K s b < mPowK K s b * b
    rw [mul_comm (mPowK K s b) b]
    exact mul_lt_mul_of_pos_right hC_lt_b hs_pos
  have hstep2 : mPowK K (s + 1) b < mPowK K (k : K) b :=
    mPowK_lt_mPowK_of_gt_one (by change s.val + 1 < (k : ℝ); exact hk) (hb_inf 1)
  have hyk' : mPowK K (k : K) b < mAbs y := hyk
  linarith

/-- **Exact Exponent Field of $\mathbb{R}_{\mathrm{an}}^K$**: the definable exponents of the
induced geometric o-minimal structure coincide with `(K : Set ℝ)`. -/
theorem definableExponents_anPower_proof (K : Subfield ℝ) :
    (toOMinimalStructureOfRealExpansion (isOMinimal_anPower_proof K)).definableExponents =
      ↑K := by
  classical
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨a, ψ, hψ⟩ :=
      exists_formula_graph_of_eventuallyDefinable (isOMinimal_anPower_proof K)
        (OMinimalStructure.mem_definableExponents_iff.mp hr)
    obtain ⟨N, sN, _, _, _, _, e, hsat⟩ := exists_saturated_anPower_extension K
    let _ : LinearOrder N := anPowerBotLinearOrder N
    let _ : Field N := anPowerBotField N
    have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
    have hcard0 := card_empty_lt_succ_real
    let v : (anPowerLang K).Term (Empty ⊕ Unit) := Term.var (Sum.inr ())
    let gtR (R : ℝ) : (anPowerLang K).Formula (Empty ⊕ Unit) := anKLtForm K (anKConstTerm K R) v
    let p : Set ((anPowerLang K).Formula (Empty ⊕ Unit)) := Set.range gtR
    have hp_fin : (anPowerLang K).IsFinitelySatisfiableOver (Empty.elim : Empty → N) p := by
      intro s hs
      have hM : ∃ M : ℝ, ∀ θ ∈ s,
          θ.Realize (Sum.elim Empty.elim (fun _ ↦ mConst (N := N) M)) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert θ s _ ih =>
          obtain ⟨M₀, hM₀⟩ := ih (fun χ hχ ↦ hs (Finset.mem_insert_of_mem hχ))
          obtain ⟨R₀, rfl⟩ := hs (Finset.mem_insert_self θ s)
          refine ⟨max M₀ (R₀ + 1), fun χ hχ ↦ ?_⟩
          rcases Finset.mem_insert.mp hχ with rfl | hχs
          · simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
              realize_anKConstTerm, mConst_lt_iff]
            linarith [le_max_right M₀ (R₀ + 1)]
          · obtain ⟨R₁, rfl⟩ := hs (Finset.mem_insert_of_mem hχs)
            have h1 := hM₀ (gtR R₁) hχs
            simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
              realize_anKConstTerm, mConst_lt_iff] at h1 ⊢
            exact lt_of_lt_of_le h1 (le_max_left _ _)
      obtain ⟨M, hM⟩ := hM
      exact ⟨fun _ ↦ mConst M, hM⟩
    obtain ⟨b, hb⟩ :=
      (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard0 Empty.elim p hp_fin
    have hb_inf : ∀ R : ℝ, mLt (mConst R) b := fun R ↦ by
      have h := hb (gtR R) ⟨R, rfl⟩
      simp only [gtR, realize_anKLtForm, v, Term.realize_var, Sum.elim_inr,
        realize_anKConstTerm] at h
      exact h
    obtain ⟨y, hyψ⟩ := graph_exists_transfer (N := N) hψ b (hb_inf a)
    have hy_pos : mLt (mConst 0) y := by
      let θ : (anPowerLang K).Formula (Fin 2) :=
        (anKLtForm K (anKConstTerm K (max a 0)) (Term.var 0) ⊓ ψ).imp
          (anKLtForm K (anKConstTerm K 0) (Term.var 1))
      have hN := anPowerK_transfer_forall (M := N) θ (fun w ↦ by
        simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
          realize_anKConstTerm, Term.realize_var, mLt_real, mConst_real]
        rintro ⟨hw0, hwψ⟩
        have hw' : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
        rw [← hw'] at hwψ
        obtain ⟨_, hw1_eq⟩ := (hψ (w 0) (w 1)).mp hwψ
        rw [hw1_eq]
        exact Real.rpow_pos_of_pos (lt_of_le_of_lt (le_max_right a 0) hw0) r) ![b, y]
      simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
        realize_anKConstTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hN
      exact hN ⟨hb_inf (max a 0), hyψ⟩
    have huniq := graph_unique_transfer (N := N) hψ
    obtain ⟨s, harch⟩ := exists_archEq_mPowK_of_graph e huniq hb_inf hyψ hy_pos.2.symm
    have hrs : r = s.val := by
      by_contra hne
      have hb_pos : mLt (mConst 0) b := hb_inf 0
      have hs_pos : (0 : N) < mPowK K s b := mPowK_pos s hb_pos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨C, hC, hle⟩ := harch.2
        have hle' : mPowK K s b ≤ mConst C * y := by
          change mAbs (mPowK K s b) ≤ mConst C * mAbs y at hle
          rwa [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hs_pos, abs_of_pos hy_pos] at hle
        let ε : ℝ := s.val - r
        have hε : 0 < ε := sub_pos.mpr hlt
        let T : ℝ := max (max a 1) ((C + 1) ^ ε⁻¹)
        let θ : (anPowerLang K).Formula (Fin 2) :=
          (anKLtForm K (anKConstTerm K T) (Term.var 0) ⊓ ψ).imp
            (anKLtForm K (anKMulTerm K (anKConstTerm K C) (Term.var 1))
              (anPowKTerm K s (Term.var 0)))
        have hN := anPowerK_transfer_forall (M := N) θ (fun w ↦ by
          simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
            realize_anKConstTerm, realize_anKMulTerm, realize_anPowKTerm, Term.realize_var,
            mLt_real, mConst_real, mMul_real, mPowK_real]
          rintro ⟨hwT, hwψ⟩
          have hw' : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
          rw [← hw'] at hwψ
          obtain ⟨_, hw1_eq⟩ := (hψ (w 0) (w 1)).mp hwψ
          rw [hw1_eq]
          have hw1 : 1 < w 0 := lt_of_le_of_lt ((le_max_right a 1).trans (le_max_left _ _)) hwT
          have hwpos : 0 < w 0 := zero_lt_one.trans hw1
          simp only [hwpos, ↓reduceIte]
          have hC1_pos : 0 < C + 1 := by linarith
          have hbase : (C + 1) ^ ε⁻¹ < w 0 := lt_of_le_of_lt (le_max_right _ _) hwT
          have hpow : C + 1 < w 0 ^ ε := by
            have h := Real.rpow_lt_rpow (Real.rpow_nonneg hC1_pos.le ε⁻¹) hbase hε
            rwa [← Real.rpow_mul hC1_pos.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h
          have hC_lt : C < w 0 ^ ε := by linarith
          have hrpos : 0 < w 0 ^ r := Real.rpow_pos_of_pos hwpos r
          have hmul := mul_lt_mul_of_pos_right hC_lt hrpos
          rw [← Real.rpow_add hwpos, show ε + r = s.val by ring] at hmul
          exact hmul) ![b, y]
        simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
          realize_anKConstTerm, realize_anKMulTerm, realize_anPowKTerm, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hN
        have hltN : mConst C * y < mPowK K s b := hN ⟨hb_inf T, hyψ⟩
        linarith
      · obtain ⟨C, hC, hle⟩ := harch.1
        have hle' : y ≤ mConst C * mPowK K s b := by
          change mAbs y ≤ mConst C * mAbs (mPowK K s b) at hle
          rwa [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hy_pos, abs_of_pos hs_pos] at hle
        let ε : ℝ := r - s.val
        have hε : 0 < ε := sub_pos.mpr hgt
        let T : ℝ := max (max a 1) ((C + 1) ^ ε⁻¹)
        let θ : (anPowerLang K).Formula (Fin 2) :=
          (anKLtForm K (anKConstTerm K T) (Term.var 0) ⊓ ψ).imp
            (anKLtForm K (anKMulTerm K (anKConstTerm K C) (anPowKTerm K s (Term.var 0)))
              (Term.var 1))
        have hN := anPowerK_transfer_forall (M := N) θ (fun w ↦ by
          simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
            realize_anKConstTerm, realize_anKMulTerm, realize_anPowKTerm, Term.realize_var,
            mLt_real, mConst_real, mMul_real, mPowK_real]
          rintro ⟨hwT, hwψ⟩
          have hw' : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
          rw [← hw'] at hwψ
          obtain ⟨_, hw1_eq⟩ := (hψ (w 0) (w 1)).mp hwψ
          rw [hw1_eq]
          have hw1 : 1 < w 0 := lt_of_le_of_lt ((le_max_right a 1).trans (le_max_left _ _)) hwT
          have hwpos : 0 < w 0 := zero_lt_one.trans hw1
          simp only [hwpos, ↓reduceIte]
          have hC1_pos : 0 < C + 1 := by linarith
          have hbase : (C + 1) ^ ε⁻¹ < w 0 := lt_of_le_of_lt (le_max_right _ _) hwT
          have hpow : C + 1 < w 0 ^ ε := by
            have h := Real.rpow_lt_rpow (Real.rpow_nonneg hC1_pos.le ε⁻¹) hbase hε
            rwa [← Real.rpow_mul hC1_pos.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h
          have hC_lt : C < w 0 ^ ε := by linarith
          have hspos : 0 < w 0 ^ s.val := Real.rpow_pos_of_pos hwpos s.val
          have hmul := mul_lt_mul_of_pos_right hC_lt hspos
          rw [← Real.rpow_add hwpos, show ε + s.val = r by ring] at hmul
          exact hmul) ![b, y]
        simp only [θ, Formula.realize_imp, Formula.realize_inf, realize_anKLtForm,
          realize_anKConstTerm, realize_anKMulTerm, realize_anPowKTerm, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hN
        have hltN : mConst C * mPowK K s b < y := hN ⟨hb_inf T, hyψ⟩
        linarith
    exact hrs ▸ s.property
  · rw [← OMinimalStructure.isExpansion_powerFunctionFamily_iff_subset_definableExponents]
    intro n f hf
    exact isExpansion_toOMinimalStructureOfRealExpansion (isOMinimal_anPower_proof K)
      (mem_anPowerFamily_iff.mpr (Or.inr hf))

/-- **Complete Proof (under standard Lean axioms) of Miller's Polynomially Bounded Analytic
Power-Field Theorem for
$\mathbb{R}_{\mathrm{an}}^K$**. -/
theorem miller_analyticPowerField_oMinimal_proof (K : Subfield ℝ) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (anPowerFamily K) S →
        IsExistentialDefinableIn (anPowerFamily K) Sᶜ) ∧
    (realExpansionTheory (anPowerFamily K)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (anPowerFamily K)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K :=
  ⟨isExistentialDefinableIn_anPower_compl K,
   isModelComplete_anPowerTheory K,
   isOMinimal_anPower_proof K,
   isPolynomiallyBounded_anPower_proof K,
   definableExponents_anPower_proof K⟩

end Real

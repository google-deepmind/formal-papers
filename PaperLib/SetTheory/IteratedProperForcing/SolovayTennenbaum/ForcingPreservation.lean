module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.GenericExtension

/-!
# Syntactic Forcing Formulas and CCC Cardinal/Cofinality Preservation

Syntactic first-order formulas (under standard Lean axioms) in `Language.set` (for unordered
pairs, Kuratowski pairs, relation membership, single-valuedness, forcing preorders, injections,
antichains, and internal ccc), together with their realization and Kunen forcing characterizations,
followed by the ccc covering lemma and full preservation of ordinals, inner-model cardinals,
inner-model regular cardinals, and $\omega_1^M$ across any $M$-ccc generic extension
`M.genericExtension G`.

## Main declarations

- `ZFClass.upairFormula`, `ZFClass.pairFormula`, `ZFClass.pairMemFormula`,
  `ZFClass.singleValFormula`, `ZFClass.posetFormula`, `ZFClass.funcFormula`, `ZFClass.injFormula`,
  `ZFClass.antichainFormula`, `ZFClass.cccFormula`, and their `realize_*` / `forces_*` theorems.
- `ZFSet.nameVal_rank_le`, `ZFClass.ord_mem_genericExtension_iff`.
- `ZFClass.ccc_covering_func`.
- `ZFClass.ccc_isInnerModelRegularCardinal_iff`, `ZFClass.ccc_isInnerModelCardinal_iff`,
  `ZFClass.ccc_modelOmegaOne_eq`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

private lemma pair_left_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

private lemma pair_right_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

/-- Bound-variable term `Term.var (.inr i)` in `Language.set` with `Empty` constants. -/
abbrev setVar {n : ℕ} (i : Fin n) : Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (.inr i)

private lemma eval_setVar {M : ZFClass.{u}} {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    ZFClass.evalNameM (setVar i) Empty.elim xs = xs i := rfl

namespace ZFSet

/-- The von Neumann rank of `nameVal G τ` never exceeds the rank of the name `τ`. -/
theorem nameVal_rank_le (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    (nameVal G τ).rank ≤ τ.rank := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [ZFSet.rank_le_iff]
    intro y hy
    obtain ⟨σ, _, _, hmem, rfl⟩ := mem_nameVal_iff.mp hy
    exact (ih σ (rank_lt_of_pair_mem hmem)).trans_lt (rank_lt_of_pair_mem hmem)

/-- `upairName` respects `StFrcsEq` in both arguments. -/
theorem StFrcsEq.upairName_congr {pSet leSet one p s s' t t' : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (hs : StFrcsEq pSet leSet p s s') (ht : StFrcsEq pSet leSet p t t') :
    StFrcsEq pSet leSet p (upairName one s t) (upairName one s' t') := by
  have hp : p ∈ pSet := hs.mem_poset
  rw [stFrcsEq_iff]
  refine ⟨hp, fun σ u hmem _ q hq hqp _ ↦ ?_, fun σ u hmem _ q hq hqp _ ↦ ?_⟩
  · rw [upairName_def] at hmem
    rcases mem_insert_iff.mp hmem with h1 | h2
    · obtain ⟨rfl, hu⟩ := pair_injective h1
      exact ⟨q, hq, hP.2.2.1 q hq, s', one,
        by rw [upairName_def]; exact mem_insert_iff.mpr (.inl rfl),
        hP.1, hP.2.2.2.2 q hq, hs.mono hP hq hqp⟩
    · obtain ⟨rfl, hu⟩ := pair_injective (mem_singleton.mp h2)
      exact ⟨q, hq, hP.2.2.1 q hq, t', one,
        by rw [upairName_def]; exact mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)),
        hP.1, hP.2.2.2.2 q hq, ht.mono hP hq hqp⟩
  · rw [upairName_def] at hmem
    rcases mem_insert_iff.mp hmem with h1 | h2
    · obtain ⟨rfl, hu⟩ := pair_injective h1
      exact ⟨q, hq, hP.2.2.1 q hq, s, one,
        by rw [upairName_def]; exact mem_insert_iff.mpr (.inl rfl),
        hP.1, hP.2.2.2.2 q hq, hs.symm.mono hP hq hqp⟩
    · obtain ⟨rfl, hu⟩ := pair_injective (mem_singleton.mp h2)
      exact ⟨q, hq, hP.2.2.1 q hq, t, one,
        by rw [upairName_def]; exact mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)),
        hP.1, hP.2.2.2.2 q hq, ht.symm.mono hP hq hqp⟩

end ZFSet

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 1. Syntactic Formulas for Pairs, Functions, Posets, Antichains, and CCC -/

/-- Parameter-free formula asserting `u = {a, b}`. -/
def upairFormula {n : ℕ} (a b u : Fin n) : Language.set.BoundedFormula Empty n :=
  ((setVar a).bdMem (setVar u)) ⊓ ((setVar b).bdMem (setVar u)) ⊓
    BoundedFormula.all
      (((setVar (Fin.last n)).bdMem (setVar u.castSucc)) ⟹
        ((setVar (Fin.last n)).bdEqual (setVar a.castSucc) ⊔
         (setVar (Fin.last n)).bdEqual (setVar b.castSucc)))

theorem upairFormula_def {n : ℕ} (a b u : Fin n) :
    upairFormula a b u =
      (((setVar a).bdMem (setVar u)) ⊓ ((setVar b).bdMem (setVar u)) ⊓
        BoundedFormula.all
          (((setVar (Fin.last n)).bdMem (setVar u.castSucc)) ⟹
            ((setVar (Fin.last n)).bdEqual (setVar a.castSucc) ⊔
             (setVar (Fin.last n)).bdEqual (setVar b.castSucc)))) := rfl

@[simp]
theorem realize_upairFormula (hM : M.IsTransitiveClass) {n : ℕ} (a b u : Fin n) (xs : Fin n → M) :
    (upairFormula a b u).Realize Empty.elim xs ↔
      (xs u).val = ({(xs a).val, (xs b).val} : ZFSet.{u}) := by
  simp only [upairFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem, relMap_memSymb, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hall⟩
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases hall ⟨z, hM.mem_of_mem (xs u).property hz⟩ hz with rfl | rfl
      · exact ZFSet.mem_insert_iff.mpr (.inl rfl)
      · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
    · rcases ZFSet.mem_insert_iff.mp hz with rfl | h
      · exact ha
      · rw [ZFSet.mem_singleton.mp h]; exact hb
  · intro hEq
    refine ⟨⟨?_, ?_⟩, fun z hz ↦ ?_⟩
    · rw [hEq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
    · rw [hEq]; exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
    · rw [hEq] at hz
      rcases ZFSet.mem_insert_iff.mp hz with h | h
      · exact .inl h
      · exact .inr (ZFSet.mem_singleton.mp h)

/-- Kunen forcing characterization of `upairFormula`. -/
theorem forces_upairFormula_iff (hM : M.IsTransitiveClass) {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {n : ℕ} (a b u : Fin n) (xs : Fin n → M) :
    M.StFrcs pSet leSet Empty.elim (upairFormula a b u) p xs ↔
      ZFSet.StFrcsEq pSet leSet p (xs u).val (ZFSet.upairName one (xs a).val (xs b).val) := by
  rw [upairFormula_def, stFrcs_inf_iff hP, stFrcs_inf_iff hP, forces_bdMem, forces_bdMem,
    stFrcs_all]
  simp only [eval_setVar, stFrcs_imp, forces_bdMem, forces_sup_iff hP, forces_equal,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hp, hall⟩
    rw [ZFSet.stFrcsEq_iff]
    refine ⟨hp, fun σ s hmem hsP q hq hqp hqs ↦ ?_, fun σ s hmem _ q hq hqp _ ↦ ?_⟩
    · have hσM : σ ∈ M := pair_left_mem hM (hM.mem_of_mem (xs u).property hmem)
      have hσu : ZFSet.StFrcsMem pSet leSet q σ (xs u).val :=
        ZFSet.StFrcsMem.of_pair_mem hP hq hmem hsP hqs (ZFSet.StFrcsEq.refl hP hq σ)
      obtain ⟨r, hr, hrq, hdisj⟩ :=
        ((hall ⟨σ, hσM⟩).2 q hq hqp hσu).2 q hq (hP.2.2.1 q hq)
      rcases hdisj with hEq | hEq
      · exact ⟨r, hr, hrq, (xs a).val, one,
          by rw [ZFSet.upairName_def]; exact ZFSet.mem_insert_iff.mpr (.inl rfl),
          hP.1, hP.2.2.2.2 r hr, hEq⟩
      · exact ⟨r, hr, hrq, (xs b).val, one,
          by rw [ZFSet.upairName_def]
             exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)),
          hP.1, hP.2.2.2.2 r hr, hEq⟩
    · rw [ZFSet.upairName_def] at hmem
      rcases ZFSet.mem_insert_iff.mp hmem with h1 | h2
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1
        exact (ZFSet.stFrcsMem_iff.mp ha).2 q hq hqp
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)
        exact (ZFSet.stFrcsMem_iff.mp hb).2 q hq hqp
  · intro hEq
    have hp : p ∈ pSet := hEq.mem_poset
    have ha : ZFSet.StFrcsMem pSet leSet p (xs a).val (xs u).val :=
      (ZFSet.StFrcsMem.of_pair_mem hP hp
        (by rw [ZFSet.upairName_def]; exact ZFSet.mem_insert_iff.mpr (.inl rfl))
        hP.1 (hP.2.2.2.2 p hp) (ZFSet.StFrcsEq.refl hP hp _)).congr_right hP hEq.symm
    have hb : ZFSet.StFrcsMem pSet leSet p (xs b).val (xs u).val :=
      (ZFSet.StFrcsMem.of_pair_mem hP hp
        (by rw [ZFSet.upairName_def]
            exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
        hP.1 (hP.2.2.2.2 p hp) (ZFSet.StFrcsEq.refl hP hp _)).congr_right hP hEq.symm
    refine ⟨⟨ha, hb⟩, hp, fun τ ↦ ⟨hp, fun q hq hqp hτu ↦ ⟨hq, fun r hr hrq ↦ ?_⟩⟩⟩
    have hτup : ZFSet.StFrcsMem pSet leSet q τ.val (ZFSet.upairName one (xs a).val (xs b).val) :=
      hτu.congr_right hP (hEq.mono hP hq hqp)
    obtain ⟨w, hw, hwr, σ, s, hmem, _, _, hEqτ⟩ := (ZFSet.stFrcsMem_iff.mp hτup).2 r hr hrq
    rw [ZFSet.upairName_def] at hmem
    rcases ZFSet.mem_insert_iff.mp hmem with h1 | h2
    · obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1; exact ⟨w, hw, hwr, .inl hEqτ⟩
    · obtain ⟨rfl, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)
      exact ⟨w, hw, hwr, .inr hEqτ⟩

/-- Parameter-free formula asserting `z = pair a b`. -/
def pairFormula {n : ℕ} (a b z : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.ex <| BoundedFormula.ex <|
    upairFormula a.castSucc.castSucc a.castSucc.castSucc (Fin.last n).castSucc ⊓
    upairFormula a.castSucc.castSucc b.castSucc.castSucc (Fin.last (n + 1)) ⊓
    upairFormula (Fin.last n).castSucc (Fin.last (n + 1)) z.castSucc.castSucc

theorem pairFormula_def {n : ℕ} (a b z : Fin n) :
    pairFormula a b z =
      (BoundedFormula.ex <| BoundedFormula.ex <|
        upairFormula a.castSucc.castSucc a.castSucc.castSucc (Fin.last n).castSucc ⊓
        upairFormula a.castSucc.castSucc b.castSucc.castSucc (Fin.last (n + 1)) ⊓
        upairFormula (Fin.last n).castSucc (Fin.last (n + 1)) z.castSucc.castSucc) := rfl

@[simp]
theorem realize_pairFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (a b z : Fin n) (xs : Fin n → M) :
    (pairFormula a b z).Realize Empty.elim xs ↔
      (xs z).val = ZFSet.pair (xs a).val (xs b).val := by
  simp only [pairFormula_def, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_upairFormula hM, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, hz⟩
    rw [hz, hs, ht, ZFSet.pair]
    ext w; simp
  · intro hz
    refine ⟨⟨{(xs a).val}, hrud.singleton_mem (xs a).property⟩,
      ⟨{(xs a).val, (xs b).val}, hrud.insert_mem (xs a).property (hrud.singleton_mem
          (xs b).property)⟩,
      ⟨by ext w; simp, rfl⟩, ?_⟩
    rw [hz, ZFSet.pair]

/-- Kunen forcing characterization of `pairFormula`. -/
theorem forces_pairFormula_iff (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (honeM : one ∈ M) {n : ℕ} (a b z : Fin n) (xs : Fin n → M) :
    M.StFrcs pSet leSet Empty.elim (pairFormula a b z) p xs ↔
      ZFSet.StFrcsEq pSet leSet p (xs z).val (ZFSet.stPairNm one (xs a).val (xs b).val) := by
  rw [pairFormula_def, stFrcs_ex_iff]
  constructor
  · rintro ⟨hp, hex⟩
    refine ZFSet.StFrcsEq.dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r₁, hr₁, hr₁q, s, hs⟩ := hex q hq hqp
    obtain ⟨r, hr, hrr₁, t, ht⟩ := (stFrcs_ex_iff.mp hs).2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP,
      forces_upairFormula_iff hM hP, forces_upairFormula_iff hM hP,
      forces_upairFormula_iff hM hP] at ht
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ht
    obtain ⟨⟨hEqs, hEqt⟩, hEqz⟩ := ht
    have hEqUp := ZFSet.StFrcsEq.upairName_congr hP hEqs hEqt
    rw [← ZFSet.pairName_def] at hEqUp
    exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, hEqz.trans hP hEqUp⟩
  · intro hEq
    have hp : p ∈ pSet := hEq.mem_poset
    let s : M := ⟨ZFSet.upairName one (xs a).val (xs a).val,
      hrud.upairName_mem honeM (xs a).property (xs a).property⟩
    let t : M := ⟨ZFSet.upairName one (xs a).val (xs b).val,
      hrud.upairName_mem honeM (xs a).property (xs b).property⟩
    refine ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, s, stFrcs_ex_iff.mpr
      ⟨hq, fun r hr hrq ↦ ⟨r, hr, hP.2.2.1 r hr, t, ?_⟩⟩⟩⟩
    rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP,
      forces_upairFormula_iff hM hP, forces_upairFormula_iff hM hP,
      forces_upairFormula_iff hM hP]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hrp := hP.2.2.2.1 r hr q hq p hp hrq hqp
    exact ⟨⟨ZFSet.StFrcsEq.refl hP hr _, ZFSet.StFrcsEq.refl hP hr _⟩,
      by rw [← ZFSet.pairName_def]; exact hEq.mono hP hr hrp⟩

/-- Parameter-free formula asserting `pair a b ∈ R`. -/
def pairMemFormula {n : ℕ} (a b R : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.ex <|
    pairFormula a.castSucc b.castSucc (Fin.last n) ⊓
    ((setVar (Fin.last n)).bdMem (setVar R.castSucc))

theorem pairMemFormula_def {n : ℕ} (a b R : Fin n) :
    pairMemFormula a b R =
      (BoundedFormula.ex <|
        pairFormula a.castSucc b.castSucc (Fin.last n) ⊓
        ((setVar (Fin.last n)).bdMem (setVar R.castSucc))) := rfl

@[simp]
theorem realize_pairMemFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (a b R : Fin n) (xs : Fin n → M) :
    (pairMemFormula a b R).Realize Empty.elim xs ↔
      ZFSet.pair (xs a).val (xs b).val ∈ (xs R).val := by
  simp only [pairMemFormula_def, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_pairFormula hM hrud, Term.realize_bdMem, relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨z, hz, hmem⟩ ↦ hz ▸ hmem,
    fun hmem ↦ ⟨⟨ZFSet.pair (xs a).val (xs b).val, hrud.pair_mem (xs a).property
        (xs b).property⟩, rfl, hmem⟩⟩

/-- Kunen forcing characterization of `pairMemFormula`. -/
theorem forces_pairMemFormula_iff (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (honeM : one ∈ M) {n : ℕ} (a b R : Fin n) (xs : Fin n → M) :
    M.StFrcs pSet leSet Empty.elim (pairMemFormula a b R) p xs ↔
      ZFSet.StFrcsMem pSet leSet p (ZFSet.stPairNm one (xs a).val (xs b).val) (xs R).val := by
  rw [pairMemFormula_def, stFrcs_ex_iff]
  constructor
  · rintro ⟨hp, hex⟩
    refine ZFSet.StFrcsMem.dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r, hr, hrq, z, hz⟩ := hex q hq hqp
    rw [stFrcs_inf_iff hP, forces_pairFormula_iff hM hrud hP honeM, forces_bdMem] at hz
    simp only [eval_setVar, Fin.snoc_castSucc, Fin.snoc_last] at hz
    exact ⟨r, hr, hrq, hz.2.congr_left hP hz.1⟩
  · intro hMem
    have hp : p ∈ pSet := hMem.mem_poset
    let z : M := ⟨ZFSet.stPairNm one (xs a).val (xs b).val,
      hrud.stPairNm_mem honeM (xs a).property (xs b).property⟩
    refine ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, z, ?_⟩⟩
    rw [stFrcs_inf_iff hP, forces_pairFormula_iff hM hrud hP honeM, forces_bdMem]
    simp only [eval_setVar, Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨ZFSet.StFrcsEq.refl hP hq _, hMem.mono hP hq hqp⟩

/-- Forcing characterization of `pairMemFormula` on canonical check names. -/
theorem forces_pairMemFormula_checkName_iff (hM : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed)
    {pSet leSet one p x y : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (honeM : one ∈ M) {n : ℕ} (a b R : Fin n) (xs : Fin n → M)
    (ha : (xs a).val = ZFSet.checkName one x) (hb : (xs b).val = ZFSet.checkName one y) :
    M.StFrcs pSet leSet Empty.elim (pairMemFormula a b R) p xs ↔
      ZFSet.StFrcsMem pSet leSet p (ZFSet.checkName one (ZFSet.pair x y)) (xs R).val := by
  rw [forces_pairMemFormula_iff hM hrud hP honeM, ha, hb]
  constructor
  · intro h
    exact h.congr_left hP (ZFSet.forcesEq_pairName_checkName hP h.mem_poset)
  · intro h
    exact h.congr_left hP (ZFSet.forcesEq_pairName_checkName hP h.mem_poset).symm

/-- Parameter-free formula asserting that variable `0` is single-valued as a relation. -/
def singleValFormula : Language.set.BoundedFormula Empty 1 :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    pairMemFormula (1 : Fin 4) (2 : Fin 4) (0 : Fin 4) ⟹
    pairMemFormula (1 : Fin 4) (3 : Fin 4) (0 : Fin 4) ⟹
    (setVar (2 : Fin 4)).bdEqual (setVar (3 : Fin 4))

theorem singleValFormula_def :
    singleValFormula =
      (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
        pairMemFormula (1 : Fin 4) (2 : Fin 4) (0 : Fin 4) ⟹
        pairMemFormula (1 : Fin 4) (3 : Fin 4) (0 : Fin 4) ⟹
        (setVar (2 : Fin 4)).bdEqual (setVar (3 : Fin 4))) := rfl

@[simp]
theorem realize_singleValFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    (xs : Fin 1 → M) :
    singleValFormula.Realize Empty.elim xs ↔
      ∀ x y₁ y₂ : ZFSet.{u},
        ZFSet.pair x y₁ ∈ (xs 0).val → ZFSet.pair x y₂ ∈ (xs 0).val → y₁ = y₂ := by
  simp only [singleValFormula_def, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_pairMemFormula hM hrud, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr, Subtype.ext_iff]
  constructor
  · intro h x y₁ y₂ h1 h2
    have hxM : x ∈ M := pair_left_mem hM (hM.mem_of_mem (xs 0).property h1)
    have hy1M : y₁ ∈ M := pair_right_mem hM (hM.mem_of_mem (xs 0).property h1)
    have hy2M : y₂ ∈ M := pair_right_mem hM (hM.mem_of_mem (xs 0).property h2)
    exact h ⟨x, hxM⟩ ⟨y₁, hy1M⟩ ⟨y₂, hy2M⟩ h1 h2
  · intro h x y₁ y₂ h1 h2
    exact h x.val y₁.val y₂.val h1 h2

/-- If `p ⊩ singleValFormula ![ρ]` and `q ≤ p` forces both `(check x, check y₁) ∈ ρ` and
`(check x, check y₂) ∈ ρ`, then `y₁ = y₂`. -/
theorem forces_singleValFormula_checkName (hZF : M.IsZFModel)
    {pSet leSet one p q x y₁ y₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (honeM : one ∈ M)
    (hxM : x ∈ M) (hy1M : y₁ ∈ M) (hy2M : y₂ ∈ M) {ρ : M}
    (hF : M.StFrcs pSet leSet Empty.elim singleValFormula p ![ρ])
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet)
    (h1 : ZFSet.StFrcsMem pSet leSet q (ZFSet.checkName one (ZFSet.pair x y₁)) ρ.val)
    (h2 : ZFSet.StFrcsMem pSet leSet q (ZFSet.checkName one (ZFSet.pair x y₂)) ρ.val) :
    y₁ = y₂ := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hFq := hF.mono hP hq hqp
  rw [singleValFormula_def] at hFq
  let cx : M := ⟨ZFSet.checkName one x, hZF.stChckNam_mem honeM hxM⟩
  let cy1 : M := ⟨ZFSet.checkName one y₁, hZF.stChckNam_mem honeM hy1M⟩
  let cy2 : M := ⟨ZFSet.checkName one y₂, hZF.stChckNam_mem honeM hy2M⟩
  have hstep := (((hFq.2 cx).2 cy1).2 cy2)
  have hmem1 : M.StFrcs pSet leSet Empty.elim
      (pairMemFormula (1 : Fin 4) (2 : Fin 4) (0 : Fin 4)) q
      (Fin.snoc (Fin.snoc (Fin.snoc ![ρ] cx) cy1) cy2) :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honeM 1 2 0 _ rfl rfl).mpr h1
  have hmem2 : M.StFrcs pSet leSet Empty.elim
      (pairMemFormula (1 : Fin 4) (3 : Fin 4) (0 : Fin 4)) q
      (Fin.snoc (Fin.snoc (Fin.snoc ![ρ] cx) cy1) cy2) :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honeM 1 3 0 _ rfl rfl).mpr h2
  have hEq : ZFSet.StFrcsEq pSet leSet q (ZFSet.checkName one y₁) (ZFSet.checkName one y₂) :=
    ((hstep.2 q hq (hP.2.2.1 q hq) hmem1).2 q hq (hP.2.2.1 q hq) hmem2)
  exact (ZFSet.stFrcsEq_checkName_iff hP hq).mp hEq

/-- Parameter-free formula asserting `ZFSet.IsZFForcingPoset P R one`. -/
def posetFormula {n : ℕ} (P R one : Fin n) : Language.set.BoundedFormula Empty n :=
  ((setVar one).bdMem (setVar P)) ⊓
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar R.castSucc)) ⟹
      (BoundedFormula.ex (BoundedFormula.ex
        (((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
         ((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
         pairFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
           (Fin.last n).castSucc.castSucc)))) ⊓
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar P.castSucc)) ⟹
      pairMemFormula (Fin.last n) (Fin.last n) R.castSucc) ⊓
  (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    ((setVar (Fin.last n).castSucc.castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
    ((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
    ((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
    pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
      R.castSucc.castSucc.castSucc ⟹
    pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      R.castSucc.castSucc.castSucc ⟹
    pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
      R.castSucc.castSucc.castSucc) ⊓
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar P.castSucc)) ⟹
      pairMemFormula (Fin.last n) one.castSucc R.castSucc)

theorem posetFormula_def {n : ℕ} (P R one : Fin n) :
    posetFormula P R one =
      (((setVar one).bdMem (setVar P)) ⊓
        (BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar R.castSucc)) ⟹
            (BoundedFormula.ex (BoundedFormula.ex
              (((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
               ((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
               pairFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
                 (Fin.last n).castSucc.castSucc)))) ⊓
        (BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar P.castSucc)) ⟹
            pairMemFormula (Fin.last n) (Fin.last n) R.castSucc) ⊓
        (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
          ((setVar (Fin.last n).castSucc.castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
          ((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
          ((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⟹
          pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
            R.castSucc.castSucc.castSucc ⟹
          pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
            R.castSucc.castSucc.castSucc ⟹
          pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
            R.castSucc.castSucc.castSucc) ⊓
        (BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar P.castSucc)) ⟹
            pairMemFormula (Fin.last n) one.castSucc R.castSucc)) := rfl

@[simp]
theorem realize_posetFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (P R one : Fin n) (xs : Fin n → M) :
    (posetFormula P R one).Realize Empty.elim xs ↔
      ZFSet.IsZFForcingPoset (xs P).val (xs R).val (xs one).val := by
  simp only [posetFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_pairFormula hM hrud,
    realize_pairMemFormula hM hrud, Term.realize_bdMem, relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨⟨h1, hsub⟩, hrefl⟩, htrans⟩, htop⟩
    refine ⟨h1, fun z hz ↦ ?_, fun p hp ↦ hrefl ⟨p, hM.mem_of_mem (xs P).property hp⟩ hp,
      fun p hp q hq r hr hpq hqr ↦
        htrans ⟨p, hM.mem_of_mem (xs P).property hp⟩ ⟨q, hM.mem_of_mem (xs P).property hq⟩
          ⟨r, hM.mem_of_mem (xs P).property hr⟩ hp hq hr hpq hqr,
      fun p hp ↦ htop ⟨p, hM.mem_of_mem (xs P).property hp⟩ hp⟩
    obtain ⟨x, y, ⟨hx, hy⟩, hzEq⟩ := hsub ⟨z, hM.mem_of_mem (xs R).property hz⟩ hz
    change z = ZFSet.pair x.val y.val at hzEq
    rw [hzEq]; exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · rintro ⟨h1, hsub, hrefl, htrans, htop⟩
    refine ⟨⟨⟨⟨h1, fun z hz ↦ ?_⟩, fun p hp ↦ hrefl p.val hp⟩,
      fun p q r hp hq hr hpq hqr ↦ htrans p.val hp q.val hq r.val hr hpq hqr⟩,
      fun p hp ↦ htop p.val hp⟩
    obtain ⟨x, hx, y, hy, hzEq⟩ := ZFSet.mem_prod.mp (hsub hz)
    exact ⟨⟨x, hM.mem_of_mem (xs P).property hx⟩, ⟨y, hM.mem_of_mem
        (xs P).property hy⟩, ⟨hx, hy⟩, hzEq⟩

/-- Parameter-free formula asserting `ZFSet.IsFunc A B f`. -/
def funcFormula {n : ℕ} (A B f : Fin n) : Language.set.BoundedFormula Empty n :=
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar f.castSucc)) ⟹
      (BoundedFormula.ex (BoundedFormula.ex
        (((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar A.castSucc.castSucc.castSucc)) ⊓
         ((setVar (Fin.last (n + 2))).bdMem (setVar B.castSucc.castSucc.castSucc)) ⊓
         pairFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
           (Fin.last n).castSucc.castSucc)))) ⊓
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar A.castSucc)) ⟹
      (BoundedFormula.ex <|
        ((setVar (Fin.last (n + 1))).bdMem (setVar B.castSucc.castSucc)) ⊓
        pairMemFormula (Fin.last n).castSucc (Fin.last (n + 1)) f.castSucc.castSucc)) ⊓
  (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
      f.castSucc.castSucc.castSucc ⟹
    pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
      f.castSucc.castSucc.castSucc ⟹
    (setVar (Fin.last (n + 1)).castSucc).bdEqual (setVar (Fin.last (n + 2))))

theorem funcFormula_def {n : ℕ} (A B f : Fin n) :
    funcFormula A B f =
      ((BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar f.castSucc)) ⟹
            (BoundedFormula.ex (BoundedFormula.ex
              (((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar A.castSucc.castSucc.castSucc)) ⊓
               ((setVar (Fin.last (n + 2))).bdMem (setVar B.castSucc.castSucc.castSucc)) ⊓
               pairFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
                 (Fin.last n).castSucc.castSucc)))) ⊓
        (BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar A.castSucc)) ⟹
            (BoundedFormula.ex <|
              ((setVar (Fin.last (n + 1))).bdMem (setVar B.castSucc.castSucc)) ⊓
              pairMemFormula (Fin.last n).castSucc (Fin.last (n + 1)) f.castSucc.castSucc)) ⊓
        (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
          pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
            f.castSucc.castSucc.castSucc ⟹
          pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
            f.castSucc.castSucc.castSucc ⟹
          (setVar (Fin.last (n + 1)).castSucc).bdEqual (setVar (Fin.last (n + 2))))) := rfl

@[simp]
theorem realize_funcFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (A B f : Fin n) (xs : Fin n → M) :
    (funcFormula A B f).Realize Empty.elim xs ↔ ZFSet.IsFunc (xs A).val (xs B).val (xs f).val := by
  simp only [funcFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_pairFormula hM hrud,
    realize_pairMemFormula hM hrud, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
    relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.snoc_last, Fin.snoc_castSucc, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨hsub, htot⟩, huniq⟩
    refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨a, b, ⟨ha, hb⟩, hzEq⟩ := hsub ⟨z, hM.mem_of_mem (xs f).property hz⟩ hz
      change z = ZFSet.pair a.val b.val at hzEq
      rw [hzEq]; exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
    · obtain ⟨b, _, hxb⟩ := htot ⟨x, hM.mem_of_mem (xs A).property hx⟩ hx
      exact ⟨b.val, hxb, fun c hxc ↦
        huniq ⟨x, hM.mem_of_mem (xs A).property hx⟩ ⟨c, pair_right_mem hM (hM.mem_of_mem
            (xs f).property hxc)⟩
          b hxc hxb⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hzEq⟩ := ZFSet.mem_prod.mp (hsub hz)
      exact ⟨⟨a, hM.mem_of_mem (xs A).property ha⟩, ⟨b, hM.mem_of_mem
          (xs B).property hb⟩, ⟨ha, hb⟩, hzEq⟩
    · obtain ⟨b, hxb, _⟩ := htot x.val hx
      have hbB := (ZFSet.pair_mem_prod.mp (hsub hxb)).2
      exact ⟨⟨b, hM.mem_of_mem (xs B).property hbB⟩, hbB, hxb⟩
    · have hxA := (ZFSet.pair_mem_prod.mp (hsub h1)).1
      exact (htot x.val hxA).unique h1 h2

/-- Parameter-free formula asserting `ZFSet.IsZFInjection A B f`. -/
def injFormula {n : ℕ} (A B f : Fin n) : Language.set.BoundedFormula Empty n :=
  funcFormula A B f ⊓
  (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
      f.castSucc.castSucc.castSucc ⟹
    pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      f.castSucc.castSucc.castSucc ⟹
    (setVar (Fin.last n).castSucc.castSucc).bdEqual (setVar (Fin.last (n + 1)).castSucc))

theorem injFormula_def {n : ℕ} (A B f : Fin n) :
    injFormula A B f =
      (funcFormula A B f ⊓
        (BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
          pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
            f.castSucc.castSucc.castSucc ⟹
          pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
            f.castSucc.castSucc.castSucc ⟹
          (setVar (Fin.last n).castSucc.castSucc).bdEqual (setVar (Fin.last (n + 1)).castSucc))) :=
  rfl

@[simp]
theorem realize_injFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (A B f : Fin n) (xs : Fin n → M) :
    (injFormula A B f).Realize Empty.elim xs ↔
        ZFSet.IsZFInjection (xs A).val (xs B).val (xs f).val := by
  simp only [injFormula_def, BoundedFormula.realize_inf, realize_funcFormula hM hrud,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_pairMemFormula hM hrud,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, Subtype.ext_iff, ZFSet.isZFInjection_iff]
  constructor
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
      hinj ⟨a₁, hM.mem_of_mem (xs A).property ha₁⟩ ⟨a₂, hM.mem_of_mem (xs A).property ha₂⟩
        ⟨b, pair_right_mem hM (hM.mem_of_mem (xs f).property h1)⟩ h1 h2⟩
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun a₁ a₂ b h1 h2 ↦
      hinj a₁.val (ZFSet.pair_mem_prod.mp (hf.1 h1)).1
        a₂.val (ZFSet.pair_mem_prod.mp (hf.1 h2)).1 b.val h1 h2⟩

/-- Parameter-free formula asserting that `A ⊆ P` is an antichain in `(P, R)`. -/
def antichainFormula {n : ℕ} (P R A : Fin n) : Language.set.BoundedFormula Empty n :=
  (BoundedFormula.all <|
    ((setVar (Fin.last n)).bdMem (setVar A.castSucc)) ⟹
      ((setVar (Fin.last n)).bdMem (setVar P.castSucc))) ⊓
  (BoundedFormula.all <| BoundedFormula.all <|
    ((setVar (Fin.last n).castSucc).bdMem (setVar A.castSucc.castSucc)) ⟹
    ((setVar (Fin.last (n + 1))).bdMem (setVar A.castSucc.castSucc)) ⟹
    (∼((setVar (Fin.last n).castSucc).bdEqual (setVar (Fin.last (n + 1))))) ⟹
    (∼(BoundedFormula.ex
      (((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
       pairMemFormula (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc
         R.castSucc.castSucc.castSucc ⊓
       pairMemFormula (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
         R.castSucc.castSucc.castSucc))))

theorem antichainFormula_def {n : ℕ} (P R A : Fin n) :
    antichainFormula P R A =
      ((BoundedFormula.all <|
          ((setVar (Fin.last n)).bdMem (setVar A.castSucc)) ⟹
            ((setVar (Fin.last n)).bdMem (setVar P.castSucc))) ⊓
        (BoundedFormula.all <| BoundedFormula.all <|
          ((setVar (Fin.last n).castSucc).bdMem (setVar A.castSucc.castSucc)) ⟹
          ((setVar (Fin.last (n + 1))).bdMem (setVar A.castSucc.castSucc)) ⟹
          (∼((setVar (Fin.last n).castSucc).bdEqual (setVar (Fin.last (n + 1))))) ⟹
          (∼(BoundedFormula.ex
            (((setVar (Fin.last (n + 2))).bdMem (setVar P.castSucc.castSucc.castSucc)) ⊓
             pairMemFormula (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc
               R.castSucc.castSucc.castSucc ⊓
             pairMemFormula (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
               R.castSucc.castSucc.castSucc))))) := rfl

@[simp]
theorem realize_antichainFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {n : ℕ} (P R A : Fin n) (xs : Fin n → M) :
    (antichainFormula P R A).Realize Empty.elim xs ↔
      (xs A).val ⊆ (xs P).val ∧
      ∀ p ∈ (xs A).val, ∀ q ∈ (xs A).val, p ≠ q →
        ¬ ∃ r ∈ (xs P).val, ZFSet.pair r p ∈ (xs R).val ∧ ZFSet.pair r q ∈ (xs R).val := by
  simp only [antichainFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_pairMemFormula hM hrud, Term.realize_bdMem,
    relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.snoc_last, Fin.snoc_castSucc, Subtype.ext_iff]
  constructor
  · rintro ⟨hsub, hanti⟩
    refine ⟨fun x hx ↦ hsub ⟨x, hM.mem_of_mem (xs A).property hx⟩ hx,
      fun p hp q hq hne ⟨r, hr, hrp, hrq⟩ ↦
        hanti ⟨p, hM.mem_of_mem (xs A).property hp⟩ ⟨q, hM.mem_of_mem (xs A).property hq⟩ hp hq hne
          ⟨⟨r, hM.mem_of_mem (xs P).property hr⟩, ⟨hr, hrp⟩, hrq⟩⟩
  · rintro ⟨hsub, hanti⟩
    refine ⟨fun x hx ↦ hsub hx,
      fun p q hp hq hne ⟨r, ⟨hr, hrp⟩, hrq⟩ ↦ hanti p.val hp q.val hq hne ⟨r.val, hr, hrp, hrq⟩⟩

/-- Parameter-free formula with variables `(0: P, 1: R, 2: one, 3: ω)` asserting that `(P, R, one)`
is a forcing poset every antichain of which injects into `ω`. -/
def cccFormula : Language.set.BoundedFormula Empty 4 :=
  posetFormula 0 1 2 ⊓
  (BoundedFormula.all <|
    antichainFormula 0 1 4 ⟹
      (BoundedFormula.ex (injFormula 4 3 5)))

theorem cccFormula_def :
    cccFormula =
      (posetFormula 0 1 2 ⊓
        (BoundedFormula.all <|
          antichainFormula 0 1 4 ⟹
            (BoundedFormula.ex (injFormula 4 3 5)))) := rfl

@[simp]
theorem realize_cccFormula (hM : M.IsZFCModel) (xs : Fin 4 → M)
    (hω : (xs 3).val = Ordinal.omega0.toZFSet) :
    cccFormula.Realize Empty.elim xs ↔ M.HasModelCCC (xs 0).val (xs 1).val (xs 2).val := by
  have htr := hM.isZFModel.isTransitiveClass
  have hrud := hM.isZFModel.isRudimentaryClosed
  simp only [cccFormula_def, BoundedFormula.realize_inf, realize_posetFormula htr hrud,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_antichainFormula htr hrud,
    BoundedFormula.realize_ex, realize_injFormula htr hrud]
  rw [hM.hasModelCCC_iff_countable]
  constructor
  · rintro ⟨hpos, hall⟩
    refine ⟨hpos, (xs 0).property, (xs 1).property, (xs 2).property, fun A hAM hAsub hanti ↦ ?_⟩
    obtain ⟨f, hf⟩ := hall ⟨A, hAM⟩ ⟨hAsub, hanti⟩
    exact ⟨hAM, f.val, f.property, hω ▸ hf⟩
  · rintro ⟨hpos, _, _, _, hall⟩
    refine ⟨hpos, fun A ⟨hAsub, hanti⟩ ↦ ?_⟩
    obtain ⟨_, f, hfM, hf⟩ := hall A.val A.property hAsub hanti
    let fM : M := ⟨f, hfM⟩
    refine ⟨fM, ?_⟩
    change ZFSet.IsZFInjection
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs A) fM (Fin.last 4).castSucc).val
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs A) fM
        (3 : Fin 4).castSucc.castSucc).val
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs A) fM (Fin.last 5)).val
    simp only [Fin.snoc_last, Fin.snoc_castSucc, hω]
    exact hf

/-! ### 2. Ordinal Absoluteness and the CCC Covering Lemma -/

/-- A generic extension contains the exact same von Neumann ordinals as the ground model `M`. -/
theorem ord_mem_genericExtension_iff (hZF : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (h1G : one ∈ G) {α : Ordinal.{u}} :
    α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M := by
  refine ⟨fun ⟨τ, hτM, hEq⟩ ↦ ?_, fun hαM ↦ stSubs_genericExtension hZF honeM h1G hαM⟩
  have hle : α ≤ τ.rank := by
    rw [← Ordinal.rank_toZFSet α, ← hEq]
    exact ZFSet.nameVal_rank_le G τ
  exact hZF.stToZFSet_mm_ofle hle (hZF.stRk_toZFSet_mem hτM)

/-- CCC Covering Lemma: every function `f : A → B` in an `M`-ccc generic extension `M[G]`
(between ground sets `A, B ∈ M`) is covered by a relation `F ∈ M` (`F ⊆ A × B`, `f ⊆ F`) whose
vertical fiber `F_a` at every `a ∈ A` is `M`-countable. -/
theorem ccc_covering_func (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leSet one) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {A B f : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) (hfG : f ∈ M.genericExtension G) (hf : ZFSet.IsFunc A B f) :
    ∃ F ∈ M, F ⊆ A.prod B ∧ f ⊆ F ∧
      ∀ a ∈ A, M.IsModelCountable (B.sep fun b ↦ ZFSet.pair a b ∈ F) := by
  have hZF := hM.isZFModel; have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed; have hcomp := hZF.satisfiesComprehension
  have hP := hCCC.1; have hpM := hCCC.2.1; have hleM := hCCC.2.2.1; have honeM := hCCC.2.2.2.1
  have hZFG := stZFModel_genericExtension hZF hP hpM hleM honeM hG
  obtain ⟨ρ, hρM, hρf⟩ := hfG
  have hsvG : singleValFormula.Realize Empty.elim
      ![(⟨f, ⟨ρ, hρM, hρf⟩⟩ : M.genericExtension G)] :=
    (realize_singleValFormula hZFG.isTransitiveClass hZFG.isRudimentaryClosed _).mpr
      fun x y₁ y₂ h1 h2 ↦ (hf.2 x (ZFSet.pair_mem_prod.mp (hf.1 h1)).1).unique h1 h2
  obtain ⟨p₀, hp₀G, hFp₀⟩ := (forces_truth_iff_of_val hZF hP hpM hleM hG singleValFormula
    (fun a ↦ Empty.elim a) (xs := ![⟨ρ, hρM⟩])
    (xsG := ![(⟨f, ⟨ρ, hρM, hρf⟩⟩ : M.genericExtension G)])
    (fun i ↦ by fin_cases i; exact hρf)).mp hsvG
  have hp₀P : p₀ ∈ pSet := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hpM hp₀P
  let F : ZFSet.{u} := (A.prod B).sep fun z ↦
    ∃ a b : ZFSet.{u}, z = ZFSet.pair a b ∧
      ∃ q ∈ pSet, ZFSet.pair q p₀ ∈ leSet ∧
        ZFSet.StFrcsMem pSet leSet q (ZFSet.checkName one (ZFSet.pair a b)) ρ
  have hFMDef : M.StDef (n := 1) fun xs ↦
      ∃ a b : M, (xs 0).val = ZFSet.pair a.val b.val ∧
        ∃ q : M, q.val ∈ pSet ∧ ZFSet.pair q.val p₀ ∈ leSet ∧
          ZFSet.StFrcsMem pSet leSet q.val (ZFSet.checkName one (ZFSet.pair a.val b.val)) ρ := by
    have hPpair : M.StDef (n := 3) fun xs ↦
        (xs 2).val = ZFSet.pair (xs 1).val (xs 0).val ∧
          ∃ q : M, q.val ∈ pSet ∧ ZFSet.pair q.val p₀ ∈ leSet ∧
            ZFSet.StFrcsMem pSet leSet q.val (ZFSet.checkName one (xs 2).val) ρ := by
      have hFmem : M.StDef (n := 2) fun ys ↦
          ZFSet.StFrcsMem pSet leSet (ys 0).val (ZFSet.checkName one (ys 1).val) ρ := by
        have hstep : M.StDef (n := 3) fun zs ↦
            (zs 0).val = ZFSet.checkName one (zs 2).val ∧
            ZFSet.StFrcsMem pSet leSet (zs 1).val (zs 0).val ρ := by
          have hc := ((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel (n := 3) ![2, 0]
          have hm := ((((isDef_forcesMem hZF).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
            (n := 3) ![1, 2, 0]).fix ⟨ρ, hρM⟩
          have hm' := hm.relabel (n := 3) ![1, 0]
          exact hc.and hm'
        exact hstep.ex.congr fun ys ↦
          ⟨fun hFm ↦ ⟨⟨ZFSet.checkName one (ys 1).val, hZF.stChckNam_mem honeM
              (ys 1).property⟩, rfl, hFm⟩,
           fun ⟨_, hEq, hFm⟩ ↦ hEq ▸ hFm⟩
      have hq : M.StDef (n := 2) fun zs ↦
          (zs 0).val ∈ pSet ∧ ZFSet.pair (zs 0).val p₀ ∈ leSet ∧
          ZFSet.StFrcsMem pSet leSet (zs 0).val (ZFSet.checkName one (zs 1).val) ρ :=
        (StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          ((((stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).relabel (n := 2) ![1, 0]).fix
            ⟨p₀, hp₀M⟩).relabel (n := 2) ![0]).and hFmem
      exact (((isDef_isPair htr).relabel (n := 3) ![1, 0, 2]).and
        (hq.ex.relabel (n := 3) ![2]))
    exact hPpair.ex.ex.congr fun xs ↦
      ⟨fun ⟨a, b, hEq, hq⟩ ↦ ⟨a, b, hEq, hEq.symm ▸ hq⟩,
       fun ⟨a, b, hEq, hq⟩ ↦ ⟨a, b, hEq, hEq ▸ hq⟩⟩
  have hFM : F ∈ M := by
    have hEqF : F = (A.prod B).sep (fun z ↦
        ∃ a b : M, z = ZFSet.pair a.val b.val ∧
          ∃ q : M, q.val ∈ pSet ∧ ZFSet.pair q.val p₀ ∈ leSet ∧
            ZFSet.StFrcsMem pSet leSet q.val (ZFSet.checkName one (ZFSet.pair a.val b.val)) ρ) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [F, ZFSet.mem_sep]
      refine and_congr_right fun hzAB ↦ ⟨fun ⟨a, b, hEq, q, hqP, hqp, hFm⟩ ↦ ?_,
        fun ⟨a, b, hEq, q, hqP, hqp, hFm⟩ ↦ ⟨a.val, b.val, hEq, q.val, hqP, hqp, hFm⟩⟩
      have hzM : z ∈ M := htr.mem_of_mem (hrud.prod_mem hAM hBM) hzAB
      exact ⟨⟨a, pair_left_mem htr (hEq ▸ hzM)⟩, ⟨b, pair_right_mem htr (hEq ▸ hzM)⟩,
        hEq, ⟨q, htr.mem_of_mem hpM hqP⟩, hqP, hqp, hFm⟩
    rw [hEqF]
    exact hFMDef.sep_mem htr hcomp (hrud.prod_mem hAM hBM)
  have hFsub : F ⊆ A.prod B := ZFSet.sep_subset
  have hfsubF : f ⊆ F := fun z hz ↦ by
    have hzAB : z ∈ A.prod B := hf.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hzAB
    have haM : a ∈ M := htr.mem_of_mem hAM ha
    have hbM : b ∈ M := htr.mem_of_mem hBM hb
    have hpairMem : ZFSet.nameVal G (ZFSet.checkName one (ZFSet.pair a b)) ∈ ZFSet.nameVal G ρ := by
      rw [ZFSet.nameVal_checkName hG.2.1, hρf]; exact hz
    obtain ⟨q₁, hq₁G, hFm1⟩ :=
      (forcesMem_truth_iff hZF hP hpM hleM hG (hZF.stChckNam_mem honeM (hrud.pair_mem haM hbM))
        hρM).mp hpairMem
    obtain ⟨q, hqG, hqp₀, hqq₁⟩ := hG.2.2.2.1 p₀ hp₀G q₁ hq₁G
    have hqP : q ∈ pSet := hG.1 q hqG
    exact ZFSet.mem_sep.mpr ⟨hzAB, a, b, rfl, q, hqP, hqp₀, hFm1.mono hP hqP hqq₁⟩
  refine ⟨F, hFM, hFsub, hfsubF, fun a ha ↦ ?_⟩
  have haM : a ∈ M := htr.mem_of_mem hAM ha
  let Fa : ZFSet.{u} := B.sep fun b ↦ ZFSet.pair a b ∈ F
  have hFaM : Fa ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦ ZFSet.pair a (xs 0).val ∈ F :=
      ((stDef_pairMem_const htr ⟨F, hFM⟩ 0 1).fix ⟨a, haM⟩).relabel ![0]
    exact hD.sep_mem htr hcomp hBM
  let R : ZFSet.{u} := (Fa.prod pSet).sep fun z ↦
    ∃ b q : ZFSet.{u}, z = ZFSet.pair b q ∧ ZFSet.pair q p₀ ∈ leSet ∧
      ZFSet.StFrcsMem pSet leSet q (ZFSet.checkName one (ZFSet.pair a b)) ρ
  have hRM : R ∈ M := by
    have hFm2 : M.StDef (n := 2) fun xs ↦
        ZFSet.StFrcsMem pSet leSet (xs 1).val (ZFSet.checkName one (ZFSet.pair a
            (xs 0).val)) ρ := by
      have hstep : M.StDef (n := 4) fun zs ↦
          (zs 0).val = ZFSet.pair a (zs 2).val ∧
          (zs 1).val = ZFSet.checkName one (zs 0).val ∧
          ZFSet.StFrcsMem pSet leSet (zs 3).val (zs 1).val ρ := by
        have hp' := ((isDef_isPair htr).fix ⟨a, haM⟩).relabel (n := 4) ![2, 0]
        have hc' := ((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel (n := 4) ![0, 1]
        have hm' := (((((isDef_forcesMem hZF).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
          (n := 3) ![1, 2, 0]).fix ⟨ρ, hρM⟩).relabel (n := 4) ![3, 1]
        exact hp'.and (hc'.and hm')
      exact hstep.ex.ex.congr fun xs ↦
        ⟨fun hm ↦ ⟨⟨ZFSet.checkName one (ZFSet.pair a (xs 0).val),
              hZF.stChckNam_mem honeM (hrud.pair_mem haM (xs 0).property)⟩,
            ⟨ZFSet.pair a (xs 0).val, hrud.pair_mem haM (xs 0).property⟩, rfl, rfl, hm⟩,
         fun ⟨_, _, hpr, hc, hm⟩ ↦ by rw [hc, hpr] at hm; exact hm⟩
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ b q : M, (xs 0).val = ZFSet.pair b.val q.val ∧ ZFSet.pair q.val p₀ ∈ leSet ∧
          ZFSet.StFrcsMem pSet leSet q.val (ZFSet.checkName one (ZFSet.pair a b.val)) ρ := by
      have h3 : M.StDef (n := 3) fun zs ↦
          (zs 2).val = ZFSet.pair (zs 1).val (zs 0).val ∧ ZFSet.pair (zs 0).val p₀ ∈ leSet ∧
            ZFSet.StFrcsMem pSet leSet (zs 0).val (ZFSet.checkName one (ZFSet.pair a
                (zs 1).val)) ρ :=
        ((isDef_isPair htr).relabel (n := 3) ![1, 0, 2]).and
          (((((stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).relabel (n := 2) ![1, 0]).fix
            ⟨p₀, hp₀M⟩).relabel (n := 3) ![0]).and
            (hFm2.relabel (n := 3) ![1, 0]))
      exact h3.ex.ex
    have hEqR : R = (Fa.prod pSet).sep (fun z ↦
        ∃ b q : M, z = ZFSet.pair b.val q.val ∧ ZFSet.pair q.val p₀ ∈ leSet ∧
          ZFSet.StFrcsMem pSet leSet q.val (ZFSet.checkName one (ZFSet.pair a b.val)) ρ) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [R, ZFSet.mem_sep]
      refine and_congr_right fun hz ↦ ⟨fun ⟨b, q, hEq, hle, hFm⟩ ↦ ?_,
        fun ⟨b, q, hEq, hle, hFm⟩ ↦ ⟨b.val, q.val, hEq, hle, hFm⟩⟩
      have hzM : z ∈ M := htr.mem_of_mem (hrud.prod_mem hFaM hpM) hz
      exact ⟨⟨b, pair_left_mem htr (hEq ▸ hzM)⟩, ⟨q, pair_right_mem htr (hEq ▸ hzM)⟩,
        hEq, hle, hFm⟩
    rw [hEqR]
    exact hD.sep_mem htr hcomp (hrud.prod_mem hFaM hpM)
  have hRtot : ∀ b ∈ Fa, ∃ q ∈ pSet, ZFSet.pair b q ∈ R := fun b hb ↦ by
    have ⟨hbB, habF⟩ := ZFSet.mem_sep.mp hb
    obtain ⟨_, a', b', hEq, q, hqP, hqp, hFm⟩ := ZFSet.mem_sep.mp habF
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact ⟨q, hqP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hb, hqP⟩, b, q, rfl, hqp, hFm⟩⟩
  obtain ⟨h, hhM, hhf, hhR⟩ := hM.exists_choice_func hFaM hpM hRM hRtot
  have hcompat : ∀ b₁ ∈ Fa, ∀ b₂ ∈ Fa, ∀ q₁ q₂ r,
      ZFSet.pair b₁ q₁ ∈ h → ZFSet.pair b₂ q₂ ∈ h →
      r ∈ pSet → ZFSet.pair r q₁ ∈ leSet → ZFSet.pair r q₂ ∈ leSet → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ q₁ q₂ r h1 h2 hr hr1 hr2
    obtain ⟨_, b₁', q₁', hEq1, hq1p, hFm1⟩ := ZFSet.mem_sep.mp (hhR b₁ q₁ h1)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨_, b₂', q₂', hEq2, hq2p, hFm2⟩ := ZFSet.mem_sep.mp (hhR b₂ q₂ h2)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
    have hq1P := (ZFSet.pair_mem_prod.mp (hhf.1 h1)).2
    have hq2P := (ZFSet.pair_mem_prod.mp (hhf.1 h2)).2
    have hrp₀ := hP.2.2.2.1 r hr q₁ hq1P p₀ hp₀P hr1 hq1p
    exact forces_singleValFormula_checkName hZF hP honeM haM
      (htr.mem_of_mem hFaM hb₁) (htr.mem_of_mem hFaM hb₂) hFp₀ hr hrp₀
      (hFm1.mono hP hr hr1) (hFm2.mono hP hr hr2)
  have hranM : h.ran ∈ M := hZF.ran_mem hhM
  have hranSub : h.ran ⊆ pSet := fun q hq ↦ by
    obtain ⟨b, hbq⟩ := ZFSet.mem_ran_iff.mp hq
    exact (ZFSet.pair_mem_prod.mp (hhf.1 hbq)).2
  have hranAnti : ∀ q₁ ∈ h.ran, ∀ q₂ ∈ h.ran, q₁ ≠ q₂ →
      ¬ ∃ r ∈ pSet, ZFSet.pair r q₁ ∈ leSet ∧ ZFSet.pair r q₂ ∈ leSet := by
    rintro q₁ hq₁ q₂ hq₂ hne ⟨r, hr, hr1, hr2⟩
    obtain ⟨b₁, h1⟩ := ZFSet.mem_ran_iff.mp hq₁
    obtain ⟨b₂, h2⟩ := ZFSet.mem_ran_iff.mp hq₂
    have hb1 : b₁ ∈ Fa := (ZFSet.pair_mem_prod.mp (hhf.1 h1)).1
    have hb2 : b₂ ∈ Fa := (ZFSet.pair_mem_prod.mp (hhf.1 h2)).1
    have hbEq := hcompat b₁ hb1 b₂ hb2 q₁ q₂ r h1 h2 hr hr1 hr2
    exact hne ((hhf.2 b₁ hb1).unique h1 (hbEq ▸ h2))
  have hranCnt : M.IsModelCountable h.ran :=
    (hM.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 h.ran hranM hranSub hranAnti
  have hhInj : ZFSet.IsZFInjection Fa h.ran h := by
    refine ⟨⟨fun z hz ↦ ?_, hhf.2⟩, fun b₁ hb₁ b₂ hb₂ q h1 h2 ↦ ?_⟩
    · obtain ⟨b, hb, q, _, rfl⟩ := ZFSet.mem_prod.mp (hhf.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hb, ZFSet.mem_ran_iff.mpr ⟨b, hz⟩⟩
    · have hqP := (ZFSet.pair_mem_prod.mp (hhf.1 h1)).2
      exact hcompat b₁ hb₁ b₂ hb₂ q q q h1 h2 hqP (hP.2.2.1 q hqP) (hP.2.2.1 q hqP)
  exact hZF.isModelCountable_of_inj hFaM hhM hhInj hranCnt

/-! ### 3. Preservation of Cardinals, Regular Cardinals, and `ω₁^M` under CCC Forcing -/

private lemma not_cofinal_nat_omega0 {n : ℕ} {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc (n : Ordinal.{u}).toZFSet Ordinal.omega0.toZFSet f) :
    ¬ ∀ b ∈ Ordinal.omega0.toZFSet, ∃ a ∈ (n : Ordinal.{u}).toZFSet,
      ∃ c ∈ Ordinal.omega0.toZFSet, ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c) := by
  classical
  have hval : ∀ k : Fin n, ∃ m : ℕ, ZFSet.pair (k.val : Ordinal.{u}).toZFSet
      (m : Ordinal.{u}).toZFSet ∈ f := fun k ↦ by
    have hk : (k.val : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr k.isLt)
    obtain ⟨c, hkc, _⟩ := hf.2 _ hk
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hf.1 hkc)).2
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨m, hkc⟩
  let g : Fin n → ℕ := fun k ↦ Classical.choose (hval k)
  let B : ℕ := (Finset.univ.sup g) + 1
  intro hcof
  obtain ⟨a, ha, c, hc, hac, hle⟩ := hcof (B : Ordinal.{u}).toZFSet
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 B))
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
  have hkn : k < n := Nat.cast_lt.mp hα
  have hcEq : c = (g ⟨k, hkn⟩ : Ordinal.{u}).toZFSet :=
    (hf.2 _ ha).unique hac (Classical.choose_spec (hval ⟨k, hkn⟩))
  rw [hcEq] at hle
  have hBg : B ≤ g ⟨k, hkn⟩ := by
    rcases hle with h | h
    · exact le_of_eq (Nat.cast_injective (Ordinal.toZFSet_injective h))
    · exact le_of_lt (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h))
  have hleSup : g ⟨k, hkn⟩ ≤ Finset.univ.sup g :=
    Finset.le_sup (f := g) (Finset.mem_univ (⟨k, hkn⟩ : Fin n))
  omega

private lemma ccc_not_cofinal_of_gt_omega0 (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leSet one) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {α γ : Ordinal.{u}}
    (hωα : Ordinal.omega0 < α) (hreg : M.IsInnerModelRegularCardinal α)
    (hγα : γ < α) {f : ZFSet.{u}} (hfG : f ∈ M.genericExtension G)
    (hff : ZFSet.IsFunc γ.toZFSet α.toZFSet f) :
    ¬ ∀ b ∈ α.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ α.toZFSet,
      ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c) := by
  intro hcof
  have hZF := hM.isZFModel; have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed; have hcomp := hZF.satisfiesComprehension
  have hαM : α.toZFSet ∈ M := hreg.2.1.1
  have hγM : γ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hγα.le hαM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hωα.le hαM
  obtain ⟨F, hFM, hFsub, hfsubF, hFcnt⟩ := ccc_covering_func hM hCCC hG hγM hαM hfG hff
  let U : ZFSet.{u} := F.ran
  have hUM : U ∈ M := hZF.ran_mem hFM
  have hUsub : U ⊆ α.toZFSet := fun b hb ↦ by
    obtain ⟨a, hab⟩ := ZFSet.mem_ran_iff.mp hb
    exact (ZFSet.pair_mem_prod.mp (hFsub hab)).2
  let μ : Ordinal.{u} := max γ Ordinal.omega0
  have hμα : μ < α := max_lt hγα hωα
  have hμM : μ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hμα.le hαM
  obtain ⟨θ, hθμ, hθCard, e₀, he₀M, he₀⟩ := hZF.exists_isInnerModelCardinal_bij_ord hμM
  have hθα : θ < α := hθμ.trans_lt hμα
  have hθM : θ.toZFSet ∈ M := hθCard.1
  let e : ZFSet.{u} := ZFSet.funcInv μ.toZFSet θ.toZFSet e₀
  have heM : e ∈ M := hZF.funcInv_mem hθM hμM he₀M
  have he : ZFSet.IsZFBijection μ.toZFSet θ.toZFSet e := ZFSet.isZFBijection_funcInv he₀
  have hωθ : Ordinal.omega0 ≤ θ := by
    by_contra hlt
    push Not at hlt
    have hcard := ZFSet.card_eq_of_isZFBijection he
    rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet] at hcard
    have h1 : (Cardinal.aleph0 : Cardinal.{u}) ≤ μ.card := by
      rw [← Ordinal.card_omega0]; exact Ordinal.card_le_card (le_max_right γ Ordinal.omega0)
    have h2 : θ.card < Cardinal.aleph0 := by
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
      simp
    exact not_lt_of_ge (hcard ▸ h1) h2
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hωθ hθCard
  let Pω : ZFSet.{u} := M.powersetIn (α.toZFSet.prod Ordinal.omega0.toZFSet)
  have hPωM : Pω ∈ M := hZF.powersetIn_mem (hrud.prod_mem hαM hωM)
  let Rsel : ZFSet.{u} := (γ.toZFSet.prod Pω).sep fun z ↦
    ∃ a h : ZFSet.{u}, z = ZFSet.pair a h ∧
      ZFSet.IsZFInjection (α.toZFSet.sep fun b ↦ ZFSet.pair a b ∈ F) Ordinal.omega0.toZFSet h
  have hRselM : Rsel ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ a h : M, (xs 0).val = ZFSet.pair a.val h.val ∧
          ZFSet.IsZFInjection (α.toZFSet.sep fun b ↦ ZFSet.pair a.val b ∈ F)
            Ordinal.omega0.toZFSet h.val := by
      have hFa : M.StDef (n := 2) fun ys ↦
          (ys 0).val = α.toZFSet.sep (fun b ↦ ZFSet.pair (ys 1).val b ∈ F) := by
        have h1 : M.StDef (n := 3) fun zs ↦
            ((zs 0).val ∈ (zs 1).val ↔
              (zs 0).val ∈ α.toZFSet ∧ ZFSet.pair (zs 2).val (zs 0).val ∈ F) :=
          (StDef.of_mem 0 1).iff
            ((StDef.of_mem_const 0 ⟨α.toZFSet, hαM⟩).and
              ((stDef_pairMem_const htr ⟨F, hFM⟩ 0 1).relabel (n := 3) ![2, 0]))
        exact h1.all.congr fun ys ↦
          ⟨fun hEq z ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
            rw [hEq, ZFSet.mem_sep]; rfl,
           fun hall ↦ ZFSet.ext fun z ↦ by
            rw [ZFSet.mem_sep]
            exact ⟨fun hz ↦ (hall ⟨z, htr.mem_of_mem (ys 0).property hz⟩).mp hz,
              fun hz ↦ (hall ⟨z, htr.mem_of_mem hαM hz.1⟩).mpr hz⟩⟩
      have hInj : M.StDef (n := 2) fun ys ↦
          ZFSet.IsZFInjection (ys 0).val Ordinal.omega0.toZFSet (ys 1).val :=
        ((isDef_isInj htr).relabel (n := 3) ![1, 0, 2]).fix ⟨Ordinal.omega0.toZFSet, hωM⟩
      have hstep : M.StDef (n := 4) fun zs ↦
          (zs 3).val = ZFSet.pair (zs 1).val (zs 2).val ∧
          (zs 0).val = α.toZFSet.sep (fun b ↦ ZFSet.pair (zs 1).val b ∈ F) ∧
          ZFSet.IsZFInjection (zs 0).val Ordinal.omega0.toZFSet (zs 2).val :=
        ((isDef_isPair htr).relabel (n := 4) ![1, 2, 3]).and
          ((hFa.relabel (n := 4) ![0, 1]).and (hInj.relabel (n := 4) ![0, 2]))
      exact hstep.ex.ex.ex.congr fun xs ↦
        ⟨fun ⟨a, h, hEq, hinj⟩ ↦ by
          have hFaM : α.toZFSet.sep (fun b ↦ ZFSet.pair a.val b ∈ F) ∈ M :=
            (((stDef_pairMem_const htr ⟨F, hFM⟩ 0 1).fix a).relabel ![0]).sep_mem htr hcomp hαM
          exact ⟨h, a, ⟨_, hFaM⟩, hEq, rfl, hinj⟩,
         fun ⟨h, a, _, hEq, hFaEq, hinj⟩ ↦ ⟨a, h, hEq, hFaEq ▸ hinj⟩⟩
    have hEqR : Rsel = (γ.toZFSet.prod Pω).sep (fun z ↦
        ∃ a h : M, z = ZFSet.pair a.val h.val ∧
          ZFSet.IsZFInjection (α.toZFSet.sep fun b ↦ ZFSet.pair a.val b ∈ F)
            Ordinal.omega0.toZFSet h.val) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [Rsel, ZFSet.mem_sep]
      refine and_congr_right fun hz ↦ ⟨fun ⟨a, h, hEq, hinj⟩ ↦ ?_,
        fun ⟨a, h, hEq, hinj⟩ ↦ ⟨a.val, h.val, hEq, hinj⟩⟩
      have hzM := htr.mem_of_mem (hrud.prod_mem hγM hPωM) hz
      exact ⟨⟨a, pair_left_mem htr (hEq ▸ hzM)⟩, ⟨h, pair_right_mem htr (hEq ▸ hzM)⟩,
        hEq, hinj⟩
    rw [hEqR]
    exact hD.sep_mem htr hcomp (hrud.prod_mem hγM hPωM)
  have hRtot : ∀ a ∈ γ.toZFSet, ∃ h ∈ Pω, ZFSet.pair a h ∈ Rsel := fun a ha ↦ by
    obtain ⟨_, h, hhM, hh⟩ := hFcnt a ha
    have hhSub : h ⊆ α.toZFSet.prod Ordinal.omega0.toZFSet := fun z hz ↦ by
      obtain ⟨b, hb, n, hn, rfl⟩ := ZFSet.mem_prod.mp (hh.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sep.mp hb).1, hn⟩
    have hhP : h ∈ Pω := mem_powersetIn_iff.mpr ⟨hhSub, hhM⟩
    exact ⟨h, hhP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hhP⟩, a, h, rfl, hh⟩⟩
  obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hγM hPωM hRselM hRtot
  let ψ : ZFSet.{u} := (U.prod (γ.toZFSet.prod Ordinal.omega0.toZFSet)).sep fun z ↦
    ∃ b a n h : ZFSet.{u}, z = ZFSet.pair b (ZFSet.pair a n) ∧
      ZFSet.pair a b ∈ F ∧
      (∀ a' ∈ a, ZFSet.pair a' b ∉ F) ∧
      ZFSet.pair a h ∈ sel ∧ ZFSet.pair b n ∈ h
  have hψM : ψ ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ b a n h : M, (xs 0).val = ZFSet.pair b.val (ZFSet.pair a.val n.val) ∧
          ZFSet.pair a.val b.val ∈ F ∧
          (∀ a' : M, a'.val ∈ a.val → ZFSet.pair a'.val b.val ∉ F) ∧
          ZFSet.pair a.val h.val ∈ sel ∧ ZFSet.pair b.val n.val ∈ h.val := by
      have hmin : M.StDef (n := 2) fun ys ↦
          ∀ a' : M, a'.val ∈ (ys 0).val → ZFSet.pair a'.val (ys 1).val ∉ F :=
        ((StDef.of_mem 0 1).imp
          ((stDef_pairMem_const htr ⟨F, hFM⟩ 0 1).relabel (n := 3) ![0, 2]).not).all
      have h5 : M.StDef (n := 6) fun zs ↦
          (zs 0).val = ZFSet.pair (zs 2).val (zs 3).val ∧
          (zs 5).val = ZFSet.pair (zs 1).val (zs 0).val ∧
          ZFSet.pair (zs 2).val (zs 1).val ∈ F ∧
          (∀ a' : M, a'.val ∈ (zs 2).val → ZFSet.pair a'.val (zs 1).val ∉ F) ∧
          ZFSet.pair (zs 2).val (zs 4).val ∈ sel ∧
          ZFSet.pair (zs 1).val (zs 3).val ∈ (zs 4).val :=
        ((isDef_isPair htr).relabel (n := 6) ![2, 3, 0]).and <|
        ((isDef_isPair htr).relabel (n := 6) ![1, 0, 5]).and <|
        ((stDef_pairMem_const htr ⟨F, hFM⟩ 0 1).relabel (n := 6) ![2, 1]).and <|
        (hmin.relabel (n := 6) ![2, 1]).and <|
        ((stDef_pairMem_const htr ⟨sel, hselM⟩ 0 1).relabel (n := 6) ![2, 4]).and <|
        ((isDef_pairMem htr).relabel (n := 6) ![1, 3, 4])
      exact h5.ex.ex.ex.ex.ex.congr fun xs ↦
        ⟨fun ⟨b, a, n, h, hEq, hF1, hM1, hS1, hH1⟩ ↦
          ⟨h, n, a, b, ⟨ZFSet.pair a.val n.val, hrud.pair_mem a.property n.property⟩, rfl, hEq,
              hF1, hM1, hS1, hH1⟩,
         fun ⟨h, n, a, b, _, hp, hEq, hF1, hM1, hS1, hH1⟩ ↦
          ⟨b, a, n, h, hp ▸ hEq, hF1, hM1, hS1, hH1⟩⟩
    have hEqψ : ψ = (U.prod (γ.toZFSet.prod Ordinal.omega0.toZFSet)).sep (fun z ↦
        ∃ b a n h : M, z = ZFSet.pair b.val (ZFSet.pair a.val n.val) ∧
          ZFSet.pair a.val b.val ∈ F ∧
          (∀ a' : M, a'.val ∈ a.val → ZFSet.pair a'.val b.val ∉ F) ∧
          ZFSet.pair a.val h.val ∈ sel ∧ ZFSet.pair b.val n.val ∈ h.val) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [ψ, ZFSet.mem_sep]
      refine and_congr_right fun hz ↦ ⟨fun ⟨b, a, n, h, hEq, hF1, hmin, hsel, hbn⟩ ↦ ?_,
        fun ⟨b, a, n, h, hEq, hF1, hmin, hsel, hbn⟩ ↦
          ⟨b.val, a.val, n.val, h.val, hEq, hF1, fun a' ha' ↦ hmin ⟨a', htr.mem_of_mem a.property
              ha'⟩ ha',
            hsel, hbn⟩⟩
      have hzM := htr.mem_of_mem (hrud.prod_mem hUM (hrud.prod_mem hγM hωM)) hz
      have hbM := pair_left_mem htr (hEq ▸ hzM)
      have hanM := pair_right_mem htr (hEq ▸ hzM)
      have haM := pair_left_mem htr hanM
      have hnM := pair_right_mem htr hanM
      have hhM := pair_right_mem htr (htr.mem_of_mem hselM hsel)
      exact ⟨⟨b, hbM⟩, ⟨a, haM⟩, ⟨n, hnM⟩, ⟨h, hhM⟩, hEq, hF1,
        fun a' ha' ↦ hmin a'.val ha', hsel, hbn⟩
    rw [hEqψ]
    exact hD.sep_mem htr hcomp (hrud.prod_mem hUM (hrud.prod_mem hγM hωM))
  have hψInj : ZFSet.IsZFInjection U (γ.toZFSet.prod Ordinal.omega0.toZFSet) ψ := by
    refine ⟨⟨ZFSet.sep_subset, fun b hb ↦ ?_⟩, fun b₁ _ b₂ _ p h1 h2 ↦ ?_⟩
    · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < γ ∧ ZFSet.pair ξ.toZFSet b ∈ F}
      have hne : S.Nonempty := by
        obtain ⟨a, hab⟩ := ZFSet.mem_ran_iff.mp hb
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hFsub hab)).1
        exact ⟨ξ, hξ, hab⟩
      let ξ₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hne
      obtain ⟨hξ₀γ, hξ₀F⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hne
      have hξ₀mem : ξ₀.toZFSet ∈ γ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ₀γ
      obtain ⟨h, hsel, _⟩ := hselF.2 ξ₀.toZFSet hξ₀mem
      obtain ⟨_, a', h', hEq, hhInj⟩ := ZFSet.mem_sep.mp (hselR ξ₀.toZFSet h hsel)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hbFa : b ∈ α.toZFSet.sep fun b' ↦ ZFSet.pair ξ₀.toZFSet b' ∈ F :=
        ZFSet.mem_sep.mpr ⟨hUsub hb, hξ₀F⟩
      obtain ⟨n, hbn, _⟩ := hhInj.1.2 b hbFa
      have hnω := (ZFSet.pair_mem_prod.mp (hhInj.1.1 hbn)).2
      have hmin : ∀ a' ∈ ξ₀.toZFSet, ZFSet.pair a' b ∉ F := fun a' ha' hF' ↦ by
        obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hη.trans hξ₀γ, hF'⟩ hη
      refine ⟨ZFSet.pair ξ₀.toZFSet n, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hb, ZFSet.pair_mem_prod.mpr ⟨hξ₀mem, hnω⟩⟩,
            b, ξ₀.toZFSet, n, h, rfl, hξ₀F, hmin, hsel, hbn⟩, fun p hp ↦ ?_⟩
      obtain ⟨hpProd, b', a', n', h', hEq, hF', hmin', hsel', hbn'⟩ := ZFSet.mem_sep.mp hp
      obtain ⟨hbEq, hpEq⟩ := ZFSet.pair_injective hEq
      subst hbEq
      have ha'γ := (ZFSet.pair_mem_prod.mp (hpEq ▸ (ZFSet.pair_mem_prod.mp hpProd).2)).1
      obtain ⟨η, hηγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'γ
      have hηEq : η = ξ₀ := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ξ₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hξ₀F)
        (not_lt.mp fun hlt ↦ hmin η.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hF')
      subst hηEq
      have hhEq : h' = h := (hselF.2 ξ₀.toZFSet hξ₀mem).unique hsel' hsel
      have hnEq : n' = n := (hhInj.1.2 b hbFa).unique (hhEq ▸ hbn') hbn
      rw [hpEq, hnEq]
    · obtain ⟨hp1, b₁', a₁, n₁, h₁, hEq1, hF1, _, hsel1, hbn1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, b₂', a₂, n₂, h₂, hEq2, hF2, _, hsel2, hbn2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, hpEq1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hpEq2⟩ := ZFSet.pair_injective hEq2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hpEq1.symm.trans hpEq2)
      have haγ := (ZFSet.pair_mem_prod.mp (hpEq1 ▸ (ZFSet.pair_mem_prod.mp hp1).2)).1
      have hhEq : h₁ = h₂ := (hselF.2 a₁ haγ).unique hsel1 hsel2
      obtain ⟨_, a', h', hEq, hhInj⟩ := ZFSet.mem_sep.mp (hselR a₁ h₁ hsel1)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hhInj.2 b₁ (ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hFsub hF1)).2, hF1⟩)
        b₂ (ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hFsub hF2)).2, hF2⟩) n₁ hbn1
        (hhEq ▸ hbn2)
  let eProd : ZFSet.{u} := ((γ.toZFSet.prod Ordinal.omega0.toZFSet).prod
      (θ.toZFSet.prod θ.toZFSet)).sep fun z ↦
    ∃ a n u v : ZFSet.{u}, z = ZFSet.pair (ZFSet.pair a n) (ZFSet.pair u v) ∧
      ZFSet.pair a u ∈ e ∧ ZFSet.pair n v ∈ e
  have heProdM : eProd ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ a n u v : M, (xs 0).val = ZFSet.pair (ZFSet.pair a.val n.val) (ZFSet.pair u.val v.val) ∧
          ZFSet.pair a.val u.val ∈ e ∧ ZFSet.pair n.val v.val ∈ e := by
      have h7 : M.StDef (n := 7) fun zs ↦
          (zs 0).val = ZFSet.pair (zs 2).val (zs 3).val ∧
          (zs 1).val = ZFSet.pair (zs 4).val (zs 5).val ∧
          (zs 6).val = ZFSet.pair (zs 0).val (zs 1).val ∧
          ZFSet.pair (zs 2).val (zs 4).val ∈ e ∧ ZFSet.pair (zs 3).val (zs 5).val ∈ e :=
        ((isDef_isPair htr).relabel (n := 7) ![2, 3, 0]).and <|
        ((isDef_isPair htr).relabel (n := 7) ![4, 5, 1]).and <|
        ((isDef_isPair htr).relabel (n := 7) ![0, 1, 6]).and <|
        ((stDef_pairMem_const htr ⟨e, heM⟩ 0 1).relabel (n := 7) ![2, 4]).and <|
        ((stDef_pairMem_const htr ⟨e, heM⟩ 0 1).relabel (n := 7) ![3, 5])
      exact h7.ex.ex.ex.ex.ex.ex.congr fun xs ↦
        ⟨fun ⟨a, n, u, v, hEq, he1, he2⟩ ↦
          ⟨v, u, n, a, ⟨ZFSet.pair u.val v.val, hrud.pair_mem u.property v.property⟩,
            ⟨ZFSet.pair a.val n.val, hrud.pair_mem a.property n.property⟩, rfl, rfl, hEq, he1, he2⟩,
         fun ⟨v, u, n, a, _, _, hp1, hp2, hEq, he1, he2⟩ ↦
          ⟨a, n, u, v, hp1 ▸ hp2 ▸ hEq, he1, he2⟩⟩
    have hEqE : eProd = ((γ.toZFSet.prod Ordinal.omega0.toZFSet).prod
        (θ.toZFSet.prod θ.toZFSet)).sep (fun z ↦
          ∃ a n u v : M, z = ZFSet.pair (ZFSet.pair a.val n.val) (ZFSet.pair u.val v.val) ∧
            ZFSet.pair a.val u.val ∈ e ∧ ZFSet.pair n.val v.val ∈ e) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [eProd, ZFSet.mem_sep]
      refine and_congr_right fun hz ↦ ⟨fun ⟨a, n, u, v, hEq, h1, h2⟩ ↦ ?_,
        fun ⟨a, n, u, v, hEq, h1, h2⟩ ↦ ⟨a.val, n.val, u.val, v.val, hEq, h1, h2⟩⟩
      have hzM := htr.mem_of_mem
        (hrud.prod_mem (hrud.prod_mem hγM hωM) (hrud.prod_mem hθM hθM)) hz
      have hlM := pair_left_mem htr (hEq ▸ hzM)
      have hrM := pair_right_mem htr (hEq ▸ hzM)
      exact ⟨⟨a, pair_left_mem htr hlM⟩, ⟨n, pair_right_mem htr hlM⟩,
        ⟨u, pair_left_mem htr hrM⟩, ⟨v, pair_right_mem htr hrM⟩, hEq, h1, h2⟩
    rw [hEqE]
    exact hD.sep_mem htr hcomp (hrud.prod_mem (hrud.prod_mem hγM hωM) (hrud.prod_mem hθM hθM))
  have heProdInj : ZFSet.IsZFInjection (γ.toZFSet.prod Ordinal.omega0.toZFSet)
      (θ.toZFSet.prod θ.toZFSet) eProd := by
    have hγsub : γ.toZFSet ⊆ μ.toZFSet := fun x hx ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le (le_max_left _ _))
    have hωsub : Ordinal.omega0.toZFSet ⊆ μ.toZFSet := fun x hx ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le (le_max_right _ _))
    refine ⟨⟨ZFSet.sep_subset, fun p hp ↦ ?_⟩, fun p₁ _ p₂ _ q h1 h2 ↦ ?_⟩
    · obtain ⟨a, ha, n, hn, rfl⟩ := ZFSet.mem_prod.mp hp
      obtain ⟨u, hau, _⟩ := he.1.2 a (hγsub ha)
      obtain ⟨v, hnv, _⟩ := he.1.2 n (hωsub hn)
      have huθ := (ZFSet.pair_mem_prod.mp (he.1.1 hau)).2
      have hvθ := (ZFSet.pair_mem_prod.mp (he.1.1 hnv)).2
      refine ⟨ZFSet.pair u v, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨huθ, hvθ⟩⟩,
            a, n, u, v, rfl, hau, hnv⟩, fun q hq ↦ ?_⟩
      obtain ⟨_, a', n', u', v', hEq, h1, h2⟩ := ZFSet.mem_sep.mp hq
      obtain ⟨hl, hr⟩ := ZFSet.pair_injective hEq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hl
      have huEq := (he.1.2 a (hγsub ha)).unique h1 hau
      have hvEq := (he.1.2 n (hωsub hn)).unique h2 hnv
      rw [hr, huEq, hvEq]
    · obtain ⟨_, a₁, n₁, u₁, v₁, hEq1, h1a, h1n⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, a₂, n₂, u₂, v₂, hEq2, h2a, h2n⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, hr1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hr2⟩ := ZFSet.pair_injective hEq2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hr1.symm.trans hr2)
      have ha1 := (ZFSet.pair_mem_prod.mp (he.1.1 h1a)).1
      have ha2 := (ZFSet.pair_mem_prod.mp (he.1.1 h2a)).1
      have hn1 := (ZFSet.pair_mem_prod.mp (he.1.1 h1n)).1
      have hn2 := (ZFSet.pair_mem_prod.mp (he.1.1 h2n)).1
      rw [he.2.1 a₁ ha1 a₂ ha2 u₁ h1a h2a, he.2.1 n₁ hn1 n₂ hn2 v₁ h1n h2n]
  let ι₁ : ZFSet.{u} := ZFSet.funcComp U (θ.toZFSet.prod θ.toZFSet) ψ eProd
  have hι₁M : ι₁ ∈ M :=
    hZF.funcComp_mem hUM (hrud.prod_mem hγM hωM) (hrud.prod_mem hθM hθM) hψM heProdM hψInj.1.1
  have hι₁Inj : ZFSet.IsZFInjection U (θ.toZFSet.prod θ.toZFSet) ι₁ :=
    ZFSet.isZFInjection_funcComp hψInj heProdInj
  let ι : ZFSet.{u} := ZFSet.funcComp U θ.toZFSet ι₁ π
  have hιM : ι ∈ M := hZF.funcComp_mem hUM (hrud.prod_mem hθM hθM) hθM hι₁M hπM hι₁Inj.1.1
  have hιInj : ZFSet.IsZFInjection U θ.toZFSet ι := ZFSet.isZFInjection_funcComp hι₁Inj hπ
  let g : ZFSet.{u} := (θ.toZFSet.prod α.toZFSet).sep fun z ↦
    ∃ ξ b : ZFSet.{u}, z = ZFSet.pair ξ b ∧
      (ZFSet.pair b ξ ∈ ι ∨ (b = ∅ ∧ ¬ ∃ b' ∈ U, ZFSet.pair b' ξ ∈ ι))
  have hgM : g ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ ξ b : M, (xs 0).val = ZFSet.pair ξ.val b.val ∧
          (ZFSet.pair b.val ξ.val ∈ ι ∨
            (b.val = ∅ ∧ ¬ ∃ b' : M, b'.val ∈ U ∧ ZFSet.pair b'.val ξ.val ∈ ι)) := by
      have hno : M.StDef (n :=
          1) fun ys ↦ ¬ ∃ b' : M, b'.val ∈ U ∧ ZFSet.pair b'.val (ys 0).val ∈ ι :=
        (((StDef.of_mem_const 0 ⟨U, hUM⟩).and
          ((stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1).relabel (n := 2) ![0, 1])).ex).not
      have h3 : M.StDef (n := 3) fun zs ↦
          (zs 2).val = ZFSet.pair (zs 0).val (zs 1).val ∧
          (ZFSet.pair (zs 1).val (zs 0).val ∈ ι ∨
            ((zs 1).val = ∅ ∧ ¬ ∃ b' : M, b'.val ∈ U ∧ ZFSet.pair b'.val (zs 0).val ∈ ι)) :=
        ((isDef_isPair htr).relabel (n := 3) ![0, 1, 2]).and <|
          ((stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1).relabel (n := 3) ![1, 0]).or <|
            (((StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).congr fun zs ↦ Subtype.ext_iff.symm).and
              (hno.relabel (n := 3) ![0]))
      exact h3.ex.ex.congr fun xs ↦
        ⟨fun ⟨b, ξ, hEq, hdisj⟩ ↦ ⟨ξ, b, hEq, hdisj⟩,
         fun ⟨ξ, b, hEq, hdisj⟩ ↦ ⟨b, ξ, hEq, hdisj⟩⟩
    have hEqg : g = (θ.toZFSet.prod α.toZFSet).sep (fun z ↦
        ∃ ξ b : M, z = ZFSet.pair ξ.val b.val ∧
          (ZFSet.pair b.val ξ.val ∈ ι ∨
            (b.val = ∅ ∧ ¬ ∃ b' : M, b'.val ∈ U ∧ ZFSet.pair b'.val ξ.val ∈ ι))) := by
      refine ZFSet.ext fun z ↦ ?_
      simp only [g, ZFSet.mem_sep]
      refine and_congr_right fun hz ↦ ⟨fun ⟨ξ, b, hEq, hdisj⟩ ↦ ?_,
        fun ⟨ξ, b, hEq, hdisj⟩ ↦ ⟨ξ.val, b.val, hEq, hdisj.imp id fun ⟨hb0, hno⟩ ↦
          ⟨hb0, fun ⟨b', hb'U, hb'ι⟩ ↦ hno ⟨⟨b', htr.mem_of_mem hUM hb'U⟩, hb'U, hb'ι⟩⟩⟩⟩
      have hzM := htr.mem_of_mem (hrud.prod_mem hθM hαM) hz
      exact ⟨⟨ξ, pair_left_mem htr (hEq ▸ hzM)⟩, ⟨b, pair_right_mem htr (hEq ▸ hzM)⟩, hEq,
        hdisj.imp id fun ⟨hb0, hno⟩ ↦ ⟨hb0, fun ⟨b', hb'U, hb'ι⟩ ↦ hno ⟨b'.val, hb'U, hb'ι⟩⟩⟩
    rw [hEqg]
    exact hD.sep_mem htr hcomp (hrud.prod_mem hθM hαM)
  have h0α : (∅ : ZFSet.{u}) ∈ α.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hωα)
  have hgf : ZFSet.IsFunc θ.toZFSet α.toZFSet g := by
    refine ⟨ZFSet.sep_subset, fun ξ hξ ↦ ?_⟩
    by_cases hex : ∃ b ∈ U, ZFSet.pair b ξ ∈ ι
    · obtain ⟨b, hbU, hbι⟩ := hex
      refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, hUsub hbU⟩,
        ξ, b, rfl, .inl hbι⟩, fun c hc ↦ ?_⟩
      obtain ⟨_, ξ', c', hEq, hdisj⟩ := ZFSet.mem_sep.mp hc
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with hcι | ⟨_, hno⟩
      · exact hιInj.2 c (ZFSet.pair_mem_prod.mp (hιInj.1.1 hcι)).1 b hbU ξ hcι hbι
      · exact (hno ⟨b, hbU, hbι⟩).elim
    · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, h0α⟩,
        ξ, ∅, rfl, .inr ⟨rfl, hex⟩⟩, fun c hc ↦ ?_⟩
      obtain ⟨_, ξ', c', hEq, hdisj⟩ := ZFSet.mem_sep.mp hc
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with hcι | ⟨hc0, _⟩
      · exact (hex ⟨c, (ZFSet.pair_mem_prod.mp (hιInj.1.1 hcι)).1, hcι⟩).elim
      · exact hc0
  have hgcof : ∀ b ∈ α.toZFSet, ∃ ξ ∈ θ.toZFSet, ∃ c ∈ α.toZFSet,
      ZFSet.pair ξ c ∈ g ∧ (b = c ∨ b ∈ c) := fun b hb ↦ by
    obtain ⟨a, _, c, hc, hac, hle⟩ := hcof b hb
    have hcU : c ∈ U := ZFSet.mem_ran_iff.mpr ⟨a, hfsubF hac⟩
    obtain ⟨ξ, hcξ, _⟩ := hιInj.1.2 c hcU
    have hξθ := (ZFSet.pair_mem_prod.mp (hιInj.1.1 hcξ)).2
    exact ⟨ξ, hξθ, c, hc,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξθ, hc⟩, ξ, c, rfl, .inl hcξ⟩, hle⟩
  exact hreg.2.2 θ hθα ⟨g, hgM, hgf, hgcof⟩

/-- Any $M$-ccc forcing extension preserves all inner-model regular cardinals in both directions. -/
theorem ccc_isInnerModelRegularCardinal_iff (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leSet one) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) (α : Ordinal.{u}) :
    (M.genericExtension G).IsInnerModelRegularCardinal α ↔ M.IsInnerModelRegularCardinal α := by
  have hZF := hM.isZFModel; have honeM := hCCC.2.2.2.1
  have hsub : M ⊆ M.genericExtension G := stSubs_genericExtension hZF honeM hG.2.1
  constructor
  · rintro ⟨hωα, ⟨hαG, hcardG⟩, hregG⟩
    refine ⟨hωα, ⟨(ord_mem_genericExtension_iff hZF honeM hG.2.1).mp hαG,
      fun β hβα ⟨f, hfM, hf⟩ ↦ hcardG β hβα ⟨f, hsub hfM, hf⟩⟩,
      fun γ hγα ⟨f, hfM, hff, hcof⟩ ↦ hregG γ hγα ⟨f, hsub hfM, hff, hcof⟩⟩
  · intro hreg
    rcases hreg.1.eq_or_lt with rfl | hωα
    · have hωCardG : (M.genericExtension G).IsInnerModelCardinal Ordinal.omega0 := by
        rw [← Cardinal.ord_aleph0]
        exact isInnerModelCardinal_ord Cardinal.aleph0
          (by rw [Cardinal.ord_aleph0]; exact hsub hreg.2.1.1)
      refine ⟨le_rfl, hωCardG, fun γ hγ ⟨f, _, hff, hcof⟩ ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ
      exact not_cofinal_nat_omega0 hff hcof
    · refine ⟨hreg.1, ⟨hsub hreg.2.1.1, fun β hβα ⟨f, hfG, hf⟩ ↦ ?_⟩,
        fun γ hγα ⟨f, hfG, hff, hcof⟩ ↦
          ccc_not_cofinal_of_gt_omega0 hM hCCC hG hωα hreg hγα hfG hff hcof⟩
      exact ccc_not_cofinal_of_gt_omega0 hM hCCC hG hωα hreg hβα hfG hf.1 fun b hb ↦ by
        obtain ⟨a, ha, hab⟩ := hf.2.2 b hb
        exact ⟨a, ha, b, hb, hab, .inl rfl⟩

/-- Any $M$-ccc forcing extension preserves all inner-model cardinals in both directions. -/
theorem ccc_isInnerModelCardinal_iff (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leSet one) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) (α : Ordinal.{u}) :
    (M.genericExtension G).IsInnerModelCardinal α ↔ M.IsInnerModelCardinal α := by
  have hZF := hM.isZFModel
  have hP := hCCC.1; have hpM := hCCC.2.1; have hleM := hCCC.2.2.1; have honeM := hCCC.2.2.2.1
  have hsub : M ⊆ M.genericExtension G := stSubs_genericExtension hZF honeM hG.2.1
  have hZFG := stZFModel_genericExtension hZF hP hpM hleM honeM hG
  constructor
  · rintro ⟨hαG, hcardG⟩
    exact ⟨(ord_mem_genericExtension_iff hZF honeM hG.2.1).mp hαG,
      fun β hβα ⟨f, hfM, hf⟩ ↦ hcardG β hβα ⟨f, hsub hfM, hf⟩⟩
  · intro hcard
    by_cases hαω : α ≤ Ordinal.omega0
    · have hord : α.card.ord = α := by
        rcases hαω.eq_or_lt with rfl | hlt
        · rw [Ordinal.card_omega0, Cardinal.ord_aleph0]
        · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
          simp
      have hmem : α.card.ord.toZFSet ∈ M.genericExtension G := by
        rw [hord]; exact hsub hcard.1
      have hcard' := isInnerModelCardinal_ord α.card hmem
      rwa [hord] at hcard'
    · push Not at hαω
      refine ⟨hsub hcard.1, fun β hβα ⟨f, hfG, hf⟩ ↦ ?_⟩
      let μ₀ : Ordinal.{u} := max β Ordinal.omega0
      have hμ₀α : μ₀ < α := max_lt hβα hαω
      have hμ₀M : μ₀.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hμ₀α.le hcard.1
      obtain ⟨θ, hθμ₀, hθCard, e₀, he₀M, he₀⟩ := hZF.exists_isInnerModelCardinal_bij_ord hμ₀M
      have hθα : θ < α := hθμ₀.trans_lt hμ₀α
      let e : ZFSet.{u} := ZFSet.funcInv μ₀.toZFSet θ.toZFSet e₀
      have heM : e ∈ M := hZF.funcInv_mem hθCard.1 hμ₀M he₀M
      have he : ZFSet.IsZFBijection μ₀.toZFSet θ.toZFSet e := ZFSet.isZFBijection_funcInv he₀
      have hωθ : Ordinal.omega0 ≤ θ := by
        by_contra hlt
        push Not at hlt
        have hce := ZFSet.card_eq_of_isZFBijection he
        rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet] at hce
        have h1 : (Cardinal.aleph0 : Cardinal.{u}) ≤ μ₀.card := by
          rw [← Ordinal.card_omega0]; exact Ordinal.card_le_card (le_max_right β Ordinal.omega0)
        have h2 : θ.card < Cardinal.aleph0 := by
          obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
          simp
        exact not_lt_of_ge (hce ▸ h1) h2
      let γ : Ordinal.{u} := M.innerModelOrdSucc θ
      have hspec := hZF.stInnrModelOrdSucc_spc hθCard.1
      have hθγ : θ < γ := hspec.1
      have hγα : γ ≤ α := hspec.2.2 α hθα hcard
      have hγRegM : M.IsInnerModelRegularCardinal γ :=
        hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωθ hθCard
      have hγCardG : (M.genericExtension G).IsInnerModelCardinal γ :=
        ((ccc_isInnerModelRegularCardinal_iff hM hCCC hG γ).mpr hγRegM).2.1
      have hγM : γ.toZFSet ∈ M := hγRegM.2.1.1
      have hβM : β.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hβα.le hcard.1
      have hfinvG : ZFSet.funcInv α.toZFSet β.toZFSet f ∈ M.genericExtension G :=
        hZFG.funcInv_mem (hsub hβM) (hsub hcard.1) hfG
      have hfinvInj : ZFSet.IsZFInjection α.toZFSet β.toZFSet
          (ZFSet.funcInv α.toZFSet β.toZFSet f) :=
        ⟨(ZFSet.isZFBijection_funcInv hf).1, (ZFSet.isZFBijection_funcInv hf).2.1⟩
      have hrestrG : ZFSet.funcRestrict (ZFSet.funcInv α.toZFSet β.toZFSet f) γ.toZFSet ∈
          M.genericExtension G :=
        hZFG.funcRestrict_mem hfinvG (hsub hγM)
      have hγsubα : γ.toZFSet ⊆ α.toZFSet := fun x hx ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hγα)
      have hrestrInj : ZFSet.IsZFInjection γ.toZFSet β.toZFSet
          (ZFSet.funcRestrict (ZFSet.funcInv α.toZFSet β.toZFSet f) γ.toZFSet) := by
        refine ⟨⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
        · obtain ⟨hz', x, hxγ, y, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hz
          exact ZFSet.pair_mem_prod.mpr ⟨hxγ, (ZFSet.pair_mem_prod.mp (hfinvInj.1.1 hz')).2⟩
        · obtain ⟨b, hab, huniq⟩ := hfinvInj.1.2 a (hγsubα ha)
          refine ⟨b, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hab, ha⟩, fun c hc ↦
            huniq c (ZFSet.pair_mem_funcRestrict_iff.mp hc).1⟩
        · exact hfinvInj.2 a₁ (hγsubα ha₁) a₂ (hγsubα ha₂) b
            (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
      have hβsubμ : β.toZFSet ⊆ μ₀.toZFSet := fun x hx ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le (le_max_left _ _))
      have heβG : ZFSet.funcRestrict e β.toZFSet ∈ M.genericExtension G :=
        hZFG.funcRestrict_mem (hsub heM) (hsub hβM)
      have heβInj : ZFSet.IsZFInjection β.toZFSet θ.toZFSet (ZFSet.funcRestrict e β.toZFSet) := by
        refine ⟨⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
        · obtain ⟨hz', x, hxβ, y, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hz
          exact ZFSet.pair_mem_prod.mpr ⟨hxβ, (ZFSet.pair_mem_prod.mp (he.1.1 hz')).2⟩
        · obtain ⟨b, hab, huniq⟩ := he.1.2 a (hβsubμ ha)
          refine ⟨b, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hab, ha⟩, fun c hc ↦
            huniq c (ZFSet.pair_mem_funcRestrict_iff.mp hc).1⟩
        · exact he.2.1 a₁ (hβsubμ ha₁) a₂ (hβsubμ ha₂) b
            (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
      let ι : ZFSet.{u} := ZFSet.funcComp γ.toZFSet θ.toZFSet
        (ZFSet.funcRestrict (ZFSet.funcInv α.toZFSet β.toZFSet f) γ.toZFSet)
        (ZFSet.funcRestrict e β.toZFSet)
      have hιG : ι ∈ M.genericExtension G :=
        hZFG.funcComp_mem (hsub hγM) (hsub hβM) (hsub hθCard.1) hrestrG heβG hrestrInj.1.1
      have hιInj : ZFSet.IsZFInjection γ.toZFSet θ.toZFSet ι :=
        ZFSet.isZFInjection_funcComp hrestrInj heβInj
      exact hZFG.stNot_exists_isZFInjection_of_isInnerModelCrdnal hγCardG hθγ ⟨ι, hιG, hιInj⟩

/-- Any $M$-ccc forcing extension preserves $\omega_1^M$. -/
theorem ccc_modelOmegaOne_eq (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leSet one) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).modelOmegaOne = M.modelOmegaOne :=
  modelOmegaOne_eq_of_isInnerModelCardinal_iff
    (ccc_isInnerModelCardinal_iff hM hCCC hG)
    ⟨M.modelOmegaOne, hM.isZFModel.modelOmegaOne_spec.1, hM.isZFModel.modelOmegaOne_spec.2.1⟩

end ZFClass

module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenCard

/-!
# The Generalized Continuum Hypothesis in Gödel's Constructible Universe

Establishes pillar **C3** (`ZFSet.satisfiesGCH_constructibleClass_aux`) of
`ZFSet.godel_jensen_fine_structure` under standard Lean axioms:
for every infinite `L`-cardinal `α`, `L` contains a bijection between `𝒫(α) ∩ L` and `(α^+)^L`.

## Proof outline
1. **Cardinality bounds in $L$**: inject `formAll`, `skolemHull`, and every `sStage ν` (`ν < κ`)
   into `α` inside `L`, and deduce `(jensen κ, sOrder κ) ≅ (κ, ∈)` inside `L`, where
   `κ = L.innerModelOrdSucc α`.
2. **Condensation and GCH (`ZFSet.satisfiesGCH_constructibleClass_aux`)**: for every `X ∈ 𝒫(α) ∩ L`,
   collapse `H := skolemHull (jensen θ) (sOrder (ω * θ)) (α ∪ {X})` to `jensen β` via
   `exists_jensen_iso_of_elementary_subset`, match the order types of `jensen β` and `H` via
   `IsZFOrdRelIso.unique` to obtain `β < κ`, hence `𝒫(α) ∩ L ⊆ jensen κ`; finally rule out
   size `< κ` by Cantor diagonalization inside `L`.

## Main declarations
* `ZFSet.exists_isZFInjection_skolemHull`, `ZFSet.exists_ord_relIso_jensen_innerModelOrdSucc`,
  `ZFSet.satisfiesGCH_constructibleClass_aux`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 2. Cardinality Bounds for `formAll`, `skolemHull`, `sStage`, and `jensen` in $L$ -/

private lemma formAll_subset_jensen_one : formAll.{u} ⊆ jensen.{u} 1 := by
  have hrc1 := isRudClosedSet_jensen_of_pos (zero_lt_one : (0 : Ordinal.{u}) < 1)
  have hnat : ∀ k : ℕ, natZF.{u} k ∈ jensen.{u} 1 := fun k ↦ by
    rw [natZF_def, toZFSet_mem_jensen_iff, mul_one]
    exact Ordinal.natCast_lt_omega0 k
  have hstage : ∀ h : ℕ, formStage.{u} h ⊆ jensen.{u} 1 := by
    intro h
    induction h with
    | zero =>
      intro c hc
      rw [formStage_zero] at hc
      rcases mem_union.mp hc with h1 | h2
      · rcases mem_union.mp h1 with hbot | heq
        · rw [mem_singleton.mp hbot]
          exact hrc1.pair_mem (hnat 0) (natZF_zero ▸ hnat 0)
        · obtain ⟨t, ht, q, hq, rfl⟩ := mem_prod.mp heq
          obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hq
          obtain ⟨ni, rfl⟩ := mem_omega_iff_natZF.mp hi
          obtain ⟨nj, rfl⟩ := mem_omega_iff_natZF.mp hj
          rw [mem_singleton.mp ht]
          exact hrc1.pair_mem (hnat 1) (hrc1.pair_mem (hnat ni) (hnat nj))
      · obtain ⟨t, ht, q, hq, rfl⟩ := mem_prod.mp h2
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hq
        obtain ⟨ni, rfl⟩ := mem_omega_iff_natZF.mp hi
        obtain ⟨nj, rfl⟩ := mem_omega_iff_natZF.mp hj
        rw [mem_singleton.mp ht]
        exact hrc1.pair_mem (hnat 2) (hrc1.pair_mem (hnat ni) (hnat nj))
    | succ h ih =>
      intro c hc
      rw [formStage_succ] at hc
      rcases mem_union.mp hc with h1 | h2
      · rcases mem_union.mp h1 with hprev | himp
        · exact ih hprev
        · obtain ⟨t, ht, q, hq, rfl⟩ := mem_prod.mp himp
          obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_prod.mp hq
          rw [mem_singleton.mp ht]
          exact hrc1.pair_mem (hnat 3) (hrc1.pair_mem (ih hc1) (ih hc2))
      · obtain ⟨t, ht, c1, hc1, rfl⟩ := mem_prod.mp h2
        rw [mem_singleton.mp ht]
        exact hrc1.pair_mem (hnat 4) (ih hc1)
  intro c hc
  obtain ⟨h, hh⟩ := mem_formAll_iff.mp hc
  exact hstage h hh

private lemma sStage_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (ν : Ordinal.{u}) : sStage ν ∈ M := by
  have h1 : sStage ν ∈ jensen (ν / Ordinal.omega0 + 1) := by
    refine sStage_mem_jensen_of_lt ?_
    simpa [Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div ν Ordinal.omega0_ne_zero
  exact jensenClass_subset_of_isInnerModel hM (mem_jensenClass_iff.mpr ⟨_, h1⟩)

private lemma sOrder_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (ν : Ordinal.{u}) : sOrder ν ∈ M := by
  have h1 : sOrder ν ∈ jensen (ν / Ordinal.omega0 + 1) := by
    refine sOrder_mem_jensen_of_lt ?_
    simpa [Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div ν Ordinal.omega0_ne_zero
  exact jensenClass_subset_of_isInnerModel hM (mem_jensenClass_iff.mpr ⟨_, h1⟩)

private lemma exists_isZFInjection_formAll {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) :
    ∃ f ∈ M, IsZFInjection formAll o.toZFSet f := by
  have hord := hM.isInnerModel.toZFSet_mem
  have hJ1M : jensen.{u} 1 ∈ M := jensen_mem_of_isInnerModel hM.isInnerModel 1
  have hR1M : sOrder.{u} Ordinal.omega0 ∈ M := sOrder_mem_of_isInnerModel hM.isInnerModel _
  have hEqJ1 : sStage.{u} Ordinal.omega0 = jensen.{u} 1 := by
    simpa [mul_one] using sStage_omega0_mul (1 : Ordinal.{u})
  have hwo : IsWellOrder (jensen.{u} 1) (fun x y : jensen.{u} 1 ↦
      pair x.val y.val ∈ sOrder Ordinal.omega0) := by
    rw [← hEqJ1]; exact isWellOrder_sOrder Ordinal.omega0
  obtain ⟨ξ, e, heM, he⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hM hJ1M hR1M hwo
  have hξle : ξ ≤ Ordinal.omega0 := by
    by_contra hlt
    have hωξ : Ordinal.omega0 < ξ := lt_of_not_ge hlt
    obtain ⟨a, hae, _⟩ := he.2.1.2 Ordinal.omega0.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hωξ)
    have haJ : a ∈ sStage Ordinal.omega0 := hEqJ1 ▸ (pair_mem_prod.mp (he.2.1.1 hae)).2
    rw [sStage_of_isSuccLimit Ordinal.isSuccLimit_omega0, mem_iUnion] at haJ
    obtain ⟨⟨ν, hνω⟩, haν⟩ := haJ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hνω
    have htrξ : ∀ {u}, u ∈ Ordinal.omega0.toZFSet → u ∈ ξ.toZFSet := fun hu ↦
      (isOrdinal_toZFSet ξ).isTransitive.mem_trans hu (Ordinal.toZFSet_mem_toZFSet_iff.mpr hωξ)
    have hex : ∀ u : Ordinal.omega0.toZFSet, ∃ x : sStage (n : Ordinal.{u}),
        pair u.val x.val ∈ e := fun u ↦ by
      obtain ⟨x, hux, _⟩ := he.2.1.2 u.val (htrξ u.property)
      have hxJ : x ∈ jensen 1 := (pair_mem_prod.mp (he.2.1.1 hux)).2
      have hxa : pair x a ∈ sOrder Ordinal.omega0 :=
        (he.2.2.2 u.val (htrξ u.property) Ordinal.omega0.toZFSet
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hωξ)
          x hxJ a (pair_mem_prod.mp (he.2.1.1 hae)).2 hux hae).mp u.property
      have hxn : x ∈ sStage (n : Ordinal.{u}) :=
        (sStage_initSeg_sOrder (Ordinal.natCast_lt_omega0 n).le haν hxa).1
      exact ⟨⟨x, hxn⟩, hux⟩
    let φ : Ordinal.omega0.toZFSet → sStage (n : Ordinal.{u}) := fun u ↦ Classical.choose (hex u)
    have hφinj : Function.Injective φ := fun u₁ u₂ hEq ↦ Subtype.ext <|
      he.isZFBijection.2.1 u₁.val (htrξ u₁.property) u₂.val (htrξ u₂.property) (φ u₁).val
        (Classical.choose_spec (hex u₁)) (hEq ▸ Classical.choose_spec (hex u₂))
    have hcard : Ordinal.omega0.toZFSet.card ≤ (sStage (n : Ordinal.{u})).card := by
      rw [← Cardinal.lift_le.{u + 1}, ← cardinalMk_coe_sort, ← cardinalMk_coe_sort]
      exact Cardinal.mk_le_of_injective hφinj
    exact (card_sStage_nat_lt_aleph0 n).not_ge
      (by simpa using hcard : ℵ₀ ≤ (sStage (n : Ordinal.{u})).card)
  obtain ⟨eInv, heInvM, heInv, _⟩ :=
    zfInv_mem_isZFBijection hM.isInnerModel (hord ξ) hJ1M heM he.isZFBijection
  obtain ⟨f, hfM, hf⟩ := zfRestrict_mem_isZFInjection hM.isInnerModel
    (formAll_mem_of_isInnerModel hM.isInnerModel) (hord ξ) heInvM
    formAll_subset_jensen_one heInv.isZFInjection
  refine ⟨f, hfM, isZFInjection_widen_codomain ?_ hf⟩
  intro x hx
  obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le (hξle.trans hω))

private lemma exists_isZFInjection_skolemStep {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {U R B : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hBM : B ∈ M)
    (_hBU : B ⊆ U) (hwo : IsWellOrder U (fun x y : U ↦ pair x.val y.val ∈ R))
    (hBinj : ∃ f ∈ M, IsZFInjection B o.toZFSet f) :
    ∃ f ∈ M, IsZFInjection (skolemStep U R B) o.toZFSet f := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hcomp := hM.isInnerModel.satisfiesComprehension
  have hwM : ZFSet.omega ∈ M :=
    omega_eq_toZFSet_omega0 ▸ hM.isInnerModel.toZFSet_mem Ordinal.omega0
  have hFAM : formAll ∈ M := formAll_mem_of_isInnerModel hM.isInnerModel
  have hFBM : finSeqs B ∈ M := finSeqs_mem_of_isInnerModel hM.isInnerModel hBM
  have hFUM : finSeqs U ∈ M := finSeqs_mem_of_isInnerModel hM.isInnerModel hUM
  have hSAM : satAll U ∈ M := satAll_mem_of_isInnerModel hM.isInnerModel hUM
  let D : ZFSet.{u} := prod formAll (finSeqs B)
  have hDM : D ∈ M := hrc.prod_mem hFAM hFBM
  let Wstep : ZFSet.{u} := U.sep (fun w ↦ ∃ c ∈ formAll, ∃ s ∈ finSeqs U, ∃ n ∈ ZFSet.omega,
    IsFinSeq n B s ∧
    (∃ s' ∈ finSeqs U, IsExt s n w s' ∧ pair c s' ∈ satAll U) ∧
    ∀ w' ∈ U, (∃ s' ∈ finSeqs U, IsExt s n w' s' ∧ pair c s' ∈ satAll U) →
      w' = w ∨ pair w w' ∈ R)
  have hD0_fin : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      xs 1 ∈ xs 0 ∧ (∀ p ∈ xs 3, ∃ k ∈ xs 1, ∃ a ∈ xs 2, p = pair k a) ∧
      (∀ k ∈ xs 1, ∃ a ∈ xs 2, pair k a ∈ xs 3) ∧
      (∀ k a₁, pair k a₁ ∈ xs 3 → ∀ k' a₂, pair k' a₂ ∈ xs 3 → k = k' → a₁ = a₂)) :=
    isD0_isFinSeq
  have hD0_W : IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      ∃ c ∈ xs 1, ∃ s ∈ xs 2, ∃ n ∈ xs 3,
        (n ∈ xs 3 ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ xs 4, p = pair k a) ∧
          (∀ k ∈ n, ∃ a ∈ xs 4, pair k a ∈ s) ∧
          (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
        (∃ s' ∈ xs 2, IsExt s n (xs 0) s' ∧ pair c s' ∈ xs 5) ∧
        ∀ w' ∈ xs 6, (∃ s' ∈ xs 2, IsExt s n w' s' ∧ pair c s' ∈ xs 5) →
          w' = xs 0 ∨ pair (xs 0) w' ∈ xs 7) :=
    IsD0.bdEx 1 <| IsD0.bdEx 3 <| IsD0.bdEx 5 <|
      (hD0_fin.relabel ![6, 0, 7, 1]).and <|
      (IsD0.bdEx 5 <| (isD0_isExt.relabel ![2, 1, 4, 0]).and (isD0_pair_mem.relabel ![3, 0, 9])).and
      (IsD0.bdAll 9 <|
        (IsD0.bdEx 6 <| (isD0_isExt.relabel ![3, 2, 1, 0]).and
          (isD0_pair_mem.relabel ![4, 0, 10])).imp
        ((IsD0.of_eq 0 4).or (isD0_pair_mem.relabel ![4, 0, 11])))
  have hWstepM : Wstep ∈ M := hD0_W.sep_mem_of_comprehension htr hcomp hUM
    ![⟨formAll, hFAM⟩, ⟨finSeqs U, hFUM⟩, ⟨ZFSet.omega, hwM⟩, ⟨B, hBM⟩,
      ⟨satAll U, hSAM⟩, ⟨U, hUM⟩, ⟨R, hRM⟩]
  have hD0_G : IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      ∃ q w, xs 0 = pair q w ∧ ∃ c s, q = pair c s ∧ ∃ n ∈ xs 1,
        (n ∈ xs 1 ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ xs 2, p = pair k a) ∧
          (∀ k ∈ n, ∃ a ∈ xs 2, pair k a ∈ s) ∧
          (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
        (∃ s' ∈ xs 3, IsExt s n w s' ∧ pair c s' ∈ xs 4) ∧
        ∀ w' ∈ xs 5, (∃ s' ∈ xs 3, IsExt s n w' s' ∧ pair c s' ∈ xs 4) →
          w' = w ∨ pair w w' ∈ xs 6) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 5 <|
      (hD0_fin.relabel ![6, 0, 7, 2]).and <|
      (IsD0.bdEx 8 <|
        (isD0_isExt.relabel ![3, 1, 5, 0]).and (isD0_pair_mem.relabel ![2, 0, 10])).and
      (IsD0.bdAll 10 <|
        (IsD0.bdEx 9 <| (isD0_isExt.relabel ![4, 2, 1, 0]).and
          (isD0_pair_mem.relabel ![3, 0, 11])).imp
        ((IsD0.of_eq 0 5).or (isD0_pair_mem.relabel ![5, 0, 12])))
  let G : ZFSet.{u} := (prod D Wstep).sep (fun p ↦
    ∃ q w, p = pair q w ∧ ∃ c s, q = pair c s ∧ ∃ n ∈ ZFSet.omega,
      IsFinSeq n B s ∧
      (∃ s' ∈ finSeqs U, IsExt s n w s' ∧ pair c s' ∈ satAll U) ∧
      ∀ w' ∈ U, (∃ s' ∈ finSeqs U, IsExt s n w' s' ∧ pair c s' ∈ satAll U) →
        w' = w ∨ pair w w' ∈ R)
  have hGM : G ∈ M := hD0_G.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hDM hWstepM)
    ![⟨ZFSet.omega, hwM⟩, ⟨B, hBM⟩, ⟨finSeqs U, hFUM⟩, ⟨satAll U, hSAM⟩, ⟨U, hUM⟩, ⟨R, hRM⟩]
  obtain ⟨gD, hgDM, hgD⟩ := exists_isZFInjection_prod hM rfl hω ho hFAM hFBM
    (exists_isZFInjection_formAll hM hω) (exists_isZFInjection_finSeqs hM hω ho hBM hBinj)
  obtain ⟨gW, hgWM, hgW⟩ := exists_isZFInjection_of_partial_surj hM.isInnerModel hDM hWstepM
    hgDM hGM hgD (fun q w₁ w₂ h1 h2 ↦ by
      obtain ⟨hpr1, q1', w1', hEq1, c1, s1, hq1, n1, _, hfin1, hex1, hmin1⟩ := mem_sep.mp h1
      obtain ⟨hpr2, q2', w2', hEq2, c2, s2, hq2, n2, _, hfin2, hex2, hmin2⟩ := mem_sep.mp h2
      obtain ⟨rfl, rfl⟩ := pair_injective hEq1
      obtain ⟨rfl, rfl⟩ := pair_injective hEq2
      obtain ⟨rfl, rfl⟩ := pair_injective (hq1.symm.trans hq2)
      have hnEq : n1 = n2 := isFinSeq_length_unique hfin1 hfin2
      subst hnEq
      have hw1U : w₁ ∈ U := (mem_sep.mp (pair_mem_prod.mp hpr1).2).1
      have hw2U : w₂ ∈ U := (mem_sep.mp (pair_mem_prod.mp hpr2).2).1
      rcases hmin1 w₂ hw2U hex2 with h | h12
      · exact h.symm
      · rcases hmin2 w₁ hw1U hex1 with h | h21
        · exact h
        · exact (hwo.wf.asymmetric (a := ⟨w₁, hw1U⟩) (b := ⟨w₂, hw2U⟩) h12 h21).elim)
    (fun w hw ↦ by
      obtain ⟨_, c, hcF, s, _, n, hnω, hfin, hex, hmin⟩ := mem_sep.mp hw
      have hsFB : s ∈ finSeqs B := by
        obtain ⟨m, rfl, xs, rfl⟩ := isFinSeq_iff.mp hfin
        exact encodeTuple_mem_finSeqs xs
      exact ⟨pair c s, pair_mem_prod.mpr ⟨hcF, hsFB⟩,
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hcF, hsFB⟩, hw⟩,
          pair c s, w, rfl, c, s, rfl, n, hnω, hfin, hex, hmin⟩⟩)
  have hStepEq : skolemStep U R B = B ∪ Wstep := skolemStep_def U R B
  rw [hStepEq]
  exact exists_isZFInjection_union hM hω ho hBM hWstepM hBinj ⟨gW, hgWM, hgW⟩

/-- For any infinite `M`-cardinal `o`, if `A ⊆ U` injects into `o` inside `M`, then the full
canonical `<_L`-Skolem hull `skolemHull U R A` also injects into `o` inside `M`. -/
theorem exists_isZFInjection_skolemHull {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {U R A : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hAM : A ∈ M)
    (hAU : A ⊆ U) (hwo : IsWellOrder U (fun x y : U ↦ pair x.val y.val ∈ R))
    (hAinj : ∃ f ∈ M, IsZFInjection A o.toZFSet f) :
    ∃ f ∈ M, IsZFInjection (skolemHull U R A) o.toZFSet f := by
  have hIterM : ∀ k : ℕ, skolemIter U R A k ∈ M ∧
      ∃ f ∈ M, IsZFInjection (skolemIter U R A k) o.toZFSet f := by
    intro k
    induction k with
    | zero => exact ⟨hAM, hAinj⟩
    | succ k ih =>
      exact ⟨skolemStep_mem_of_isInnerModel hM.isInnerModel hUM hRM ih.1,
        exists_isZFInjection_skolemStep hM hω ho hUM hRM ih.1 (skolemIter_subset hAU k) hwo ih.2⟩
  let Seq : ZFSet.{u} := ⋃ k : ℕ, ({pair (natZF k) (skolemIter U R A k)} : ZFSet.{u})
  have hSeqM : Seq ∈ M := skolemSeq_mem_of_isInnerModel hM.isInnerModel hUM hRM hAM
  have hHM : skolemHull U R A ∈ M := skolemHull_mem_of_isInnerModel hM.isInnerModel hUM hRM hAM
  have hwM : ZFSet.omega ∈ M :=
    omega_eq_toZFSet_omega0 ▸ hM.isInnerModel.toZFSet_mem Ordinal.omega0
  obtain ⟨idω, hidωM, hidω, _⟩ := zfId_mem_isZFBijection hM.isInnerModel hwM
  have hωInj : IsZFInjection ZFSet.omega o.toZFSet idω :=
    isZFInjection_widen_codomain (fun x hx ↦ by
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hx
      rw [natZF_def]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 k).trans_le hω))
      hidω.isZFInjection
  have hUeq : skolemHull U R A = ⋃₀ (zfRan Seq) := by
    ext x
    simp only [mem_skolemHull_iff, mem_sUnion, mem_zfRan_iff, Seq, mem_iUnion, mem_singleton]
    constructor
    · rintro ⟨k, hx⟩; exact ⟨skolemIter U R A k, ⟨natZF k, k, rfl⟩, hx⟩
    · rintro ⟨B, ⟨_, k, hEq⟩, hx⟩
      obtain ⟨_, rfl⟩ := pair_injective hEq
      exact ⟨k, hx⟩
  refine exists_isZFInjection_sUnion_indexed hM hω ho hwM hSeqM hHM ?_ ?_ hUeq
    ⟨idω, hidωM, hωInj⟩ ?_
  · intro p hp
    obtain ⟨k, rfl⟩ := by simpa [Seq] using hp
    exact ⟨natZF k, natZF_mem_omega k, skolemIter U R A k, rfl⟩
  · intro i s₁ s₂ h1 h2
    obtain ⟨k1, ei1, es1⟩ := by simpa [Seq] using h1
    obtain ⟨k2, ei2, es2⟩ := by simpa [Seq] using h2
    have hk : k1 = k2 := natZF_injective (ei1.symm.trans ei2)
    rw [es1, es2, hk]
  · intro i _ s hp
    obtain ⟨k, _, hsEq⟩ := by simpa [Seq] using hp
    rw [hsEq]
    exact (hIterM k).2

private lemma exists_isZFInjection_basisStep {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {u : ZFSet.{u}} (huM : u ∈ M) (hBSM : basisStep u ∈ M)
    (huInj : ∃ f ∈ M, IsZFInjection u o.toZFSet f) :
    ∃ f ∈ M, IsZFInjection (basisStep u) o.toZFSet f := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hcomp := hM.isInnerModel.satisfiesComprehension
  let Bi : Fin 17 → ZFSet.{u} := fun i ↦
    (basisStep u).sep (fun y ↦ ∃ a ∈ u, ∃ b ∈ u, y = basisOp i a b)
  have hBi : ∀ i : Fin 17, Bi i ∈ M ∧ ∃ f ∈ M, IsZFInjection (Bi i) o.toZFSet f := by
    intro i
    have hD0_B : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ a ∈ xs 1, ∃ b ∈ xs 1, xs 0 = basisOp i a b) :=
      IsD0.bdEx 1 <| IsD0.bdEx 2 <| (isD0_eq_basisOp i).relabel ![2, 1, 0]
    have hBiM : Bi i ∈ M := hD0_B.sep_mem_of_comprehension htr hcomp hBSM ![⟨u, huM⟩]
    have hD0_G : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦
        ∃ q y, xs 0 = pair q y ∧ ∃ a b, q = pair a b ∧ y = basisOp i a b) :=
      IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <| (isD0_eq_basisOp i).relabel ![3, 0, 1]
    let D := prod u u
    have hDM : D ∈ M := hrc.prod_mem huM huM
    let G := (prod D (Bi i)).sep (fun p ↦ ∃ q y, p = pair q y ∧ ∃ a b, q = pair a b ∧
      y = basisOp i a b)
    have hGM : G ∈ M := hD0_G.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hDM hBiM) Fin.elim0
    obtain ⟨gD, hgDM, hgD⟩ := exists_isZFInjection_prod hM rfl hω ho huM huM huInj huInj
    refine ⟨hBiM, exists_isZFInjection_of_partial_surj hM.isInnerModel hDM hBiM hgDM hGM hgD ?_ ?_⟩
    · intro q y₁ y₂ h1 h2
      obtain ⟨_, q1', y1', hEq1, a1, b1, hq1, hy1⟩ := mem_sep.mp h1
      obtain ⟨_, q2', y2', hEq2, a2, b2, hq2, hy2⟩ := mem_sep.mp h2
      obtain ⟨rfl, rfl⟩ := pair_injective hEq1
      obtain ⟨rfl, rfl⟩ := pair_injective hEq2
      obtain ⟨rfl, rfl⟩ := pair_injective (hq1.symm.trans hq2)
      exact hy1.trans hy2.symm
    · intro y hy
      obtain ⟨_, a, ha, b, hb, hyEq⟩ := mem_sep.mp hy
      exact ⟨pair a b, pair_mem_prod.mpr ⟨ha, hb⟩,
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha, hb⟩, hy⟩,
          pair a b, y, rfl, a, b, rfl, hyEq⟩⟩
  let partialU : ℕ → ZFSet.{u} :=
    Nat.rec u (fun k acc ↦ if hk : k < 17 then acc ∪ Bi ⟨k, hk⟩ else acc)
  have hpart0 : partialU 0 = u := rfl
  have hpartS : ∀ k : ℕ,
      partialU (k + 1) = if hk : k < 17 then partialU k ∪ Bi ⟨k, hk⟩ else partialU k :=
    fun _ ↦ rfl
  have hpart : ∀ k : ℕ, partialU k ∈ M ∧ ∃ f ∈ M, IsZFInjection (partialU k) o.toZFSet f := by
    intro k
    induction k with
    | zero => rw [hpart0]; exact ⟨huM, huInj⟩
    | succ k ih =>
      rw [hpartS]
      by_cases hk : k < 17
      · simp only [hk, ↓reduceDIte]
        exact ⟨hrc.union_mem ih.1 (hBi ⟨k, hk⟩).1,
          exists_isZFInjection_union hM hω ho ih.1 (hBi ⟨k, hk⟩).1 ih.2 (hBi ⟨k, hk⟩).2⟩
      · simp only [hk, ↓reduceDIte]
        exact ih
  have hmem_part : ∀ (k : ℕ) (_ : k ≤ 17) (y : ZFSet.{u}),
      y ∈ partialU k ↔ y ∈ u ∨ ∃ i : Fin 17, i.val < k ∧ y ∈ Bi i := by
    intro k
    induction k with
    | zero =>
      intro _ y
      rw [hpart0]
      simp only [Nat.not_lt_zero, false_and, exists_false, or_false]
    | succ k ih =>
      intro hk y
      have hk17 : k < 17 := Nat.lt_of_succ_le hk
      rw [hpartS]
      simp only [hk17, ↓reduceDIte, mem_union]
      rw [ih (Nat.le_of_lt hk17)]
      constructor
      · rintro ((h | ⟨i, hik, hi⟩) | hBi')
        · exact Or.inl h
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hi⟩
        · exact Or.inr ⟨⟨k, hk17⟩, Nat.lt_succ_self k, hBi'⟩
      · rintro (h | ⟨i, hik, hi⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | hEq
          · exact Or.inl (Or.inr ⟨i, hlt, hi⟩)
          · have hiFin : i = ⟨k, hk17⟩ := Fin.ext hEq
            exact Or.inr (hiFin ▸ hi)
  have hEq17 : partialU 17 = basisStep u := by
    ext y
    rw [hmem_part 17 le_rfl y, mem_basisStep_iff]
    constructor
    · rintro (h | ⟨i, _, hi⟩)
      · exact Or.inl h
      · obtain ⟨_, a, ha, b, hb, hy⟩ := mem_sep.mp hi
        exact Or.inr ⟨i, a, ha, b, hb, hy⟩
    · rintro (h | ⟨i, a, ha, b, hb, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, i.isLt, mem_sep.mpr ⟨hy ▸ basisOp_mem_basisStep i ha hb, a, ha, b, hb, hy⟩⟩
  exact hEq17 ▸ (hpart 17).2

private lemma exists_isZFInjection_sStage_of_lt {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {ν : Ordinal.{u}} (hν : ν < M.innerModelOrdSucc o) :
    ∃ f ∈ M, IsZFInjection (sStage ν) o.toZFSet f := by
  induction ν using Ordinal.limitRecOn with
  | zero =>
    rw [sStage_zero]
    exact ⟨∅, hM.isInnerModel.isRudimentaryClosed.empty_mem, isZFInjection_empty _⟩
  | add_one ξ ih =>
    have hrc := hM.isInnerModel.isRudimentaryClosed
    have hSξM : sStage ξ ∈ M := sStage_mem_of_isInnerModel hM.isInnerModel ξ
    have hInsEq : insert (sStage ξ) (sStage ξ) = sStage ξ ∪ ({sStage ξ} : ZFSet.{u}) := by
      ext z; simp [or_comm]
    have hInsM : insert (sStage ξ) (sStage ξ) ∈ M := hrc.insert_mem hSξM hSξM
    have hInsInj : ∃ f ∈ M, IsZFInjection (insert (sStage ξ) (sStage ξ)) o.toZFSet f := by
      rw [hInsEq]
      exact exists_isZFInjection_union hM hω ho hSξM (hrc.singleton_mem hSξM)
        (ih ((lt_add_one ξ).trans hν))
        (exists_isZFInjection_singleton hM.isInnerModel (Ordinal.omega0_pos.trans_le hω) hSξM)
    rw [sStage_add_one]
    exact exists_isZFInjection_basisStep hM hω ho hInsM
      (sStage_add_one ξ ▸ sStage_mem_of_isInnerModel hM.isInnerModel (ξ + 1)) hInsInj
  | limit η hη ih =>
    have htr := hM.isInnerModel.isTransitiveClass
    have hrc := hM.isInnerModel.isRudimentaryClosed
    have hord := hM.isInnerModel.toZFSet_mem
    have hcomp := hM.isInnerModel.satisfiesComprehension
    have hSηM : sStage η ∈ M := sStage_mem_of_isInnerModel hM.isInnerModel η
    have hSeqM : sOrdSeq η ∈ M := sOrdSeq_mem_of_isInnerModel hM.isInnerModel η
    have hD0_F : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ x s, xs 0 = pair x s ∧ ∃ u v, pair u v ∈ xs 1 ∧ u = x ∧
          ∃ s' r, v = pair s' r ∧ s' = s) :=
      IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_pair_mem 3 <| (IsD0.of_eq 0 2).and <|
        IsD0.bdEx_eq_pair 1 (IsD0.of_eq 0 5)
    let F : ZFSet.{u} := (prod η.toZFSet (sStage η)).sep (fun p ↦
      ∃ x s, p = pair x s ∧ ∃ u v, pair u v ∈ sOrdSeq η ∧ u = x ∧
        ∃ s' r, v = pair s' r ∧ s' = s)
    have hFM : F ∈ M := hD0_F.sep_mem_of_comprehension htr hcomp
      (hrc.prod_mem (hord η) hSηM) ![⟨sOrdSeq η, hSeqM⟩]
    have hFiff : ∀ x s, pair x s ∈ F ↔ ∃ ξ < η, x = ξ.toZFSet ∧ s = sStage ξ := fun x s ↦ by
      simp only [F, mem_sep, pair_mem_prod]
      constructor
      · rintro ⟨⟨hx, _⟩, x', s', hEq, u, v, hp, rfl, s'', r, rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := pair_injective hEq
        obtain ⟨ξ, hξη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨_, hvEq⟩ := pair_mem_sOrdSeq_iff.mp hp
        obtain ⟨hsEq, _⟩ := pair_injective hvEq
        exact ⟨ξ, hξη, rfl, hsEq⟩
      · rintro ⟨ξ, hξη, rfl, rfl⟩
        exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hξη, sStage_mem_of_lt hξη⟩,
          ξ.toZFSet, sStage ξ, rfl, ξ.toZFSet, pair (sStage ξ) (sOrder ξ),
          pair_mem_sOrdSeq_iff.mpr ⟨hξη.le, rfl⟩, rfl, sStage ξ, sOrder ξ, rfl, rfl⟩
    have hUeq : sStage η = ⋃₀ (zfRan F) := by
      ext z
      rw [sStage_of_isSuccLimit hη, mem_iUnion, mem_sUnion]
      constructor
      · rintro ⟨⟨ξ, hξη⟩, hz⟩
        exact ⟨sStage ξ, mem_zfRan_iff.mpr ⟨ξ.toZFSet, (hFiff _ _).mpr ⟨ξ, hξη, rfl, rfl⟩⟩, hz⟩
      · rintro ⟨s, hsRan, hzs⟩
        obtain ⟨x, hxF⟩ := mem_zfRan_iff.mp hsRan
        obtain ⟨ξ, hξη, _, rfl⟩ := (hFiff x s).mp hxF
        exact ⟨⟨ξ, hξη⟩, hzs⟩
    refine exists_isZFInjection_sUnion_indexed hM hω ho (hord η) hFM hSηM
      (fun p hp ↦ by
        obtain ⟨x, hx, s, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
        exact ⟨x, hx, s, rfl⟩)
      (fun x s₁ s₂ h1 h2 ↦ by
        obtain ⟨ξ₁, _, hx1, rfl⟩ := (hFiff x s₁).mp h1
        obtain ⟨ξ₂, _, hx2, rfl⟩ := (hFiff x s₂).mp h2
        rw [Ordinal.toZFSet_injective (hx1.symm.trans hx2)])
      hUeq (exists_isZFInjection_of_lt_innerModelOrdSucc hM hν) ?_
    intro x _ s hp
    obtain ⟨ξ, hξη, _, rfl⟩ := (hFiff x s).mp hp
    exact ih ξ hξη (hξη.trans hν)

/-- For every infinite `M`-cardinal `α` in a ZFC inner model `M`, letting
`κ := M.innerModelOrdSucc α`, `M` contains an order-isomorphism between `(κ, ∈)` and
`(jensen κ, sOrder κ)`. -/
theorem exists_ord_relIso_jensen_innerModelOrdSucc {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) (hα : M.IsInnerModelCardinal α) :
    let κ := M.innerModelOrdSucc α
    ∃ e ∈ M, IsZFOrdRelIso e κ.toZFSet (jensen κ) (sOrder κ) := by
  intro κ
  have hord := hM.isInnerModel.toZFSet_mem
  have hακ : α < κ := ZFClass.lt_innerModelOrdSucc_of_forall_ord hord α
  have hκω : Ordinal.omega0 ≤ κ := hω.trans hακ.le
  have hκC : M.IsInnerModelCardinal κ :=
    ZFClass.isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord α
  have hlim : IsSuccLimit κ :=
    PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal hM hκω hκC
  have hmul : Ordinal.omega0 * κ = κ := omega0_mul_innerModelOrdSucc_eq hM hω hα
  have hJκM : jensen κ ∈ M := jensen_mem_of_isInnerModel hM.isInnerModel κ
  have hRκM : sOrder κ ∈ M := sOrder_mem_of_isInnerModel hM.isInnerModel κ
  have hEqS : sStage κ = jensen κ := by rw [← sStage_omega0_mul κ, hmul]
  have hwo : IsWellOrder (jensen κ) (fun x y : jensen κ ↦ pair x.val y.val ∈ sOrder κ) := by
    rw [← hEqS]; exact isWellOrder_sOrder κ
  obtain ⟨ξ, e, heM, he⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hM hJκM hRκM hwo
  have hκle : κ ≤ ξ := by
    by_contra hlt
    have hξκ : ξ < κ := lt_of_not_ge hlt
    obtain ⟨eInv, heInvM, heInv, _⟩ :=
      zfInv_mem_isZFBijection hM.isInnerModel (hord ξ) hJκM heM he.isZFBijection
    have hsub : κ.toZFSet ⊆ jensen κ := fun x hx ↦ by
      obtain ⟨γ, hγκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact toZFSet_mem_jensen_iff.mpr (hmul.symm ▸ hγκ)
    obtain ⟨g, hgM, hg⟩ :=
      zfRestrict_mem_isZFInjection hM.isInnerModel (hord κ) (hord ξ) heInvM hsub heInv.isZFInjection
    exact not_exists_isZFInjection_of_isInnerModelCardinal hM hκC hξκ ⟨g, hgM, hg⟩
  have hξle : ξ ≤ κ := by
    by_contra hlt
    have hκξ : κ < ξ := lt_of_not_ge hlt
    obtain ⟨a, hae, _⟩ := he.2.1.2 κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
    have haJ : a ∈ jensen κ := (pair_mem_prod.mp (he.2.1.1 hae)).2
    have haS : a ∈ sStage κ := hEqS.symm ▸ haJ
    rw [sStage_of_isSuccLimit hlim, mem_iUnion] at haS
    obtain ⟨⟨ν, hνκ⟩, haν⟩ := haS
    have htrξ : ∀ {u}, u ∈ κ.toZFSet → u ∈ ξ.toZFSet := fun hu ↦
      (isOrdinal_toZFSet ξ).isTransitive.mem_trans hu (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
    have hD0_r : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ xs 1) := IsD0.of_mem 0 1
    have hSνM : sStage ν ∈ M := sStage_mem_of_isInnerModel hM.isInnerModel ν
    let f : ZFSet.{u} := (prod κ.toZFSet (sStage ν)).sep (fun p ↦ p ∈ e)
    have hfM : f ∈ M := hD0_r.sep_mem_of_comprehension hM.isInnerModel.isTransitiveClass
      hM.isInnerModel.satisfiesComprehension
      (hM.isInnerModel.isRudimentaryClosed.prod_mem (hord κ) hSνM) ![⟨e, heM⟩]
    have hfInj : IsZFInjection κ.toZFSet (sStage ν) f := by
      refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ x h1 h2 ↦
        he.isZFBijection.2.1 u₁ (htrξ hu₁) u₂ (htrξ hu₂) x (mem_sep.mp h1).2 (mem_sep.mp h2).2⟩
      obtain ⟨x, hux, huxU⟩ := he.2.1.2 u (htrξ hu)
      have hxJ : x ∈ jensen κ := (pair_mem_prod.mp (he.2.1.1 hux)).2
      have hxa : pair x a ∈ sOrder κ :=
        (he.2.2.2 u (htrξ hu) κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
          x hxJ a haJ hux hae).mp hu
      have hxν : x ∈ sStage ν := (sStage_initSeg_sOrder hνκ.le haν hxa).1
      exact ⟨x, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, hxν⟩, hux⟩,
        fun x' hx' ↦ huxU x' (mem_sep.mp hx').2⟩
    obtain ⟨g, hgM, hg⟩ := exists_isZFInjection_sStage_of_lt hM hω hα hνκ
    obtain ⟨h, hhM, hh, _⟩ := zfComp_mem_isZFInjection hM.isInnerModel
      (hord κ) hSνM (hord α) hfM hgM hfInj hg
    exact not_exists_isZFInjection_of_isInnerModelCardinal hM hκC hακ ⟨h, hhM, hh⟩
  have hξEq : ξ = κ := le_antisymm hξle hκle
  exact ⟨e, heM, hξEq ▸ he⟩

/-! ### 3. The Generalized Continuum Hypothesis in $L$ (Pillar C3) -/

/-- **Pillar C3**: Gödel's constructible universe satisfies the Generalized Continuum Hypothesis. -/
theorem satisfiesGCH_constructibleClass_aux : constructibleClass.{u}.SatisfiesGCH := by
  rw [ZFClass.satisfiesGCH_iff]
  intro α hω hα
  let L := constructibleClass.{u}
  have hL : L.IsInnerModel := isInnerModel_constructibleClass
  have hLZ : L.IsInnerModelZFC := isInnerModelZFC_constructibleClass_aux
  have htr := hL.isTransitiveClass
  have hrc := hL.isRudimentaryClosed
  have hord := hL.toZFSet_mem
  have hcomp := hL.satisfiesComprehension
  let κ : Ordinal.{u} := L.innerModelOrdSucc α
  have hακ : α < κ := ZFClass.lt_innerModelOrdSucc_of_forall_ord hord α
  have hκC : L.IsInnerModelCardinal κ :=
    ZFClass.isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord α
  let P : ZFSet.{u} := α.toZFSet.powerset.sep (· ∈ L)
  have hPM : P ∈ L := hL.satisfiesPowerset _ (hord α)
  have hPsub : P ⊆ jensen κ := by
    intro X hXP
    obtain ⟨hXpow, hXL⟩ := mem_sep.mp hXP
    have hXsub : X ⊆ α.toZFSet := mem_powerset.mp hXpow
    have hXJC : X ∈ jensenClass.{u} := constructibleClass_eq_jensenClass_aux ▸ hXL
    obtain ⟨θ₀, hXθ₀⟩ := mem_jensenClass_iff.mp hXJC
    let θ : Ordinal.{u} := max θ₀ (α + 1)
    have hθpos : 0 < θ :=
      ((zero_le : (0 : Ordinal.{u}) ≤ α).trans_lt (lt_add_one α)).trans_le
        (le_max_right θ₀ (α + 1))
    have hXθ : X ∈ jensen θ := by
      rcases eq_or_lt_of_le (le_max_left θ₀ (α + 1)) with hEq | hlt
      · change X ∈ jensen (max θ₀ (α + 1))
        rwa [← hEq]
      · exact (jensen_ssubset_of_lt hlt).1 hXθ₀
    have hαθ : α.toZFSet ⊆ jensen θ := fun x hx ↦ by
      obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      have hγθ : γ < θ := (hγα.trans (lt_add_one α)).trans_le (le_max_right θ₀ (α + 1))
      exact toZFSet_mem_jensen_iff.mpr (hγθ.trans_le (Ordinal.le_mul_right θ Ordinal.omega0_pos))
    let A : ZFSet.{u} := α.toZFSet ∪ ({X} : ZFSet.{u})
    have hAM : A ∈ L := hrc.union_mem (hord α) (hrc.singleton_mem hXL)
    have hAU : A ⊆ jensen θ := fun z hz ↦
      (mem_union.mp hz).elim (fun h ↦ hαθ h) (fun h ↦ mem_singleton.mp h ▸ hXθ)
    let U : ZFSet.{u} := jensen θ
    let R : ZFSet.{u} := sOrder (Ordinal.omega0 * θ)
    have hUM : U ∈ L := jensen_mem_of_isInnerModel hL θ
    have hRM : R ∈ L := sOrder_mem_of_isInnerModel hL _
    have hwoU : IsWellOrder U (fun x y : U ↦ pair x.val y.val ∈ R) := by
      change IsWellOrder (jensen θ)
        (fun x y : jensen θ ↦ pair x.val y.val ∈ sOrder (Ordinal.omega0 * θ))
      rw [← sStage_omega0_mul θ]; exact isWellOrder_sOrder (Ordinal.omega0 * θ)
    let H : ZFSet.{u} := skolemHull U R A
    have hHM : H ∈ L := skolemHull_mem_of_isInnerModel hL hUM hRM hAM
    have hHU : H ⊆ U := skolemHull_subset hAU
    obtain ⟨idα, hidαM, hidα, _⟩ := zfId_mem_isZFBijection hL (hord α)
    have hAinj : ∃ f ∈ L, IsZFInjection A α.toZFSet f :=
      exists_isZFInjection_union hLZ hω hα (hord α) (hrc.singleton_mem hXL)
        ⟨idα, hidαM, hidα.isZFInjection⟩
        (exists_isZFInjection_singleton hL (Ordinal.omega0_pos.trans_le hω) hXL)
    obtain ⟨fH, hfHM, hfH⟩ :=
      exists_isZFInjection_skolemHull hLZ hω hα hUM hRM hAM hAU hwoU hAinj
    obtain ⟨β, π, hmap, _, _, hsurj, _, _, hfix, hordIso, _⟩ :=
      exists_jensen_iso_of_elementary_subset hθpos hHU
        (fun {_} φ xs ↦ skolemHull_isElementary hAU hwoU φ xs)
    have hαH : α.toZFSet ⊆ H := fun z hz ↦ subset_skolemHull U R A (mem_union.mpr (Or.inl hz))
    have hXH : X ∈ H := subset_skolemHull U R A (mem_union.mpr (Or.inr (mem_singleton.mpr rfl)))
    have hXβ : X ∈ jensen β :=
      ((hfix α.toZFSet (isOrdinal_toZFSet α).isTransitive hαH).2 X hXH hXsub).1
    have hJβM : jensen β ∈ L := jensen_mem_of_isInnerModel hL β
    have hRβM : sOrder (Ordinal.omega0 * β) ∈ L := sOrder_mem_of_isInnerModel hL _
    have hwoβ : IsWellOrder (jensen β)
        (fun x y : jensen β ↦ pair x.val y.val ∈ sOrder (Ordinal.omega0 * β)) := by
      rw [← sStage_omega0_mul β]; exact isWellOrder_sOrder (Ordinal.omega0 * β)
    have hwoH : IsWellOrder H (fun x y : H ↦ pair x.val y.val ∈ R) :=
      @IsWellOrder.mk _ _ ⟨fun x y h1 h2 ↦ Subtype.ext <| Subtype.mk.inj <|
          hwoU.trichotomous ⟨x.val, hHU x.property⟩ ⟨y.val, hHU y.property⟩ h1 h2⟩
        (Subrelation.wf (r := InvImage (fun a b : U ↦ pair a.val b.val ∈ R)
            (fun z : H ↦ ⟨z.val, hHU z.property⟩))
          (fun h ↦ h) (InvImage.wf _ hwoU.wf))
    obtain ⟨ξ₁, f₁, hf₁M, hf₁⟩ :=
      PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hLZ hJβM hRβM hwoβ
    obtain ⟨ξ₂, f₂, hf₂M, hf₂⟩ :=
      PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hLZ hHM hRM hwoH
    let f₁' : ZFSet.{u} := (prod ξ₁.toZFSet H).sep (fun p ↦
      ∃ u ∈ ξ₁.toZFSet, ∃ x ∈ jensen β, pair u x ∈ f₁ ∧ p = pair u (π x))
    have hf₁'Iso : IsZFOrdRelIso f₁' ξ₁.toZFSet H R := by
      refine ⟨isOrdinal_toZFSet ξ₁, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun u hu ↦ ?_⟩, ?_, ?_⟩
      · obtain ⟨x, hux, huxU⟩ := hf₁.2.1.2 u hu
        have hxβ : x ∈ jensen β := (pair_mem_prod.mp (hf₁.2.1.1 hux)).2
        refine ⟨π x, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, hmap x hxβ⟩, u, hu, x, hxβ, hux, rfl⟩,
          fun y hy ↦ ?_⟩
        obtain ⟨_, u', _, x', _, hu'x', hEq⟩ := mem_sep.mp hy
        obtain ⟨rfl, rfl⟩ := pair_injective hEq
        rw [huxU x' hu'x']
      · intro y hyH
        obtain ⟨x, hxβ, rfl⟩ := hsurj y hyH
        obtain ⟨u, hu, hux⟩ := hf₁.2.2.1 x hxβ
        exact ⟨u, hu, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, hyH⟩, u, hu, x, hxβ, hux, rfl⟩⟩
      · intro u₁ hu₁ u₂ hu₂ y₁ _ y₂ _ h1 h2
        obtain ⟨_, u1', _, x₁, hx₁, hux₁, hEq1⟩ := mem_sep.mp h1
        obtain ⟨_, u2', _, x₂, hx₂, hux₂, hEq2⟩ := mem_sep.mp h2
        obtain ⟨rfl, rfl⟩ := pair_injective hEq1
        obtain ⟨rfl, rfl⟩ := pair_injective hEq2
        rw [← hordIso x₁ hx₁ x₂ hx₂]
        exact hf₁.2.2.2 u₁ hu₁ u₂ hu₂ x₁ hx₁ x₂ hx₂ hux₁ hux₂
    have hξEq : ξ₁ = ξ₂ := Ordinal.toZFSet_injective (hf₁'Iso.unique hf₂).1
    subst hξEq
    obtain ⟨f₁Inv, hf₁InvM, hf₁Inv, _⟩ :=
      zfInv_mem_isZFBijection hL (hord ξ₁) hJβM hf₁M hf₁.isZFBijection
    have hβsub : β.toZFSet ⊆ jensen β := fun x hx ↦ by
      obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact toZFSet_mem_jensen_iff.mpr (hγβ.trans_le (Ordinal.le_mul_right β Ordinal.omega0_pos))
    obtain ⟨g1, hg1M, hg1⟩ :=
      zfRestrict_mem_isZFInjection hL (hord β) (hord ξ₁) hf₁InvM hβsub hf₁Inv.isZFInjection
    obtain ⟨g2, hg2M, hg2, _⟩ := zfComp_mem_isZFInjection hL (hord β) (hord ξ₁) hHM
      hg1M hf₂M hg1 hf₂.isZFBijection.isZFInjection
    obtain ⟨g3, hg3M, hg3, _⟩ := zfComp_mem_isZFInjection hL (hord β) hHM (hord α)
      hg2M hfHM hg2 hfH
    have hβκ : β < κ := by
      by_contra hnot
      have hκβ : κ ≤ β := le_of_not_gt hnot
      have hsub : κ.toZFSet ⊆ β.toZFSet := fun x hx ↦ by
        obtain ⟨γ, hγκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγκ.trans_le hκβ)
      obtain ⟨gRes, hgResM, hgRes⟩ :=
        zfRestrict_mem_isZFInjection hL (hord κ) (hord α) hg3M hsub hg3
      exact not_exists_isZFInjection_of_isInnerModelCardinal hLZ hκC hακ ⟨gRes, hgResM, hgRes⟩
    exact (jensen_ssubset_of_lt hβκ).1 hXβ
  obtain ⟨e, heM, he⟩ := exists_ord_relIso_jensen_innerModelOrdSucc hLZ hω hα
  have hD0_Y : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ ∃ X ∈ xs 1, pair (xs 0) X ∈ xs 2) :=
    IsD0.bdEx 1 (isD0_pair_mem.relabel ![1, 0, 3])
  let Y : ZFSet.{u} := κ.toZFSet.sep (fun u ↦ ∃ X ∈ P, pair u X ∈ e)
  have hYM : Y ∈ L := hD0_Y.sep_mem_of_comprehension htr hcomp (hord κ) ![⟨P, hPM⟩, ⟨e, heM⟩]
  have hYsub : Y ⊆ κ.toZFSet := fun _ hu ↦ (mem_sep.mp hu).1
  have hD0_r : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ xs 1) := IsD0.of_mem 0 1
  let eY : ZFSet.{u} := (prod Y P).sep (fun p ↦ p ∈ e)
  have heYM : eY ∈ L := hD0_r.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hYM hPM) ![⟨e, heM⟩]
  have heYBij : IsZFBijection Y P eY := by
    refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun u hu ↦ ?_⟩,
      fun u₁ hu₁ u₂ hu₂ X h1 h2 ↦
        he.isZFBijection.2.1 u₁ (hYsub hu₁) u₂ (hYsub hu₂) X (mem_sep.mp h1).2 (mem_sep.mp h2).2,
      fun X hXP ↦ ?_⟩
    · obtain ⟨huκ, X, hXP, huX⟩ := mem_sep.mp hu
      exact ⟨X, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, hXP⟩, huX⟩,
        fun X' hX' ↦ (he.2.1.2 u huκ).unique (mem_sep.mp hX').2 huX⟩
    · obtain ⟨u, huκ, huX⟩ := he.2.2.1 X (hPsub hXP)
      have huY : u ∈ Y := mem_sep.mpr ⟨huκ, X, hXP, huX⟩
      exact ⟨u, huY, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨huY, hXP⟩, huX⟩⟩
  obtain ⟨τ, hτκ, hY, hhYM, hhY⟩ := exists_ord_relIso_eps hLZ hYM hYsub
  obtain ⟨h, hhM, hh⟩ := zfComp_mem_isZFBijection hL (hord τ) hYM hPM hhYM heYM
    hhY.isZFBijection heYBij
  have hτEq : τ = κ := by
    refine le_antisymm hτκ ?_
    by_contra hlt
    have hτlt : τ < κ := lt_of_not_ge hlt
    obtain ⟨j, hjM, hj⟩ := exists_isZFInjection_of_lt_innerModelOrdSucc hLZ hτlt
    obtain ⟨hInv, hhInvM, hhInv, _⟩ := zfInv_mem_isZFBijection hL (hord τ) hPM hhM hh
    obtain ⟨k, hkM, hk, _⟩ := zfComp_mem_isZFInjection hL hPM (hord τ) (hord α)
      hhInvM hjM hhInv.isZFInjection hj
    have hD0_D : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
        ∀ X ∈ xs 1, pair X (xs 0) ∈ xs 2 → xs 0 ∉ X) :=
      IsD0.bdAll 1 ((isD0_pair_mem.relabel ![0, 1, 3]).imp (IsD0.of_mem 1 0).not)
    let D : ZFSet.{u} := α.toZFSet.sep (fun a ↦ ∀ X ∈ P, pair X a ∈ k → a ∉ X)
    have hDM : D ∈ L := hD0_D.sep_mem_of_comprehension htr hcomp (hord α) ![⟨P, hPM⟩, ⟨k, hkM⟩]
    have hDP : D ∈ P := mem_sep.mpr ⟨mem_powerset.mpr fun _ ha ↦ (mem_sep.mp ha).1, hDM⟩
    obtain ⟨a, hDa, _⟩ := hk.1.2 D hDP
    have haα : a ∈ α.toZFSet := (pair_mem_prod.mp (hk.1.1 hDa)).2
    by_cases haD : a ∈ D
    · exact (mem_sep.mp haD).2 D hDP hDa haD
    · refine haD (mem_sep.mpr ⟨haα, fun X hXP hXa haX ↦ ?_⟩)
      have hXD : X = D := hk.2 X hXP D hDP a hXa hDa
      exact haD (hXD ▸ haX)
  subst hτEq
  obtain ⟨f, hfM, hf, _⟩ := zfInv_mem_isZFBijection hL (hord κ) hPM hhM hh
  exact ⟨f, hfM, hf⟩

end ZFSet

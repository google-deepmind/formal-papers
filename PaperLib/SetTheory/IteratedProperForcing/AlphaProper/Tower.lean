module

public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.HereditarySubmodel

/-!
# $\alpha$-Towers of Countable Elementary Submodels

This module develops Shelah's theory of $\alpha$-towers of countable elementary submodels of
$(H_\lambda, \in, \lhd^*)$ for countable ordinals $\alpha < \omega_1$ over `ZFSet.{u}` under
standard Lean axioms:

1. **Tower prefix sequences (`ZFSet.towerPrefix`)**:
   the ZFC function graph $\langle N_\zeta : \zeta \le \xi \rangle$ encoded via Kuratowski ordered
   pairs `ZFSet.pair ζ.toZFSet (N ζ)` over `Set.Iic ξ`, together with its membership API and
   hereditary cardinality bound `towerPrefix_mem_hereditarilyLt` inside $H_\lambda$ for regular
   $\lambda \ge \aleph_1$ and $\xi < \omega_1$.
2. **$\alpha$-towers (`ZFSet.IsAlphaTower`)**:
   sequences $N : \mathrm{Ord} \to \mathrm{ZFSet}$ whose initial segment up to $\alpha < \omega_1$
   consists of countable elementary substructures of $(H_\lambda, \in, \lhd^*)$ with
   $\alpha \in N_0$, $N_\zeta \in N_{\zeta+1}$, continuity
   $N_\delta = \bigcup_{\xi < \delta} N_\xi$ at limit ordinals $\delta \le \alpha$, and
   $\langle N_\zeta : \zeta \le \xi \rangle \in N_{\xi+1}$ for $\xi < \alpha$.
3. **Structural properties**:
   elementarity-driven subset inclusion from countable membership
   (`ZFSet.IsElemSubmodelIn.subset_of_mem_of_card_le_aleph0`), downward ordinal closure
   (`ZFSet.IsElemSubmodelIn.ord_mem_of_mem_of_lt_omega_one`), tower inclusion and strict membership
   (`ZFSet.IsAlphaTower.subset_of_le`, `ZFSet.IsAlphaTower.mem_of_lt`), strict monotonicity and
   limit continuity of ordinal heights `ordHeight (N ξ)`, projection to continuous $\in$-chains in
   `countableElemSubmodels` ($\mathcal{S}$), and initial-segment restriction
   (`IsAlphaTower.restrict`).
4. **Existence and negative witnesses**:
   a Tarski–Vaught directed-limit lemma (`ZFSet.isWOElemSubmodelIn_iUnion_of_isSuccLimit`),
   existence of $\alpha$-towers extending any countable subset $S \subseteq H_\lambda$
   (`ZFSet.exists_isAlphaTower`), and non-tower witnesses for constant sequences when
   $1 \le \alpha$.

## Main declarations

* `ZFSet.towerPrefix`, `ZFSet.towerPrefix_def`, `ZFSet.mem_towerPrefix_iff`,
  `ZFSet.pair_mem_towerPrefix_iff`, `ZFSet.towerPrefix_mem_hereditarilyLt`.
* `ZFSet.IsAlphaTower`, `ZFSet.isAlphaTower_iff`, `ZFSet.IsAlphaTower.isElemSubmodelIn`,
  `ZFSet.IsAlphaTower.mem_hereditarilyLt`.
* `ZFSet.IsElemSubmodelIn.subset_of_mem_of_card_le_aleph0`,
  `ZFSet.IsElemSubmodelIn.ord_mem_of_mem_of_lt_omega_one`, `ZFSet.ordHeight_mono`.
* `ZFSet.IsAlphaTower.subset_of_le`, `ZFSet.IsAlphaTower.mem_of_lt`,
  `ZFSet.IsAlphaTower.ordHeight_strictMono`, `ZFSet.IsAlphaTower.ordHeight_limit`,
  `ZFSet.IsAlphaTower.inter_mem_countableElemSubmodels`, `ZFSet.IsAlphaTower.inter_strictMem`,
  `ZFSet.IsAlphaTower.inter_limit_eq`, `ZFSet.IsAlphaTower.restrict`.
* `ZFSet.isWOElemSubmodelIn_iUnion_of_isSuccLimit`, `ZFSet.exists_isAlphaTower`,
  `ZFSet.not_isAlphaTower_const`, `ZFSet.exists_isAlphaTower_and_exists_const_not_isAlphaTower`.

## References

* Mohammad Golshani, Rouholah Hoseini Naveh, *Adding Abraham clubs and $\alpha$-properness*,
  arXiv:2409.09697 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

/-! ### Private countability and first-order formula helpers -/

section Helpers

private lemma countable_coe_of_card_le_aleph0 {X : ZFSet.{u}} (hX : X.card ≤ ℵ₀) :
    (X : Set ZFSet.{u}).Countable := by
  have hmk : #↥(X : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} X.card :=
    ZFSet.cardinalMk_coe_sort
  refine Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ?_)
  rw [hmk, ← Cardinal.lift_aleph0.{u + 1, u}]
  exact Cardinal.lift_le.mpr hX

private lemma card_le_aleph0_of_countable_coe {X : ZFSet.{u}}
    (hX : (X : Set ZFSet.{u}).Countable) : X.card ≤ ℵ₀ := by
  have hmk : #↥(X : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} X.card :=
    ZFSet.cardinalMk_coe_sort
  have : Countable ↥(X : Set ZFSet.{u}) := hX.to_subtype
  have hle : #↥(X : Set ZFSet.{u}) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr this
  rw [hmk, ← Cardinal.lift_aleph0.{u + 1, u}] at hle
  exact Cardinal.lift_le.mp hle

private lemma exists_fin_upper_bound {β : Type*} [LinearOrder β] [Nonempty β] :
    ∀ {n : ℕ} (f : Fin n → β), ∃ m : β, ∀ i : Fin n, f i ≤ m
  | 0, _ => let ⟨m₀⟩ := ‹Nonempty β›; ⟨m₀, fun i ↦ Fin.elim0 i⟩
  | n + 1, f => by
    obtain ⟨m, hm⟩ := exists_fin_upper_bound (f ∘ Fin.castSucc)
    exact ⟨max m (f (Fin.last n)), Fin.lastCases (le_max_right _ _) fun i ↦
      (hm i).trans (le_max_left _ _)⟩

private abbrev vRel {n : ℕ} (k : Fin n) : Language.setTheory.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr k)

private def fMem {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (vRel i) (vRel j)

private def fEq {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (vRel i).bdEqual (vRel j)

private lemma realize_fMem_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMem i j).Realize v xs ↔ (xs i).val ∈ (xs j).val := by
  simp only [fMem, BoundedFormula.realize_rel₂, vRel]
  rfl

private lemma realize_fEq_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEq i j).Realize v xs ↔ (xs i).val = (xs j).val := by
  simp only [fEq, vRel, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Subtype.ext_iff]

private def fIsUpair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) k.castSucc) ⇔
    (fEq (Fin.last n) i.castSucc ⊔ fEq (Fin.last n) j.castSucc))

private lemma realize_fIsUpair {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpair i j k).Realize v xs ↔ (xs k).val = {(xs i).val, (xs j).val} := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpair, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMem_H, realize_fEq_H, Fin.snoc_last, Fin.snoc_castSucc]
  have h1 := ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (H_ κ : Set ZFSet.{u}))
    (mem_toSubstructure_iff.mp (xs i).property) (mem_toSubstructure_iff.mp (xs j).property)
    (mem_toSubstructure_iff.mp (xs k).property)
  rw [← h1]
  exact ⟨fun h w hw ↦ h ⟨w, mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.val (mem_toSubstructure_iff.mp w.property)⟩

private def fIsPair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpair i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpair i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpair (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPair {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsPair i j k).Realize v xs ↔ (xs k).val = ZFSet.pair (xs i).val (xs j).val := by
  simp only [fIsPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpair,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hk⟩
    rw [hk, ha, hb, ZFSet.pair_eq_singleton]
    rfl
  · intro hk
    have hi : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
    have hj : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
    refine ⟨⟨{(xs i).val}, mem_toSubstructure_iff.mpr (singleton_mem_hereditarilyLt hκ hi)⟩,
      ⟨{(xs i).val, (xs j).val}, mem_toSubstructure_iff.mpr (upair_mem_hereditarilyLt hκ hi hj)⟩,
      ⟨?_, rfl⟩, ?_⟩
    · simp [ZFSet.pair_eq_singleton]
    · simp [hk, ZFSet.pair]

private def fIsFunc {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (∀' (fMem (Fin.last n) k.castSucc ⟹
    ∃' ∃' (fMem (Fin.last (n + 1)).castSucc i.castSucc.castSucc.castSucc ⊓
      fMem (Fin.last (n + 2)) j.castSucc.castSucc.castSucc ⊓
      fIsPair (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.last n).castSucc.castSucc))) ⊓
  (∀' (fMem (Fin.last n) i.castSucc ⟹
    ∃' (fMem (Fin.last (n + 1)) j.castSucc.castSucc ⊓
      (∃' (fIsPair (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)) ⊓
        fMem (Fin.last (n + 2)) k.castSucc.castSucc.castSucc)) ⊓
      ∀' ((∃' (fIsPair (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 2)).castSucc
            (Fin.last (n + 3)) ⊓
          fMem (Fin.last (n + 3)) k.castSucc.castSucc.castSucc.castSucc)) ⟹
        fEq (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))))

private lemma realize_fIsFunc {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsFunc i j k).Realize v xs ↔ IsFunc (xs i).val (xs j).val (xs k).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hiH : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
  have hjH : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
  have hkH : (xs k).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs k).property
  simp only [fIsFunc, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_fMem_H, realize_fEq_H,
    realize_fIsPair hκ, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · have hpH : p ∈ H_ κ := htr.mem_of_mem hkH hp
      obtain ⟨a, b, ⟨⟨ha, hb⟩, hpeq⟩⟩ := hsub ⟨p, mem_toSubstructure_iff.mpr hpH⟩ hp
      change p = pair a.val b.val at hpeq
      exact hpeq ▸ pair_mem_prod.mpr ⟨ha, hb⟩
    · have haH : a ∈ H_ κ := htr.mem_of_mem hiH ha
      obtain ⟨b, ⟨_, c, hceq, hc⟩, huniq⟩ := htot ⟨a, mem_toSubstructure_iff.mpr haH⟩ ha
      refine ⟨b.val, by dsimp only; rw [← hceq]; exact hc, fun b' hb' ↦ ?_⟩
      have hb'H : b' ∈ H_ κ :=
        htr.mem_of_mem (htr.mem_of_mem hkH hb') (mem_insert_of_mem _ (mem_singleton.mpr rfl)) |>
          fun h ↦ htr.mem_of_mem h (mem_insert_of_mem _ (mem_singleton.mpr rfl))
      have hpairH : pair a b' ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ haH hb'H
      exact huniq ⟨b', mem_toSubstructure_iff.mpr hb'H⟩
        ⟨⟨pair a b', mem_toSubstructure_iff.mpr hpairH⟩, rfl, hb'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hpeq⟩ := mem_prod.mp (hsub hp)
      exact ⟨⟨a, mem_toSubstructure_iff.mpr (htr.mem_of_mem hiH ha)⟩,
        ⟨b, mem_toSubstructure_iff.mpr (htr.mem_of_mem hjH hb)⟩, ⟨⟨ha, hb⟩, hpeq⟩⟩
    · obtain ⟨b, hpb, hbuniq⟩ := htot a.val ha
      have hb_mem := (pair_mem_prod.mp (hsub hpb)).2
      have hbH : b ∈ H_ κ := htr.mem_of_mem hjH hb_mem
      have haH : a.val ∈ H_ κ := mem_toSubstructure_iff.mp a.property
      have hpairH : pair a.val b ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ haH hbH
      refine ⟨⟨b, mem_toSubstructure_iff.mpr hbH⟩,
        ⟨hb_mem, ⟨pair a.val b, mem_toSubstructure_iff.mpr hpairH⟩, rfl, hpb⟩,
        fun b' ⟨c, hceq, hcmem⟩ ↦ hbuniq b'.val (by dsimp only; rw [← hceq]; exact hcmem)⟩

private def fIsSurj {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsFunc i j k ⊓
    ∀' (fMem (Fin.last n) j.castSucc ⟹
      ∃' (fMem (Fin.last (n + 1)) i.castSucc.castSucc ⊓
        ∃' (fIsPair (Fin.last (n + 1)).castSucc (Fin.last n).castSucc.castSucc
            (Fin.last (n + 2)) ⊓
          fMem (Fin.last (n + 2)) k.castSucc.castSucc.castSucc)))

private lemma realize_fIsSurj {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsSurj i j k).Realize v xs ↔
      IsFunc (xs i).val (xs j).val (xs k).val ∧
        ∀ b ∈ (xs j).val, ∃ a ∈ (xs i).val, pair a b ∈ (xs k).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hiH : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
  have hjH : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
  simp only [fIsSurj, BoundedFormula.realize_inf, realize_fIsFunc hκ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_fMem_H, realize_fIsPair hκ, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr Iff.rfl ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · have hbH : b ∈ H_ κ := htr.mem_of_mem hjH hb
    obtain ⟨a, ha, p, hpeq, hpk⟩ := h ⟨b, mem_toSubstructure_iff.mpr hbH⟩ hb
    dsimp only at hpeq
    exact ⟨a.val, ha, hpeq ▸ hpk⟩
  · obtain ⟨a, ha, hpk⟩ := h b.val hb
    have haH : a ∈ H_ κ := htr.mem_of_mem hiH ha
    have hpH : pair a b.val ∈ H_ κ :=
      kuratowskiPair_mem_hereditarilyLt hκ haH (mem_toSubstructure_iff.mp b.property)
    exact ⟨⟨a, mem_toSubstructure_iff.mpr haH⟩, ha, ⟨pair a b.val, mem_toSubstructure_iff.mpr hpH⟩,
      rfl, hpk⟩

end Helpers

/-! ### Tower prefix sequences -/

section TowerPrefix

/-- The ZFC set encoding the initial segment $\langle N_\zeta : \zeta \le \xi \rangle$ as the
set of Kuratowski pairs `ZFSet.pair ζ.toZFSet (N ζ)` for `ζ ≤ ξ`. -/
noncomputable def towerPrefix (N : Ordinal.{u} → ZFSet.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun ζ : Set.Iic ξ ↦ ZFSet.pair ζ.val.toZFSet (N ζ.val)

/-- Definitional unfolding of `ZFSet.towerPrefix`. -/
theorem towerPrefix_def (N : Ordinal.{u} → ZFSet.{u}) (ξ : Ordinal.{u}) :
    towerPrefix N ξ = ZFSet.range fun ζ : Set.Iic ξ ↦ ZFSet.pair ζ.val.toZFSet (N ζ.val) :=
  rfl

/-- Membership characterization for `ZFSet.towerPrefix N ξ`. -/
@[simp, grind =]
theorem mem_towerPrefix_iff {N : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ towerPrefix N ξ ↔ ∃ ζ ≤ ξ, ZFSet.pair ζ.toZFSet (N ζ) = z := by
  rw [towerPrefix_def, mem_range]
  exact ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ.val, ζ.property, hζ⟩, fun ⟨ζ, hζ, hz⟩ ↦ ⟨⟨ζ, hζ⟩, hz⟩⟩

/-- Membership of a Kuratowski pair `(α.toZFSet, x)` in `ZFSet.towerPrefix N ξ`. -/
theorem pair_mem_towerPrefix_iff {N : Ordinal.{u} → ZFSet.{u}} {ξ α : Ordinal.{u}}
    {x : ZFSet.{u}} :
    ZFSet.pair α.toZFSet x ∈ towerPrefix N ξ ↔ α ≤ ξ ∧ x = N α := by
  rw [mem_towerPrefix_iff]
  constructor
  · rintro ⟨ζ, hζ, hpair⟩
    obtain ⟨hα, hx⟩ := pair_injective hpair
    obtain rfl : ζ = α := Ordinal.toZFSet_injective hα
    exact ⟨hζ, hx.symm⟩
  · rintro ⟨hα, rfl⟩
    exact ⟨α, hα, rfl⟩

/-- When `lam` is regular with `ℵ₁ ≤ lam`, `ξ < ω₁`, and `N ζ ∈ H_ lam` for all `ζ ≤ ξ`, the
initial prefix `towerPrefix N ξ` belongs to `H_ lam`. -/
theorem towerPrefix_mem_hereditarilyLt {lam : Cardinal.{u}} (hlam_reg : lam.IsRegular)
    (hlam1 : Cardinal.aleph 1 ≤ lam) {N : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}}
    (hξ : ξ < (Cardinal.aleph 1).ord) (hN : ∀ ζ ≤ ξ, N ζ ∈ H_ lam) :
    towerPrefix N ξ ∈ H_ lam := by
  refine mem_hereditarilyLt_of_subset_hereditarilyLt_of_card_lt hlam_reg ?_ ?_
  · intro z hz
    obtain ⟨ζ, hζ, rfl⟩ := mem_towerPrefix_iff.mp hz
    have hζH : ζ.toZFSet ∈ H_ lam := by
      rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
      exact (Cardinal.lt_ord.mp (hζ.trans_lt hξ)).trans_le hlam1
    exact kuratowskiPair_mem_hereditarilyLt hlam_reg.aleph0_le hζH (hN ζ hζ)
  · have hξ1 : ξ + 1 < Ordinal.omega 1 := by
      rw [← Cardinal.ord_aleph]
      exact (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt hξ
    have hIic_cnt : (Set.Iic ξ).Countable :=
      (Cardinal.countable_Iio_of_lt_omega_one hξ1).mono fun _ h ↦
        Set.mem_Iio.mpr (Order.lt_add_one_iff.mpr h)
    have : Countable (Set.Iic ξ) := hIic_cnt.to_subtype
    have hcnt : ((towerPrefix N ξ : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
      rw [towerPrefix_def, coe_range]
      exact Set.countable_range _
    exact (card_le_aleph0_of_countable_coe hcnt).trans_lt
      (Cardinal.aleph0_lt_aleph_one.trans_le hlam1)

end TowerPrefix

/-! ### $\alpha$-towers of countable elementary submodels -/

section AlphaTowerDef

/-- An `α`-tower over `(H_ lam, ∈, wo)`: a sequence `N : Ordinal → ZFSet` whose initial segment
`{N ξ | ξ ≤ α}` (for countable `α < (Cardinal.aleph 1).ord` and regular `lam`) consists of
countable elementary substructures of `(H_ lam, ∈, wo)` satisfying `α.toZFSet ∈ N 0`, successor
membership `N ζ ∈ N (ζ + 1)`, limit continuity `N δ = ⋃ ξ : Set.Iio δ, N ξ.1`, and initial-prefix
membership `towerPrefix N ξ ∈ N (ξ + 1)`. -/
structure IsAlphaTower (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop)
    (α : Ordinal.{u}) (N : Ordinal.{u} → ZFSet.{u}) : Prop where
  /-- `lam` is a regular cardinal. -/
  reg : lam.IsRegular
  /-- The length `α` is a countable ordinal below `(Cardinal.aleph 1).ord`. -/
  lt_omega_one : α < (Cardinal.aleph 1).ord
  /-- Every model `N ξ` (`ξ ≤ α`) is countable. -/
  countable : ∀ ξ ≤ α, (N ξ).card ≤ ℵ₀
  /-- Every model `N ξ` (`ξ ≤ α`) is an elementary substructure of `(H_ lam, ∈, wo)`. -/
  elem : ∀ ξ ≤ α, IsWOElemSubmodelIn lam wo (N ξ)
  /-- The ordinal `α` belongs to the initial model `N 0`. -/
  alpha_mem : α.toZFSet ∈ N 0
  /-- Successor membership: `N ζ ∈ N (ζ + 1)` for every `ζ < α`. -/
  succ_mem : ∀ ζ < α, N ζ ∈ N (ζ + 1)
  /-- Continuity at limits: `N δ = ⋃ ξ : Set.Iio δ, N ξ.1` for every limit `δ ≤ α`. -/
  limit_eq : ∀ δ ≤ α, Order.IsSuccLimit δ → N δ = ⋃ ξ : Set.Iio δ, N ξ.val
  /-- Initial-prefix membership: `towerPrefix N ξ ∈ N (ξ + 1)` for every `ξ < α`. -/
  prefix_mem : ∀ ξ < α, towerPrefix N ξ ∈ N (ξ + 1)

/-- Characterization of `ZFSet.IsAlphaTower` as a conjunction of its defining properties. -/
theorem isAlphaTower_iff {lam : Cardinal.{u}} {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} :
    IsAlphaTower lam wo α N ↔
      lam.IsRegular ∧
      α < (Cardinal.aleph 1).ord ∧
      (∀ ξ ≤ α, (N ξ).card ≤ ℵ₀) ∧
      (∀ ξ ≤ α, IsWOElemSubmodelIn lam wo (N ξ)) ∧
      α.toZFSet ∈ N 0 ∧
      (∀ ζ < α, N ζ ∈ N (ζ + 1)) ∧
      (∀ δ ≤ α, Order.IsSuccLimit δ → N δ = ⋃ ξ : Set.Iio δ, N ξ.val) ∧
      (∀ ξ < α, towerPrefix N ξ ∈ N (ξ + 1)) :=
  ⟨fun h ↦ ⟨h.reg, h.lt_omega_one, h.countable, h.elem, h.alpha_mem,
      h.succ_mem, h.limit_eq, h.prefix_mem⟩,
    fun ⟨hreg, hlt, hcnt, helem, h0, hsucc, hlim, hpref⟩ ↦
      ⟨hreg, hlt, hcnt, helem, h0, hsucc, hlim, hpref⟩⟩

/-- Every stage `N ξ` (`ξ ≤ α`) of an `α`-tower is a `Language.setTheory`-elementary
substructure of `(H_ lam, ∈)`. -/
theorem IsAlphaTower.isElemSubmodelIn {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {ξ : Ordinal.{u}} (hξ : ξ ≤ α) :
    IsElemSubmodelIn lam (N ξ) :=
  (hN.elem ξ hξ).isElemSubmodelIn

/-- When `ℵ₁ ≤ lam`, every stage `N ξ` (`ξ ≤ α`) of an `α`-tower belongs to `H_ lam`. -/
theorem IsAlphaTower.mem_hereditarilyLt {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : IsAlphaTower lam wo α N)
    {ξ : Ordinal.{u}} (hξ : ξ ≤ α) :
    N ξ ∈ H_ lam :=
  (hN.isElemSubmodelIn hξ).mem_hereditarilyLt hN.reg hlam (hN.countable ξ hξ)

end AlphaTowerDef

/-! ### Structural properties of $\alpha$-towers -/

section StructuralProperties

/-- If `ℵ₁ ≤ lam`, `N₁` is countable, `N₂ ≺ H_ lam`, and `N₁ ∈ N₂`, then `N₁ ⊆ N₂`. -/
theorem IsElemSubmodelIn.subset_of_mem_of_card_le_aleph0 {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {N₁ N₂ : ZFSet.{u}}
    (hN₁_cnt : N₁.card ≤ ℵ₀) (hN₂ : IsElemSubmodelIn lam N₂) (hmem : N₁ ∈ N₂) :
    N₁ ⊆ N₂ := by
  classical
  intro y hy
  have h1 : Cardinal.aleph0 < lam := Cardinal.aleph0_lt_aleph_one.trans_le hlam
  have hωN₂ : Ordinal.omega0.toZFSet ∈ N₂ := hN₂.omega_mem h1
  have hωH : Ordinal.omega0.toZFSet ∈ H_ lam := hN₂.1 hωN₂
  have hN₁H : N₁ ∈ H_ lam := hN₂.1 hmem
  have hyH : y ∈ H_ lam := (isTransitive_hereditarilyLt lam).mem_trans hy hN₁H
  have hN₁_cnt' : (N₁ : Set ZFSet.{u}).Countable := countable_coe_of_card_le_aleph0 hN₁_cnt
  obtain ⟨g, hg⟩ := hN₁_cnt'.exists_eq_range ⟨y, hy⟩
  let f : ZFSet.{u} :=
    ZFSet.range fun n : ULift.{u} ℕ ↦ ZFSet.pair (n.down : Ordinal.{u}).toZFSet (g n.down)
  have hf_sub : f ⊆ Ordinal.omega0.toZFSet.prod N₁ := by
    intro z hz
    obtain ⟨⟨n⟩, rfl⟩ := mem_range.mp hz
    refine pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ?_⟩
    change g n ∈ (N₁ : Set ZFSet.{u})
    rw [hg]
    exact Set.mem_range_self n
  have hfH : f ∈ H_ lam :=
    mem_hereditarilyLt_of_subset hf_sub (prod_mem_hereditarilyLt h1.le hωH hN₁H)
  have hf_surj : IsFunc Ordinal.omega0.toZFSet N₁ f ∧
      ∀ b ∈ N₁, ∃ a ∈ Ordinal.omega0.toZFSet, pair a b ∈ f := by
    refine ⟨⟨hf_sub, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      refine ⟨g n, mem_range.mpr ⟨⟨n⟩, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨⟨m⟩, hm⟩ := mem_range.mp hw
      obtain ⟨hmn, hwg⟩ := pair_injective hm
      have hmeq : m = n := Nat.cast_injective (Ordinal.toZFSet_injective hmn)
      subst hmeq
      exact hwg.symm
    · have hb_range : b ∈ Set.range g := hg ▸ hb
      obtain ⟨n, hn⟩ := hb_range
      exact ⟨(n : Ordinal.{u}).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n),
        mem_range.mpr ⟨⟨n⟩, by simp [hn]⟩⟩
  let E : Language.setTheory.ElementarySubstructure ↥((H_ lam).toSubstructure) :=
    ⟨hereditarilySubstructure lam N₂, hN₂.2⟩
  let xsE : Fin 2 → E :=
    ![⟨⟨Ordinal.omega0.toZFSet, mem_toSubstructure_iff.mpr hωH⟩, hωN₂⟩,
      ⟨⟨N₁, mem_toSubstructure_iff.mpr hN₁H⟩, hmem⟩]
  let ψ : Language.setTheory.BoundedFormula Empty (2 + 1) := fIsSurj 0 1 2
  have hreal : ψ.Realize Empty.elim
      (Fin.snoc (E.subtype ∘ xsE) ⟨f, mem_toSubstructure_iff.mpr hfH⟩) := by
    rw [realize_fIsSurj h1.le]
    simpa [xsE, E, Fin.snoc] using hf_surj
  have hexE : ψ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xsE) :=
    BoundedFormula.realize_ex.mpr ⟨⟨f, mem_toSubstructure_iff.mpr hfH⟩, by
      rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
      exact hreal⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula ψ.ex Empty.elim xsE).mp hexE)
  have hc' := (E.subtype.map_boundedFormula ψ Empty.elim (Fin.snoc xsE c)).mpr hc
  rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim,
    realize_fIsSurj h1.le] at hc'
  obtain ⟨hfunc', hsurj'⟩ := hc'
  obtain ⟨a, haω, hap⟩ := hsurj' y hy
  have haN₂ : a ∈ N₂ := hN₂.omega_subset h1.le haω
  have hcN₂ : c.val.val ∈ N₂ := c.property
  let φy : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∃' (fIsPair 0 2 3 ⊓ fMem 3 1)
  refine hN₂.mem_of_unique_formula φy ![a, c.val.val]
    (Fin.cases haN₂ (Fin.cases hcN₂ fun i ↦ i.elim0)) hyH ?_ ?_
  · simp only [φy, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMem_H]
    refine ⟨⟨pair a y, mem_toSubstructure_iff.mpr
      (kuratowskiPair_mem_hereditarilyLt h1.le (hN₂.1 haN₂) hyH)⟩, ?_, hap⟩
    rw [realize_fIsPair h1.le]
    simp [Fin.snoc]
  · intro y' hy'
    simp only [φy, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMem_H] at hy'
    obtain ⟨p, hpeq, hp⟩ := hy'
    rw [realize_fIsPair h1.le] at hpeq
    simp only [Fin.snoc] at hpeq hp
    exact Subtype.ext ((hfunc'.2 a haω).unique (hpeq ▸ hp) hap)

/-- If `ℵ₁ ≤ lam`, `N₀ ≺ H_ lam`, `α < ω₁`, and `α.toZFSet ∈ N₀`, then `β.toZFSet ∈ N₀` for
every `β ≤ α`. -/
theorem IsElemSubmodelIn.ord_mem_of_mem_of_lt_omega_one {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {N₀ : ZFSet.{u}} (hN₀ : IsElemSubmodelIn lam N₀)
    {α : Ordinal.{u}} (hα : α < (Cardinal.aleph 1).ord) (hα_mem : α.toZFSet ∈ N₀) :
    ∀ β ≤ α, β.toZFSet ∈ N₀ := by
  intro β hβ
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact hα_mem
  · have hα_cnt : α.toZFSet.card ≤ ℵ₀ := by
      rw [Ordinal.card_toZFSet]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα)
    exact hN₀.subset_of_mem_of_card_le_aleph0 hlam hα_cnt hα_mem
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-- Monotonicity of `ZFSet.ordHeight` with respect to subset inclusion. -/
theorem ordHeight_mono {A B : ZFSet.{u}} (hAB : A ⊆ B) : ordHeight A ≤ ordHeight B := by
  rw [ordHeight_def, ordHeight_def]
  let SA : Set Ordinal.{u} := {α : Ordinal.{u} | α < (Cardinal.aleph 1).ord ∧ α.toZFSet ∈ A}
  change sSup SA ≤ _
  by_cases hne : SA.Nonempty
  · exact csSup_le_csSup ⟨(Cardinal.aleph 1).ord, fun _ h ↦ h.1.le⟩ hne
      fun α hα ↦ ⟨hα.1, hAB hα.2⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact bot_le

/-- Monotonicity of an `α`-tower: if `ℵ₁ ≤ lam` and `ξ ≤ η ≤ α`, then `N ξ ⊆ N η`. -/
theorem IsAlphaTower.subset_of_le {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {ξ η : Ordinal.{u}} (hξη : ξ ≤ η) (hη : η ≤ α) :
    N ξ ⊆ N η := by
  induction η using WellFoundedLT.induction generalizing ξ with
  | ind η ih =>
    rcases eq_or_lt_of_le hξη with rfl | hlt
    · exact fun _ hx ↦ hx
    · rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨γ, rfl⟩ | hlim
      · exact (not_lt_zero hlt).elim
      · have hξγ : ξ ≤ γ := Order.lt_add_one_iff.mp hlt
        have hγlt : γ < γ + 1 := Order.lt_add_one_iff.mpr le_rfl
        have hγα : γ ≤ α := hγlt.le.trans hη
        have hsub1 : N ξ ⊆ N γ := ih γ hγlt hξγ hγα
        have hsub2 : N γ ⊆ N (γ + 1) :=
          (hN.isElemSubmodelIn hη).subset_of_mem_of_card_le_aleph0 hlam
            (hN.countable γ hγα) (hN.succ_mem γ (hγlt.trans_le hη))
        exact hsub1.trans hsub2
      · rw [hN.limit_eq η hη hlim]
        exact subset_iUnion (fun ζ : Set.Iio η ↦ N ζ.val) ⟨ξ, hlt⟩

/-- Strict membership monotonicity of an `α`-tower: if `ℵ₁ ≤ lam` and `ξ < η ≤ α`, then
`N ξ ∈ N η`. -/
theorem IsAlphaTower.mem_of_lt {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {ξ η : Ordinal.{u}} (hξη : ξ < η) (hη : η ≤ α) :
    N ξ ∈ N η :=
  hN.subset_of_le hlam (Order.succ_le_of_lt hξη) hη (hN.succ_mem ξ (hξη.trans_le hη))

/-- Strict monotonicity of ordinal heights along an `α`-tower: if `ℵ₁ ≤ lam` and `ξ < η ≤ α`,
then `ordHeight (N ξ) < ordHeight (N η)`. -/
theorem IsAlphaTower.ordHeight_strictMono {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : IsAlphaTower lam wo α N)
    {ξ η : Ordinal.{u}} (hξη : ξ < η) (hη : η ≤ α) :
    ordHeight (N ξ) < ordHeight (N η) :=
  (ordHeight_toZFSet_mem_of_isElemSubmodelIn hlam (hN.isElemSubmodelIn (hξη.le.trans hη))
    (hN.countable ξ (hξη.le.trans hη)) (hN.isElemSubmodelIn hη) (hN.countable η hη)
    (hN.mem_of_lt hlam hξη hη)).2

/-- Continuity of ordinal heights at limit stages of an `α`-tower: for any limit ordinal `δ ≤ α`,
`ordHeight (N δ) = ⨆ ξ : Set.Iio δ, ordHeight (N ξ.1)`. -/
theorem IsAlphaTower.ordHeight_limit {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {δ : Ordinal.{u}} (hδ : δ ≤ α)
    (hlim : Order.IsSuccLimit δ) :
    ordHeight (N δ) = ⨆ ξ : Set.Iio δ, ordHeight (N ξ.val) := by
  refine le_antisymm ?_ (ciSup_le' fun ξ ↦ ordHeight_mono ?_)
  · rw [ordHeight_def]
    let S : Set Ordinal.{u} :=
      {γ : Ordinal.{u} | γ < (Cardinal.aleph 1).ord ∧ γ.toZFSet ∈ N δ}
    change sSup S ≤ _
    by_cases hne : S.Nonempty
    · refine csSup_le hne fun γ ⟨hγ1, hγmem⟩ ↦ ?_
      rw [hN.limit_eq δ hδ hlim, mem_iUnion] at hγmem
      obtain ⟨ξ, hξmem⟩ := hγmem
      have hγ_le : γ ≤ ordHeight (N ξ.val) :=
        le_csSup ⟨(Cardinal.aleph 1).ord, fun _ h ↦ h.1.le⟩ ⟨hγ1, hξmem⟩
      exact hγ_le.trans (le_ciSup Ordinal.bddAbove_of_small ξ)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
      exact bot_le
  · rw [hN.limit_eq δ hδ hlim]
    exact subset_iUnion (fun ζ : Set.Iio δ ↦ N ζ.val) ξ

/-- Projecting any stage `N ξ` (`ξ ≤ α`) of an `α`-tower to `H_ ℵ₁` yields an element of
`countableElemSubmodels`. -/
theorem IsAlphaTower.inter_mem_countableElemSubmodels {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : IsAlphaTower lam wo α N)
    {ξ : Ordinal.{u}} (hξ : ξ ≤ α) :
    N ξ ∩ H_ (Cardinal.aleph 1) ∈ countableElemSubmodels :=
  ⟨(card_mono fun _ hz ↦ (mem_inter.mp hz).1).trans (hN.countable ξ hξ),
    (hN.isElemSubmodelIn hξ).hereditarilyLt_aleph_one_inter hlam⟩

/-- The projected `H_ ℵ₁`-traces of an `α`-tower form a strictly `∈`-increasing sequence: if
`ℵ₁ ≤ lam` and `ξ < η ≤ α`, then `N ξ ∩ H_ ℵ₁ ∈ N η ∩ H_ ℵ₁`. -/
theorem IsAlphaTower.inter_strictMem {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : IsAlphaTower lam wo α N)
    {ξ η : Ordinal.{u}} (hξη : ξ < η) (hη : η ≤ α) :
    N ξ ∩ H_ (Cardinal.aleph 1) ∈ N η ∩ H_ (Cardinal.aleph 1) :=
  (hN.isElemSubmodelIn hη).inter_hereditarilyLt_aleph_one_mem_of_mem hlam
    (hN.countable ξ (hξη.le.trans hη)) (hN.mem_of_lt hlam hξη hη)

/-- Continuity of the projected `H_ ℵ₁`-traces at limit stages `δ ≤ α`. -/
theorem IsAlphaTower.inter_limit_eq {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {δ : Ordinal.{u}} (hδ : δ ≤ α)
    (hlim : Order.IsSuccLimit δ) :
    N δ ∩ H_ (Cardinal.aleph 1) = ⋃ ξ : Set.Iio δ, N ξ.val ∩ H_ (Cardinal.aleph 1) := by
  ext z
  rw [hN.limit_eq δ hδ hlim, mem_inter, mem_iUnion, mem_iUnion]
  exact ⟨fun ⟨⟨ξ, hξ⟩, hz⟩ ↦ ⟨ξ, mem_inter.mpr ⟨hξ, hz⟩⟩,
    fun ⟨ξ, hz⟩ ↦ let ⟨h1, h2⟩ := mem_inter.mp hz; ⟨⟨ξ, h1⟩, h2⟩⟩

/-- Restricting an `α`-tower to any initial segment `β ≤ α` yields a `β`-tower when `ℵ₁ ≤ lam`. -/
theorem IsAlphaTower.restrict {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {β : Ordinal.{u}} (hβ : β ≤ α) :
    IsAlphaTower lam wo β N where
  reg := hN.reg
  lt_omega_one := hβ.trans_lt hN.lt_omega_one
  countable ξ hξ := hN.countable ξ (hξ.trans hβ)
  elem ξ hξ := hN.elem ξ (hξ.trans hβ)
  alpha_mem := (hN.isElemSubmodelIn (zero_le (a := α))).ord_mem_of_mem_of_lt_omega_one hlam
    hN.lt_omega_one hN.alpha_mem β hβ
  succ_mem ζ hζ := hN.succ_mem ζ (hζ.trans_le hβ)
  limit_eq δ hδ hlim := hN.limit_eq δ (hδ.trans hβ) hlim
  prefix_mem ξ hξ := hN.prefix_mem ξ (hξ.trans_le hβ)

end StructuralProperties

/-! ### Existence of $\alpha$-towers and negative witnesses -/

section ExistenceAndNegativeWitness

/-- Tarski–Vaught directed-union lemma: the union `⋃ ξ : Set.Iio δ, M ξ.1` of a `⊆`-increasing
chain of elementary substructures of `(H_ lam, ∈, wo)` indexed by a limit ordinal `δ` is an
elementary substructure of `(H_ lam, ∈, wo)`. -/
theorem isWOElemSubmodelIn_iUnion_of_isSuccLimit {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {δ : Ordinal.{u}} (hlim : Order.IsSuccLimit δ)
    {M : Ordinal.{u} → ZFSet.{u}}
    (hM_elem : ∀ ξ < δ, IsWOElemSubmodelIn lam wo (M ξ))
    (hM_mono : ∀ ⦃ξ η : Ordinal.{u}⦄, ξ ≤ η → η < δ → M ξ ⊆ M η) :
    IsWOElemSubmodelIn lam wo (⋃ ξ : Set.Iio δ, M ξ.val) := by
  refine ⟨fun z hz ↦ ?_, Substructure.isElementary_of_exists _ fun n φ x a hφ ↦ ?_⟩
  · obtain ⟨ξ, hξ⟩ := mem_iUnion.mp hz
    exact (hM_elem ξ.val ξ.property).1 hξ
  · have hne : Nonempty (Set.Iio δ) := ⟨⟨0, hlim.bot_lt⟩⟩
    have hex : ∀ i : Fin n, ∃ ξ : Set.Iio δ, (x i).val.val ∈ M ξ.val := fun i ↦
      mem_iUnion.mp (x i).property
    choose ξ hξ using hex
    obtain ⟨ξ_max, hξ_max⟩ := exists_fin_upper_bound ξ
    let E : Language.setTheoryWO.ElementarySubstructure (HCarrier lam wo) :=
      ⟨HCarrier.substructure lam wo (M ξ_max.val), (hM_elem ξ_max.val ξ_max.property).2⟩
    let xE : Fin n → E := fun i ↦
      ⟨(x i).val, hM_mono (hξ_max i) ξ_max.property (hξ i)⟩
    have hx_eq : E.subtype ∘ xE = Subtype.val ∘ x := rfl
    have hexE : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
      BoundedFormula.realize_ex.mpr ⟨a, by
        rw [Subsingleton.elim (E.subtype ∘ Empty.elim) (default : Empty → HCarrier lam wo), hx_eq]
        exact hφ⟩
    obtain ⟨c, hc⟩ :=
      BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexE)
    have hc' := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
    rw [Fin.comp_snoc, hx_eq,
      Subsingleton.elim (E.subtype ∘ Empty.elim) (default : Empty → HCarrier lam wo)] at hc'
    exact ⟨⟨c.val, mem_iUnion.mpr ⟨ξ_max, c.property⟩⟩, hc'⟩

/-- Existence of `α`-towers: for any regular `lam ≥ ℵ₁`, any relation `wo` on `H_ lam`, any
countable ordinal `α < ω₁`, and any countable subset `S ⊆ H_ lam`, there exists an `α`-tower `N`
over `(H_ lam, ∈, wo)` with `S ⊆ N 0`. -/
theorem exists_isAlphaTower {lam : Cardinal.{u}} (hlam_reg : lam.IsRegular)
    (hlam1 : Cardinal.aleph 1 ≤ lam) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop)
    {α : Ordinal.{u}} (hα : α < (Cardinal.aleph 1).ord) {S : Set ZFSet.{u}}
    (hS_cnt : S.Countable) (hS_sub : S ⊆ H_ lam) :
    ∃ N : Ordinal.{u} → ZFSet.{u}, IsAlphaTower lam wo α N ∧ S ⊆ N 0 := by
  classical
  have hlam_pos : 0 < lam := Cardinal.aleph0_pos.trans (Cardinal.aleph0_lt_aleph_one.trans_le hlam1)
  have hαH : α.toZFSet ∈ H_ lam := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact (Cardinal.lt_ord.mp hα).trans_le hlam1
  let S₀ : Set ZFSet.{u} := insert α.toZFSet S
  have h0_spec := exists_isWOElemSubmodelIn_of_countable hlam_pos wo (hS_cnt.insert α.toZFSet)
    (Set.insert_subset_iff.mpr ⟨hαH, hS_sub⟩)
  let N₀ : ZFSet.{u} := Classical.choose h0_spec
  have hN₀ : S₀ ⊆ N₀ ∧ N₀.card ≤ ℵ₀ ∧ IsWOElemSubmodelIn lam wo N₀ :=
    Classical.choose_spec h0_spec
  let stepSucc : Ordinal.{u} → (Ordinal.{u} → ZFSet.{u}) → ZFSet.{u} := fun γ g ↦
    if h : g γ ∈ H_ lam ∧ towerPrefix g γ ∈ H_ lam then
      Classical.choose (exists_isWOElemSubmodelIn_of_countable hlam_pos wo
        (S := {g γ, towerPrefix g γ}) (Set.to_countable _)
        (by rintro z (rfl | rfl) <;> [exact h.1; exact h.2]))
    else ∅
  let F : ∀ η : Ordinal.{u}, (∀ ζ < η, ZFSet.{u}) → ZFSet.{u} := fun η f ↦
    if η = 0 then N₀
    else if Order.IsSuccLimit η then ⋃ ξ : Set.Iio η, f ξ.val (Set.mem_Iio.mp ξ.property)
    else stepSucc (Ordinal.pred η) (fun ζ ↦ if hζ : ζ < η then f ζ hζ else ∅)
  let N : Ordinal.{u} → ZFSet.{u} := WellFoundedLT.fix F
  have hN_zero : N 0 = N₀ := by
    change WellFoundedLT.fix F 0 = N₀
    rw [WellFoundedLT.fix_eq]
    simp [F]
  have hN_succ : ∀ γ : Ordinal.{u},
      N (γ + 1) = stepSucc γ (fun ζ ↦ if ζ < γ + 1 then N ζ else ∅) := by
    intro γ
    change WellFoundedLT.fix F (γ + 1) = _
    rw [WellFoundedLT.fix_eq]
    have hne0 : γ + 1 ≠ 0 := (zero_le.trans_lt (Order.lt_add_one_iff.mpr le_rfl)).ne'
    have hnlim : ¬ Order.IsSuccLimit (γ + 1) := Order.not_isSuccLimit_succ γ
    have hpred : Ordinal.pred (γ + 1) = γ := Ordinal.pred_add_one γ
    dsimp only [F]
    simp only [hne0, hnlim, hpred, ↓reduceIte]
    rfl
  have hN_limit : ∀ δ : Ordinal.{u}, Order.IsSuccLimit δ → N δ = ⋃ ξ : Set.Iio δ, N ξ.val := by
    intro δ hlim
    change WellFoundedLT.fix F δ = _
    rw [WellFoundedLT.fix_eq]
    dsimp only [F]
    have hne0 : δ ≠ 0 := fun h ↦ Ordinal.not_isSuccLimit_zero (h ▸ hlim)
    split_ifs with h0
    · exact absurd h0 hne0
    · rfl
  have h_step : ∀ γ : Ordinal.{u}, N γ ∈ H_ lam → towerPrefix N γ ∈ H_ lam →
      (N (γ + 1)).card ≤ ℵ₀ ∧ IsWOElemSubmodelIn lam wo (N (γ + 1)) ∧
        N γ ∈ N (γ + 1) ∧ towerPrefix N γ ∈ N (γ + 1) := by
    intro γ hγ_mem hpref_mem
    let g : Ordinal.{u} → ZFSet.{u} := fun ζ ↦ if ζ < γ + 1 then N ζ else ∅
    have hgγ : g γ = N γ := by simp [g]
    have hg_pref : towerPrefix g γ = towerPrefix N γ := by
      ext z
      simp only [mem_towerPrefix_iff]
      refine exists_congr fun ζ ↦ and_congr_right fun hζ ↦ ?_
      simp [g, hζ]
    have hcond : g γ ∈ H_ lam ∧ towerPrefix g γ ∈ H_ lam := ⟨hgγ ▸ hγ_mem, hg_pref ▸ hpref_mem⟩
    have hspec := Classical.choose_spec (exists_isWOElemSubmodelIn_of_countable hlam_pos wo
      (S := {g γ, towerPrefix g γ}) (Set.to_countable _)
      (by rintro z (rfl | rfl) <;> [exact hcond.1; exact hcond.2]))
    have hstep_eq : N (γ + 1) = Classical.choose (exists_isWOElemSubmodelIn_of_countable
        hlam_pos wo (S := {g γ, towerPrefix g γ}) (Set.to_countable _)
        (by rintro z (rfl | rfl) <;> [exact hcond.1; exact hcond.2])) := by
      rw [hN_succ γ]
      exact dite_eq_left_of_eq_true (eq_true hcond)
    rw [hstep_eq]
    exact ⟨hspec.2.1, hspec.2.2, hgγ ▸ hspec.1 (Set.mem_insert _ _),
      hg_pref ▸ hspec.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have h_inv : ∀ η ≤ α,
      (N η).card ≤ ℵ₀ ∧ IsWOElemSubmodelIn lam wo (N η) ∧ (∀ ξ ≤ η, N ξ ⊆ N η) := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨γ, rfl⟩ | hlim
      · refine ⟨hN_zero ▸ hN₀.2.1, hN_zero ▸ hN₀.2.2, fun ξ hξ ↦ ?_⟩
        obtain rfl : ξ = 0 := nonpos_iff_eq_zero.mp hξ
        exact fun _ hx ↦ hx
      · have hγlt : γ < γ + 1 := Order.lt_add_one_iff.mpr le_rfl
        have hγα : γ ≤ α := hγlt.le.trans hη
        have hγ1 : γ < (Cardinal.aleph 1).ord := hγα.trans_lt hα
        have hγ_mem : N γ ∈ H_ lam :=
          (ih γ hγlt hγα).2.1.isElemSubmodelIn.mem_hereditarilyLt hlam_reg hlam1 (ih γ hγlt hγα).1
        have hpref_mem : towerPrefix N γ ∈ H_ lam := by
          refine towerPrefix_mem_hereditarilyLt hlam_reg hlam1 hγ1 fun ζ hζ ↦ ?_
          have hζlt : ζ < γ + 1 := Order.lt_add_one_iff.mpr hζ
          exact (ih ζ hζlt (hζ.trans hγα)).2.1.isElemSubmodelIn.mem_hereditarilyLt
            hlam_reg hlam1 (ih ζ hζlt (hζ.trans hγα)).1
        obtain ⟨hNγ1_cnt, hNγ1_elem, hNγ_in, _⟩ := h_step γ hγ_mem hpref_mem
        refine ⟨hNγ1_cnt, hNγ1_elem, fun ξ hξ ↦ ?_⟩
        rcases eq_or_lt_of_le hξ with rfl | hξlt
        · exact fun _ hx ↦ hx
        · have hξγ : ξ ≤ γ := Order.lt_add_one_iff.mp hξlt
          have hsub1 : N ξ ⊆ N γ := (ih γ hγlt hγα).2.2 ξ hξγ
          have hsub2 : N γ ⊆ N (γ + 1) :=
            hNγ1_elem.isElemSubmodelIn.subset_of_mem_of_card_le_aleph0 hlam1
              (ih γ hγlt hγα).1 hNγ_in
          exact hsub1.trans hsub2
      · have hNη_eq : N η = ⋃ ξ : Set.Iio η, N ξ.val := hN_limit η hlim
        have hcnt : (N η).card ≤ ℵ₀ := by
          refine card_le_aleph0_of_countable_coe ?_
          rw [hNη_eq, coe_iUnion]
          have hIio : (Set.Iio η).Countable := by
            have hη_ω1 : η < Ordinal.omega 1 := by
              rw [← Cardinal.ord_aleph]
              exact hη.trans_lt hα
            exact Cardinal.countable_Iio_of_lt_omega_one hη_ω1
          have : Countable (Set.Iio η) := hIio.to_subtype
          exact Set.countable_iUnion fun ξ ↦
            countable_coe_of_card_le_aleph0 (ih ξ.val ξ.property (ξ.property.le.trans hη)).1
        have helem : IsWOElemSubmodelIn lam wo (N η) := by
          rw [hNη_eq]
          exact isWOElemSubmodelIn_iUnion_of_isSuccLimit hlim
            (fun ξ hξ ↦ (ih ξ hξ (hξ.le.trans hη)).2.1)
            (fun ξ ζ hξζ hζ ↦ (ih ζ hζ (hζ.le.trans hη)).2.2 ξ hξζ)
        refine ⟨hcnt, helem, fun ξ hξ ↦ ?_⟩
        rcases eq_or_lt_of_le hξ with rfl | hξlt
        · exact fun _ hx ↦ hx
        · rw [hNη_eq]
          exact subset_iUnion (fun ζ : Set.Iio η ↦ N ζ.val) ⟨ξ, hξlt⟩
  have hsucc_and_pref : ∀ ξ < α, N ξ ∈ N (ξ + 1) ∧ towerPrefix N ξ ∈ N (ξ + 1) := by
    intro ξ hξ
    have hξ_mem : N ξ ∈ H_ lam :=
      (h_inv ξ hξ.le).2.1.isElemSubmodelIn.mem_hereditarilyLt hlam_reg hlam1 (h_inv ξ hξ.le).1
    have hpref_mem : towerPrefix N ξ ∈ H_ lam :=
      towerPrefix_mem_hereditarilyLt hlam_reg hlam1 (hξ.trans hα) fun ζ hζ ↦
        (h_inv ζ (hζ.trans hξ.le)).2.1.isElemSubmodelIn.mem_hereditarilyLt
          hlam_reg hlam1 (h_inv ζ (hζ.trans hξ.le)).1
    exact ⟨(h_step ξ hξ_mem hpref_mem).2.2.1, (h_step ξ hξ_mem hpref_mem).2.2.2⟩
  refine ⟨N, ?_, ?_⟩
  · exact
      { reg := hlam_reg
        lt_omega_one := hα
        countable := fun ξ hξ ↦ (h_inv ξ hξ).1
        elem := fun ξ hξ ↦ (h_inv ξ hξ).2.1
        alpha_mem := hN_zero ▸ hN₀.1 (Set.mem_insert α.toZFSet S)
        succ_mem := fun ζ hζ ↦ (hsucc_and_pref ζ hζ).1
        limit_eq := fun δ _ hlim ↦ hN_limit δ hlim
        prefix_mem := fun ξ hξ ↦ (hsucc_and_pref ξ hξ).2 }
  · intro x hx
    rw [hN_zero]
    exact hN₀.1 (Set.mem_insert_of_mem α.toZFSet hx)

/-- No constant sequence `fun _ ↦ N₀` can be an `α`-tower for `1 ≤ α`, by regularity/irreflexivity
of `∈` (`N₀ ∈ N₀`). -/
theorem not_isAlphaTower_const {lam : Cardinal.{u}} {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {α : Ordinal.{u}} (hα : 1 ≤ α) (N₀ : ZFSet.{u}) :
    ¬ IsAlphaTower lam wo α (fun _ ↦ N₀) := by
  intro hN
  have hpos : (0 : Ordinal.{u}) < α := lt_of_lt_of_le zero_lt_one hα
  exact mem_irrefl N₀ (hN.succ_mem 0 hpos)

/-- Joint non-vacuity and negative witness for `1 ≤ α < ω₁`: for any regular `lam ≥ ℵ₁`, there
exists an `α`-tower over `(H_ lam, ∈, wo)` as well as a genuine countable elementary substructure
`N₀ ≺ (H_ lam, ∈, wo)` whose constant sequence fails to be an `α`-tower. -/
theorem exists_isAlphaTower_and_exists_const_not_isAlphaTower {lam : Cardinal.{u}}
    (hlam_reg : lam.IsRegular) (hlam1 : Cardinal.aleph 1 ≤ lam)
    (wo : ↥(H_ lam) → ↥(H_ lam) → Prop) {α : Ordinal.{u}} (hα1 : 1 ≤ α)
    (hα : α < (Cardinal.aleph 1).ord) :
    (∃ N : Ordinal.{u} → ZFSet.{u}, IsAlphaTower lam wo α N) ∧
      (∃ N₀ : ZFSet.{u}, N₀.card ≤ ℵ₀ ∧ IsWOElemSubmodelIn lam wo N₀ ∧
        ¬ IsAlphaTower lam wo α (fun _ ↦ N₀)) := by
  obtain ⟨N, hN, _⟩ :=
    exists_isAlphaTower hlam_reg hlam1 wo hα Set.countable_empty (Set.empty_subset _)
  exact ⟨⟨N, hN⟩, ⟨N 0, hN.countable 0 (zero_le (a := α)), hN.elem 0 (zero_le (a := α)),
    not_isAlphaTower_const hα1 (N 0)⟩⟩

end ExistenceAndNegativeWitness

end ZFSet

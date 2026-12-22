module

public import PaperLib.SetTheory.IteratedProperForcing.ForcingExtension

/-!
# Internal Well-Ordering and Axiom of Choice in Generic Extensions

Internal Mostowski collapse, Hartogs' theorem, Zermelo's well-ordering theorem, choice-selector
lemmas, and the Axiom of Choice in generic extensions for transitive `ZF`/`ZFC` models.

## Main declarations

- `ZFClass.zfDef_isZFInjection`, `ZFClass.zfDef_isZFOrdRelIso`,
  `ZFClass.IsZFModel.isInnerModelCardinal_omega0`, `ZFClass.zfId`, `ZFClass.zfComp`,
  `ZFClass.zfInv`.
- `ZFClass.IsZFModel.exists_ord_relIso`, `ZFClass.IsZFModel.exists_hartogs_ord`,
  `ZFClass.IsZFCModel.exists_ord_bijection`, `ZFClass.IsZFModel.exists_isFunc_of_ord_surj`,
  `ZFClass.IsZFCModel.exists_isFunc_of_isDef_rel`,
  `ZFClass.IsZFModel.exists_isZFInjection_of_ord_rel`.
- `ZFClass.satisfiesChoice_genericExtension`, `ZFClass.isZFCModel_genericExtension_proof`.
-/

@[expose] public section

universe u

open FirstOrder Language
open scoped Cardinal Ordinal

namespace ZFClass

section BasicModelHelpers

/-- Uniform first-order definability of `ZFSet.IsZFInjection` across transitive `ZF` models. -/
theorem zfDef_isZFInjection :
    ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.IsZFInjection (xs 0).val (xs 1).val (xs 2).val) :=
  ZFDef.congr (fun _ hM xs ↦ by
    have htr := hM.isTransitiveClass
    simp only [ZFSet.isZFInjection_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦
      ⟨fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ h a₁.val ha₁ a₂.val ha₂ b.val hb₁ hb₂,
       fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦
        h ⟨a₁, htr.mem_of_mem (xs 0).property ha₁⟩ ha₁ ⟨a₂, htr.mem_of_mem (xs 0).property ha₂⟩ ha₂
          ⟨b, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 2).property hb₁)⟩ hb₁ hb₂⟩)
    (zfDef_isFunc.and (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 2).imp
      (ZFDef.all ((zfDef_pairMem.relabel ![2, 0, 5]).imp
        ((zfDef_pairMem.relabel ![1, 0, 5]).imp (ZFDef.of_eq 2 1)))))))))

/-- Uniform first-order definability of `ZFSet.IsZFOrdRelIso` across transitive `ZF` models. -/
theorem zfDef_isZFOrdRelIso :
    ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.IsZFOrdRelIso (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  ZFDef.congr (fun _ hM xs ↦ by
    have htr := hM.isTransitiveClass
    simp only [ZFSet.isZFOrdRelIso_iff, and_assoc, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
      ⟨fun h v hv ↦ let ⟨u, hu, hp⟩ := h v.val hv; ⟨⟨u, htr.mem_of_mem (xs 1).property hu⟩, hu, hp⟩,
       fun h v hv ↦ let ⟨u, hu, hp⟩ := h ⟨v, htr.mem_of_mem (xs 2).property hv⟩ hv; ⟨u.val, hu, hp⟩⟩
      ⟨fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h u₁.val hu₁ u₂.val hu₂ v₁.val hv₁ v₂.val hv₂ hp₁ hp₂,
       fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h ⟨u₁, htr.mem_of_mem (xs 1).property hu₁⟩ hu₁ ⟨u₂, htr.mem_of_mem (xs 1).property hu₂⟩ hu₂
          ⟨v₁, htr.mem_of_mem (xs 2).property hv₁⟩ hv₁ ⟨v₂, htr.mem_of_mem
              (xs 2).property hv₂⟩ hv₂ hp₁ hp₂⟩)
    (((zfDef_isOrd.relabel ![1]).and (zfDef_isFunc.relabel ![1, 2, 0])).and
      ((ZFDef.all ((ZFDef.of_mem 0 3).imp
          (ZFDef.ex ((ZFDef.of_mem 0 3).and (zfDef_pairMem.relabel ![0, 1, 2]))))).and
        (ZFDef.all ((ZFDef.of_mem 0 2).imp (ZFDef.all ((ZFDef.of_mem 0 3).imp
          (ZFDef.all ((ZFDef.of_mem 0 5).imp (ZFDef.all ((ZFDef.of_mem 0 6).imp
            ((zfDef_pairMem.relabel ![3, 1, 4]).imp
              ((zfDef_pairMem.relabel ![2, 0, 4]).imp
                ((ZFDef.of_mem 3 2).iff (zfDef_pairMem.relabel ![1, 0, 7]))))))))))))))

theorem IsZFModel.omega0_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) :
    Ordinal.omega0.toZFSet ∈ M :=
  ZFSet.omega_eq_toZFSet_omega0 ▸ hM.isRudimentaryClosed.omega_mem

theorem IsZFModel.toZFSet_mem_of_le {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M) (hβα : β ≤ α) : β.toZFSet ∈ M := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hα
  · exact hM.isTransitiveClass.mem_of_mem hα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

theorem IsZFModel.add_one_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (α + 1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact hM.isRudimentaryClosed.insert_mem hα hα

theorem IsZFModel.dom_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B f : ZFSet.{u}} (hfM : f ∈ M) (hf : ZFSet.IsFunc A B f) : A ∈ M := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hEq : A = f.sUnion.sUnion.sep (fun a ↦ ∃ b : M, ZFSet.pair a b.val ∈ f) := by
    ext a
    rw [ZFSet.mem_sep]
    exact ⟨fun ha ↦ let ⟨b, hab, _⟩ := hf.2 a ha
        ⟨ZFSet.left_mem_sUnion_sUnion hab,
          ⟨b, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hfM hab)⟩, hab⟩,
      fun ⟨_, _, hab⟩ ↦ (ZFSet.pair_mem_prod.mp (hf.1 hab)).1⟩
  rw [hEq]
  exact (IsDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsDef.ex (isDef_pairMem_const hM ⟨f, hfM⟩ 1 0)).sep_mem htr hM.satisfiesComprehension
    (hrud.sUnion_mem (hrud.sUnion_mem hfM))

theorem mem_omega0_succ {u : ZFSet.{u}} (hu : u ∈ Ordinal.omega0.toZFSet) :
    insert u u ∈ Ordinal.omega0.toZFSet :=
  let ⟨_, hn, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hu
  let ⟨k, hk⟩ := Ordinal.lt_omega0.mp hn
  hEq ▸ hk ▸ (Ordinal.toZFSet_add_one _).symm ▸
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_omega0.mpr ⟨k + 1, by push_cast; rfl⟩)

theorem insert_self_inj_of_isOrdinal {u₁ u₂ : ZFSet.{u}} (h₁ : u₁.IsOrdinal) (h₂ : u₂.IsOrdinal)
    (h : insert u₁ u₁ = insert u₂ u₂) : u₁ = u₂ := by
  rw [← h₁.toZFSet_rank_eq, ← h₂.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one,
    ← Ordinal.toZFSet_add_one] at h
  rw [← h₁.toZFSet_rank_eq, ← h₂.toZFSet_rank_eq]
  exact congrArg Ordinal.toZFSet (Order.succ_injective
    (by simpa [Order.succ_eq_add_one] using Ordinal.toZFSet_injective h))

theorem omega0_le_of_isZFBijection {α θ : Ordinal.{u}} {e : ZFSet.{u}}
    (hω : Ordinal.omega0 ≤ α) (he : ZFSet.IsZFBijection θ.toZFSet α.toZFSet e) :
    Ordinal.omega0 ≤ θ := by
  by_contra! hlt; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  exact (by simp [Cardinal.natCast_lt_aleph0] : (n : Ordinal.{u}).toZFSet.card < ℵ₀).not_ge <|
    (by simpa using Ordinal.card_le_card hω : ℵ₀ ≤ α.toZFSet.card).trans_eq
      (ZFSet.card_eq_of_isZFBijection he).symm

/-- `Ordinal.omega0` is an inner-model cardinal of every transitive `ZF` model `M`. -/
theorem IsZFModel.isInnerModelCardinal_omega0 {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsInnerModelCardinal Ordinal.omega0 := by
  simpa [Cardinal.ord_aleph0] using
    isInnerModelCardinal_ord (M := M) (ℵ₀ : Cardinal.{u})
      (by simpa [Cardinal.ord_aleph0] using hM.omega0_toZFSet_mem)

end BasicModelHelpers

section ZFFuncOps

/-- Identity bijection on `A` as a set-theoretic graph. -/
def zfId (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun p ↦ ∃ u ∈ A, p = ZFSet.pair u u

theorem IsZFModel.zfId_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M) :
    zfId A ∈ M :=
  (IsDef.ex_mem hM.isTransitiveClass ⟨A, hAM⟩ <|
    ((zfDef_isPair.toIsDef hM).relabel ![0, 0, 1]).congr fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hAM)

theorem zfId_isZFBijection (A : ZFSet.{u}) : ZFSet.IsZFBijection A A (zfId A) :=
  ⟨⟨ZFSet.sep_subset, fun x hx ↦
    ⟨x, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hx⟩, x, hx, rfl⟩, fun _ hy ↦
      let ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp hy).2.choose_spec.2
      h2.trans h1.symm⟩⟩,
    fun _ _ _ _ _ h1 h2 ↦
      let ⟨e1, ey1⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp h1).2.choose_spec.2
      let ⟨e2, ey2⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp h2).2.choose_spec.2
      e1.trans (ey1.symm.trans (ey2.trans e2.symm)),
    fun y hy ↦ ⟨y, hy, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hy, hy⟩, y, hy, rfl⟩⟩⟩

/-- Set-theoretic graph composition of `f : A → B` and `g : B → C`. -/
def zfComp (A C f g : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod C).sep (fun p ↦ ∃ a b c, p = ZFSet.pair a c ∧ ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g)

@[simp]
theorem mem_zfComp_iff {A C f g p : ZFSet.{u}} :
    p ∈ zfComp A C f g ↔
      p ∈ A.prod C ∧ ∃ a b c, p = ZFSet.pair a c ∧ ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g :=
  ZFSet.mem_sep

theorem IsZFModel.zfComp_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B C f g : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M)
    (hfM : f ∈ M) (hgM : g ∈ M) (hf : f ⊆ A.prod B) : zfComp A C f g ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦ let h1' := ZFSet.pair_mem_prod.mp (hf h1)
      ⟨⟨a, htr.mem_of_mem hAM h1'.1⟩, ⟨b, htr.mem_of_mem hBM h1'.2⟩,
        ⟨c, pair_right_mem_of_isTransitive htr (hp ▸ (xs 0).property)⟩, hp, h1, h2⟩,
      fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.val, b.val, c.val, hp, h1, h2⟩⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![2, 0, 3]).and
      ((isDef_pairMem_const hM ⟨f, hfM⟩ 2 1).and
        (isDef_pairMem_const hM ⟨g, hgM⟩ 1 0)))))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hCM)

theorem zfComp_isFunc {A B C f g : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hg : ZFSet.IsFunc B C g) :
    ZFSet.IsFunc A C (zfComp A C f g) := by
  refine ⟨fun p hp ↦ (mem_zfComp_iff.mp hp).1, fun a ha ↦ ?_⟩
  obtain ⟨b, hab, _⟩ := hf.2 a ha
  have hbB := (ZFSet.pair_mem_prod.mp (hf.1 hab)).2
  obtain ⟨c, hbc, _⟩ := hg.2 b hbB
  have hcC := (ZFSet.pair_mem_prod.mp (hg.1 hbc)).2
  exact ⟨c, mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hcC⟩, a, b, c, rfl, hab, hbc⟩,
    fun c' hc' ↦ let ⟨_, _, _, _, hp, h1, h2⟩ := mem_zfComp_iff.mp hc'
      let ⟨haEq, hcEq⟩ := ZFSet.pair_injective hp
      hcEq ▸ (hg.2 b hbB).unique ((hf.2 a ha).unique (haEq ▸ h1) hab ▸ h2) hbc⟩

theorem zfComp_isZFInjection {A B C f g : ZFSet.{u}}
    (hf : ZFSet.IsZFInjection A B f) (hg : ZFSet.IsZFInjection B C g) :
    ZFSet.IsZFInjection A C (zfComp A C f g) := by
  refine ⟨zfComp_isFunc hf.1 hg.1, fun a₁ ha₁ a₂ ha₂ c h1 h2 ↦ ?_⟩
  obtain ⟨_, _, b₁, _, hp1, f1, g1⟩ := mem_zfComp_iff.mp h1
  obtain ⟨_, _, b₂, _, hp2, f2, g2⟩ := mem_zfComp_iff.mp h2
  obtain ⟨e1, ec1⟩ := ZFSet.pair_injective hp1
  obtain ⟨e2, ec2⟩ := ZFSet.pair_injective hp2
  exact hf.2 a₁ ha₁ a₂ ha₂ b₁ (e1 ▸ f1) ((hg.2 b₁ (ZFSet.pair_mem_prod.mp (hf.1.1 f1)).2 b₂
    (ZFSet.pair_mem_prod.mp (hf.1.1 f2)).2 c (ec1 ▸ g1) (ec2 ▸ g2)) ▸ e2 ▸ f2)

theorem zfComp_isZFBijection {A B C f g : ZFSet.{u}}
    (hf : ZFSet.IsZFBijection A B f) (hg : ZFSet.IsZFBijection B C g) :
    ZFSet.IsZFBijection A C (zfComp A C f g) :=
  let hi := zfComp_isZFInjection hf.isZFInjection hg.isZFInjection
  ⟨hi.1, hi.2, fun c hc ↦ let ⟨b, hb, hbc⟩ := hg.2.2 c hc; let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, ha, mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hc⟩, a, b, c, rfl, hab, hbc⟩⟩⟩

/-- Set-theoretic graph inverse of `f : A → B`. -/
def zfInv (B A f : ZFSet.{u}) : ZFSet.{u} :=
  (B.prod A).sep (fun p ↦ ∃ b a, p = ZFSet.pair b a ∧ ZFSet.pair a b ∈ f)

@[simp]
theorem mem_zfInv_iff {B A f p : ZFSet.{u}} :
    p ∈ zfInv B A f ↔ p ∈ B.prod A ∧ ∃ b a, p = ZFSet.pair b a ∧ ZFSet.pair a b ∈ f :=
  ZFSet.mem_sep

theorem IsZFModel.zfInv_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M) : zfInv B A f ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨b, a, hp, h1⟩ ↦ ⟨⟨b, pair_left_mem_of_isTransitive htr (hp ▸ (xs 0).property)⟩,
      ⟨a, pair_right_mem_of_isTransitive htr (hp ▸ (xs 0).property)⟩, hp, h1⟩,
      fun ⟨b, a, hp, h1⟩ ↦ ⟨b.val, a.val, hp, h1⟩⟩) <|
    IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
      (isDef_pairMem_const hM ⟨f, hfM⟩ 0 1)))).sep_mem htr hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem hBM hAM)

theorem zfInv_isZFBijection {A B f : ZFSet.{u}} (hf : ZFSet.IsZFBijection A B f) :
    ZFSet.IsZFBijection B A (zfInv B A f) := by
  refine ⟨⟨fun p hp ↦ (mem_zfInv_iff.mp hp).1, fun b hb ↦
    let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, mem_zfInv_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hb, ha⟩, b, a, rfl, hab⟩, fun a' ha' ↦
      let ⟨_, _, a'', hp, h1⟩ := mem_zfInv_iff.mp ha'
      let ⟨hbEq, haEq⟩ := ZFSet.pair_injective hp
      haEq ▸ hf.2.1 a'' (ZFSet.pair_mem_prod.mp (hf.1.1 h1)).1 a ha b (hbEq ▸ h1) hab⟩⟩,
    fun _ _ _ _ _ h1 h2 ↦ ?_, fun a ha ↦ let ⟨b, hab, _⟩ := hf.1.2 a ha
      let hbB := (ZFSet.pair_mem_prod.mp (hf.1.1 hab)).2
      ⟨b, hbB, mem_zfInv_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hbB, ha⟩, b, a, rfl, hab⟩⟩⟩
  obtain ⟨_, _, a₁, hp1, h1'⟩ := mem_zfInv_iff.mp h1
  obtain ⟨_, _, _, hp2, h2'⟩ := mem_zfInv_iff.mp h2
  obtain ⟨eb1, ea1⟩ := ZFSet.pair_injective hp1
  obtain ⟨eb2, ea2⟩ := ZFSet.pair_injective hp2
  exact eb1 ▸ eb2 ▸ (hf.1.2 a₁ (ZFSet.pair_mem_prod.mp (hf.1.1 h1')).1).unique h1'
    (ea1.symm.trans ea2 ▸ h2')

end ZFFuncOps

section WellOrdering

/-- Every internal well-order `(B, R)` in `M` is order-isomorphic in `M` to an ordinal
`ξ.toZFSet ∈ M`. -/
theorem IsZFModel.exists_ord_relIso {M : ZFClass.{u}} (hM : M.IsZFModel)
    {B R : ZFSet.{u}} (hBM : B ∈ M) (hRM : R ∈ M)
    (hwo : IsWellOrder B (fun x y : B ↦ ZFSet.pair x.val y.val ∈ R)) :
    ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R := by
  let htr := hM.isTransitiveClass
  let hcomp := hM.satisfiesComprehension
  let hrud := hM.isRudimentaryClosed
  let r : B → B → Prop := fun x y ↦ ZFSet.pair x.val y.val ∈ R
  have : IsWellOrder B r := hwo
  have htrR : ∀ {x y z : B}, r x y → r y z → r x z := fun h1 h2 ↦ trans_of r h1 h2
  have htriR : ∀ x y : B, r x y ∨ x = y ∨ r y x := trichotomous_of r
  let seg : ZFSet.{u} → ZFSet.{u} := fun b ↦ B.sep (fun x ↦ ZFSet.pair x b ∈ R)
  have hsegM : ∀ b ∈ M, seg b ∈ M := fun b hbM ↦
    ((isDef_pairMem_const hM ⟨R, hRM⟩ 1 0).fix ⟨b, hbM⟩).sep_mem htr hcomp hBM
  have hrestrict : ∀ {g : ZFSet.{u}} {η ζ : Ordinal.{u}} {b a : ZFSet.{u}},
      b ∈ B → a ∈ seg b → ζ < η → ZFSet.IsZFOrdRelIso g η.toZFSet (seg b) R →
      ZFSet.pair ζ.toZFSet a ∈ g →
      ZFSet.IsZFOrdRelIso (g.sep (fun p ↦ ∃ u ∈ ζ.toZFSet, ∃ v ∈ seg a, p = ZFSet.pair u v))
        ζ.toZFSet (seg a) R := by
    intro g η ζ b a hbB haSeg hζη hg hζa
    have hζm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη
    have hltη : ∀ {u}, u ∈ ζ.toZFSet → u ∈ η.toZFSet := fun hu ↦
      (ZFSet.isOrdinal_toZFSet η).isTransitive.mem_trans hu hζm
    have hsegSub : ∀ {v}, v ∈ seg a → v ∈ seg b := fun hv ↦ ZFSet.mem_sep.mpr
      ⟨(ZFSet.mem_sep.mp hv).1, htrR (x := ⟨_, (ZFSet.mem_sep.mp hv).1⟩)
        (y := ⟨a, (ZFSet.mem_sep.mp haSeg).1⟩) (z := ⟨b, hbB⟩)
        (ZFSet.mem_sep.mp hv).2 (ZFSet.mem_sep.mp haSeg).2⟩
    refine ⟨ZFSet.isOrdinal_toZFSet ζ,
      ⟨fun p hp ↦ let ⟨_, u, hu, v, hv, hpeq⟩ := ZFSet.mem_sep.mp hp
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩, fun u hu ↦
        let ⟨v, huv, hvuniq⟩ := hg.2.1.2 u (hltη hu)
        let hvSeg := (ZFSet.pair_mem_prod.mp (hg.2.1.1 huv)).2
        ⟨v, ZFSet.mem_sep.mpr ⟨huv, u, hu, v, ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hvSeg).1,
          (hg.2.2.2 u (hltη hu) ζ.toZFSet hζm v hvSeg a haSeg huv hζa).mp hu⟩, rfl⟩,
          fun w hw ↦ hvuniq w (ZFSet.mem_sep.mp hw).1⟩⟩,
      fun v hv ↦ let ⟨u, huη, huv⟩ := hg.2.2.1 v (hsegSub hv)
        let huζ := (hg.2.2.2 u huη ζ.toZFSet hζm v (hsegSub hv) a haSeg huv hζa).mpr
          (ZFSet.mem_sep.mp hv).2
        ⟨u, huζ, ZFSet.mem_sep.mpr ⟨huv, u, huζ, v, hv, rfl⟩⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ hg.2.2.2 u₁ (hltη hu₁) u₂ (hltη hu₂) v₁ (hsegSub hv₁)
        v₂ (hsegSub hv₂) (ZFSet.mem_sep.mp h1).1 (ZFSet.mem_sep.mp h2).1⟩
  have hstep : ∀ A ∈ M, A ⊆ B → (∀ a ∈ A, ∀ x ∈ B, ZFSet.pair x a ∈ R → x ∈ A) →
      (∀ a ∈ A, ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M,
        ZFSet.IsZFOrdRelIso f ξ.toZFSet (seg a) R) →
      ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet A R := by
    intro A hAM hAB hdown hih
    have hdefSeg : IsDef M 2 fun xs ↦ (xs 0).val = seg (xs 1).val :=
      (hM.isDef_eq_sep hBM (P := fun ps w ↦ ZFSet.pair w (ps 0).val ∈ R)
        ((isDef_pairMem_const hM ⟨R, hRM⟩ 0 1).congr fun _ ↦ by
          simp only [Function.comp_apply, Fin.succ_zero_eq_one])).congr fun _ ↦ by
        simp only [seg, Function.comp_apply, Fin.succ_zero_eq_one]
    have hdefP : IsDef M 2 (fun xs ↦ ∃ s ξ f : M,
        s.val = seg (xs 0).val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧
        (xs 1).val = ZFSet.pair ξ.val (xs 0).val) :=
      IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsDef.ex (IsDef.ex (IsDef.ex ((hdefSeg.relabel ![2, 3]).and
        (((((zfDef_isZFOrdRelIso.toIsDef hM).relabel ![1, 2, 3, 0]).fix ⟨R, hRM⟩).relabel
          ![0, 1, 2]).and ((zfDef_isPair.toIsDef hM).relabel ![1, 3, 4])))))
    have huniq : ∀ a : M, a.val ∈ A → ∃! p : M, ∃ s ξ f : M,
        s.val = seg a.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧
            p.val = ZFSet.pair ξ.val a.val :=
      fun a ha ↦ by
        obtain ⟨ξ, hξM, g, hgM, hg⟩ := hih a.val ha
        refine ⟨⟨_, hrud.pair_mem hξM a.property⟩,
          ⟨⟨_, hsegM a.val a.property⟩, ⟨_, hξM⟩, ⟨g, hgM⟩, rfl, hg, rfl⟩,
          fun p ⟨_, _, _, hs, hg', hp⟩ ↦
            Subtype.ext (by rw [hs] at hg'; rw [hp, (hg'.unique hg).1])⟩
    obtain ⟨F, hFM, hF⟩ := hdefP.replacement hM.satisfiesReplacement hAM huniq
    have hFmem : ∀ x y, ZFSet.pair x y ∈ F ↔ ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ g ∈ M,
        y ∈ A ∧ x = ξ.toZFSet ∧ ZFSet.IsZFOrdRelIso g ξ.toZFSet (seg y) R := fun x y ↦ by
      rw [hF]
      refine ⟨fun ⟨_, a, haA, _, ξ, g, hs, hg, hp⟩ ↦ ?_,
        fun ⟨ξ, hξM, g, hgM, hyA, hx, hg⟩ ↦
          ⟨hx ▸ hrud.pair_mem hξM (htr.mem_of_mem hAM hyA), ⟨y, htr.mem_of_mem hAM hyA⟩, hyA,
            ⟨_, hsegM y (htr.mem_of_mem hAM hyA)⟩, ⟨_, hξM⟩, ⟨g, hgM⟩, rfl, hg, by simp [hx]⟩⟩
      obtain ⟨hxEq, hyEq⟩ := ZFSet.pair_injective hp
      have hξEq := hg.1.toZFSet_rank_eq
      rw [hs, ← hξEq] at hg
      exact ⟨ξ.val.rank, hξEq.symm ▸ ξ.property, g.val, g.property, hyEq ▸ haA, hxEq.trans
          hξEq.symm, hyEq ▸ hg⟩
    have hfwd : ∀ a ∈ A, ∀ b ∈ A, ∀ ξ η : Ordinal.{u}, ∀ fa fb : ZFSet.{u},
        ZFSet.IsZFOrdRelIso fa ξ.toZFSet (seg a) R →
        ZFSet.IsZFOrdRelIso fb η.toZFSet (seg b) R → ZFSet.pair a b ∈ R → ξ < η :=
      fun a haA b hbA _ _ _ _ hia hib hab ↦ by
        have haSeg : a ∈ seg b := ZFSet.mem_sep.mpr ⟨hAB haA, hab⟩
        obtain ⟨x, hxη, hxa⟩ := hib.2.2.1 a haSeg
        obtain ⟨ζ, hζη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxη
        exact (Ordinal.toZFSet_injective
          (hia.unique (hrestrict (hAB hbA) haSeg hζη hib hxa)).1) ▸ hζη
    have hmon : ∀ a ∈ A, ∀ b ∈ A, ∀ ξ η : Ordinal.{u}, ∀ fa fb : ZFSet.{u},
        ZFSet.IsZFOrdRelIso fa ξ.toZFSet (seg a) R →
        ZFSet.IsZFOrdRelIso fb η.toZFSet (seg b) R → (ZFSet.pair a b ∈ R ↔ ξ < η) :=
      fun a haA b hbA ξ η fa fb hia hib ↦ ⟨hfwd a haA b hbA ξ η fa fb hia hib, fun hlt ↦ by
        rcases htriR ⟨a, hAB haA⟩ ⟨b, hAB hbA⟩ with hab | heq | hba
        · exact hab
        · obtain rfl : a = b := congrArg Subtype.val heq
          exact (lt_irrefl ξ (Ordinal.toZFSet_injective (hia.unique hib).1 ▸ hlt)).elim
        · exact (lt_asymm hlt (hfwd b hbA a haA η ξ fb fa hib hia hba)).elim⟩
    have hdownOrd : ∀ ξ η : Ordinal.{u}, η < ξ → (∃ y, ZFSet.pair ξ.toZFSet y ∈ F) →
        ∃ z, ZFSet.pair η.toZFSet z ∈ F := fun ξ η hηξ ⟨y, hyF⟩ ↦ by
      obtain ⟨ξ', _, g, _, hyA, hξEq, hg⟩ := (hFmem _ _).mp hyF
      obtain rfl : ξ' = ξ := Ordinal.toZFSet_injective hξEq.symm
      obtain ⟨z, hηz, _⟩ := hg.2.1.2 η.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ)
      have hzSeg := (ZFSet.pair_mem_prod.mp (hg.2.1.1 hηz)).2
      have hzA := hdown y hyA z (ZFSet.mem_sep.mp hzSeg).1 (ZFSet.mem_sep.mp hzSeg).2
      obtain ⟨ζ, hζM, fz, hfzM, hfz⟩ := hih z hzA
      have hEq : ζ = η :=
        Ordinal.toZFSet_injective (hfz.unique (hrestrict (hAB hyA) hzSeg hηξ hg hηz)).1
      exact ⟨z, (hFmem _ _).mpr ⟨η, hEq ▸ hζM, fz, hfzM, hzA, rfl, hEq ▸ hfz⟩⟩
    have hexOut : {α : Ordinal.{u} | ¬ ∃ y, ZFSet.pair α.toZFSet y ∈ F}.Nonempty :=
      ⟨F.rank, fun ⟨_, hy⟩ ↦ by simpa using ZFSet.rank_lt_of_pair_mem hy⟩
    let δ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) _ hexOut
    have hδNot : ¬ ∃ y, ZFSet.pair δ.toZFSet y ∈ F := WellFounded.min_mem _ _ hexOut
    have hδMem : ∀ α : Ordinal.{u}, (∃ y, ZFSet.pair α.toZFSet y ∈ F) ↔ α < δ := fun α ↦
      ⟨fun h ↦ lt_of_not_ge fun hge ↦
        (eq_or_lt_of_le hge).elim (fun e ↦ hδNot (e ▸ h)) fun hlt ↦ hδNot (hdownOrd α δ hlt h),
       fun h ↦ by_contra fun hnot ↦ WellFounded.not_lt_min _ _ hnot h⟩
    have hIso : ZFSet.IsZFOrdRelIso F δ.toZFSet A R := by
      refine ⟨ZFSet.isOrdinal_toZFSet δ,
        ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun y hy ↦ ?_, fun _ _ _ _ y₁ _ y₂ _ h1 h2 ↦ ?_⟩
      · obtain ⟨_, a, haA, _, ξ, g, hs, hg, rfl⟩ := (hF p).mp hp
        have hξEq := hg.1.toZFSet_rank_eq
        rw [hs, ← hξEq] at hg
        exact ZFSet.pair_mem_prod.mpr ⟨hξEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((hδMem _).mp ⟨a.val,
              (hFmem _ _).mpr ⟨_, hξEq.symm ▸ ξ.property, g.val, g.property, haA, rfl, hg⟩⟩),
          haA⟩
      · obtain ⟨α, hαδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨y, hyF⟩ := (hδMem α).mpr hαδ
        refine ⟨y, hyF, fun y₂ hy₂F ↦ ?_⟩
        obtain ⟨ξ₁, _, f₁, _, hy₁, hx₁, hi₁⟩ := (hFmem _ _).mp hyF
        obtain ⟨ξ₂, _, f₂, _, hy₂, hx₂, hi₂⟩ := (hFmem _ _).mp hy₂F
        obtain rfl : ξ₁ = ξ₂ := Ordinal.toZFSet_injective (hx₁.symm.trans hx₂)
        rcases htriR ⟨y₂, hAB hy₂⟩ ⟨y, hAB hy₁⟩ with hlt | heq | hgt
        · exact ((lt_irrefl ξ₁) ((hmon y₂ hy₂ y hy₁ ξ₁ ξ₁ f₂ f₁ hi₂ hi₁).mp hlt)).elim
        · exact congrArg Subtype.val heq
        · exact ((lt_irrefl ξ₁) ((hmon y hy₁ y₂ hy₂ ξ₁ ξ₁ f₁ f₂ hi₁ hi₂).mp hgt)).elim
      · obtain ⟨ξ, hξM, g, hgM, hg⟩ := hih y hy
        have hmem : ZFSet.pair ξ.toZFSet y ∈ F := (hFmem _ _).mpr ⟨ξ, hξM, g, hgM, hy, rfl, hg⟩
        exact ⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hδMem ξ).mp ⟨y, hmem⟩), hmem⟩
      · obtain ⟨ξ₁, _, f₁, _, hy₁, hx₁', hi₁⟩ := (hFmem _ _).mp h1
        obtain ⟨ξ₂, _, f₂, _, hy₂, hx₂', hi₂⟩ := (hFmem _ _).mp h2
        rw [hx₁', hx₂', Ordinal.toZFSet_mem_toZFSet_iff]
        exact (hmon y₁ hy₁ y₂ hy₂ ξ₁ ξ₂ f₁ f₂ hi₁ hi₂).symm
    exact ⟨δ, hM.dom_mem hFM hIso.2.1, F, hFM, hIso⟩
  exact hstep B hBM (fun _ h ↦ h) (fun _ _ _ hx _ ↦ hx) fun a ha ↦
    hwo.wf.induction (⟨a, ha⟩ : B) fun x ih ↦
      hstep (seg x.val) (hsegM x.val (htr.mem_of_mem hBM x.property)) (fun _ h ↦
          (ZFSet.mem_sep.mp h).1)
        (fun y hy z hz hzy ↦ ZFSet.mem_sep.mpr ⟨hz, htrR (x := ⟨z, hz⟩)
          (y := ⟨y, (ZFSet.mem_sep.mp hy).1⟩) (z := x) hzy (ZFSet.mem_sep.mp hy).2⟩)
        (fun y hy ↦ ih ⟨y, (ZFSet.mem_sep.mp hy).1⟩ (ZFSet.mem_sep.mp hy).2)

/-- **Hartogs's Theorem** inside any transitive `ZF` model `M`: for every `S ∈ M`, there exists
an ordinal `η` in `M` admitting no internal injection `η ↪ S` in `M`. -/
theorem IsZFModel.exists_hartogs_ord {M : ZFClass.{u}} (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ η : Ordinal.{u}, η.toZFSet ∈ M ∧ ¬ ∃ f ∈ M, ZFSet.IsZFInjection η.toZFSet S f := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let hcomp := hM.satisfiesComprehension
  let W := (S.powerset.sep (· ∈ M)).prod ((S.prod S).powerset.sep (· ∈ M))
  have hWM : W ∈ M := hrud.prod_mem (hM.satisfiesPowerset S hSM)
    (hM.satisfiesPowerset (S.prod S) (hrud.prod_mem hSM hSM))
  let HartogsRel : M → M → Prop := fun w ξ ↦
    (∃ A R f : M, w.val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val A.val R.val) ∨
    ((¬ ∃ A R f η : M, w.val = ZFSet.pair A.val R.val ∧
        ZFSet.IsZFOrdRelIso f.val η.val A.val R.val) ∧
      ξ.val = ∅)
  have hdIso := zfDef_isZFOrdRelIso.toIsDef hM
  have hdPair := zfDef_isPair.toIsDef hM
  have hdHas : IsDef M 1 (fun xs ↦ ∃ A R f η : M,
      (xs 0).val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val η.val A.val R.val) :=
    IsDef.congr (fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex
      ((hdPair.relabel ![3, 2, 4]).and (hdIso.relabel ![1, 0, 3, 2])))))
  have hdH : IsDef M 2 (fun xs ↦ HartogsRel (xs 0) (xs 1)) :=
    IsDef.congr (fun _ ↦ by
      simp only [HartogsRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    (IsDef.ex (IsDef.ex (IsDef.ex
      ((hdPair.relabel ![2, 1, 3]).and (hdIso.relabel ![0, 4, 2, 1]))))).or
      ((hdHas.relabel ![0]).not.and (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩))
  have huniq : ∀ w : M, w.val ∈ W → ∃! ξ : M, HartogsRel w ξ := fun w _ ↦ by
    by_cases h : ∃ A R f η : M, w.val = ZFSet.pair A.val R.val ∧
        ZFSet.IsZFOrdRelIso f.val η.val A.val R.val
    · obtain ⟨A, R, f, η, hw, hiso⟩ := h
      refine ⟨η, .inl ⟨A, R, f, hw, hiso⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A', R', f', hw', hiso'⟩ | ⟨hno, _⟩
      · obtain ⟨hA, hR⟩ := ZFSet.pair_injective (hw.symm.trans hw')
        rw [← hA, ← hR] at hiso'; exact Subtype.ext (hiso'.unique hiso).1
      · exact (hno ⟨A, R, f, η, hw, hiso⟩).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨h, rfl⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A, R, f, hw, hiso⟩ | ⟨_, h0⟩
      · exact (h ⟨A, R, f, ξ, hw, hiso⟩).elim
      · exact Subtype.ext h0
  obtain ⟨H, hHM, hH⟩ := hdH.replacement hM.satisfiesReplacement hWM huniq
  have hHord : ∀ z ∈ H, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, hrel⟩ := (hH z).mp hz
    rcases hrel with ⟨_, _, _, _, hiso⟩ | ⟨_, rfl⟩
    · exact hiso.1
    · exact Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0
  let U := H.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hHM
  have hUord : U.IsOrdinal := ZFSet.isOrdinal_sUnion hHord
  let η : Ordinal.{u} := U.rank + 1
  have hηM : η.toZFSet ∈ M := hM.add_one_toZFSet_mem (hUord.toZFSet_rank_eq.symm ▸ hUM)
  refine ⟨η, hηM, ?_⟩
  rintro ⟨g, hgM, hg⟩
  let A := S.sep (fun s ↦ ∃ α : M, α.val ∈ η.toZFSet ∧ ZFSet.pair α.val s ∈ g)
  have hAM : A ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsDef.ex ((IsDef.of_mem_const 0 ⟨_, hηM⟩).and
      (isDef_pairMem_const hM ⟨g, hgM⟩ 0 1))).sep_mem htr hcomp hSM
  let R := (S.prod S).sep (fun p ↦ ∃ a b α β : M,
    p = ZFSet.pair a.val b.val ∧ α.val ∈ η.toZFSet ∧ β.val ∈ η.toZFSet ∧ α.val ∈ β.val ∧
    ZFSet.pair α.val a.val ∈ g ∧ ZFSet.pair β.val b.val ∈ g)
  have hRM : R ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![3, 2, 4]).and <| (IsDef.of_mem_const 1 ⟨_, hηM⟩).and <|
      (IsDef.of_mem_const 0 ⟨_, hηM⟩).and <| (IsDef.of_mem 1 0).and <|
      (isDef_pairMem_const hM ⟨g, hgM⟩ 1 3).and
      (isDef_pairMem_const hM ⟨g, hgM⟩ 0 2))))).sep_mem htr hcomp (hrud.prod_mem hSM hSM)
  have hgIso : ZFSet.IsZFOrdRelIso g η.toZFSet A R := by
    refine ⟨ZFSet.isOrdinal_toZFSet η, ⟨fun p hp ↦ ?_, hg.1.2⟩,
      fun _ hv ↦ let ⟨_, u, hu, huv⟩ := ZFSet.mem_sep.mp hv; ⟨u.val, hu, huv⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.mem_sep.mpr
        ⟨hv, ⟨u, htr.mem_of_mem hηM hu⟩, hu, hp⟩⟩
    · rw [ZFSet.mem_sep]
      exact ⟨fun hlt ↦ ⟨ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.mem_sep.mp hv₁).1, (ZFSet.mem_sep.mp hv₂).1⟩,
          ⟨v₁, htr.mem_of_mem hAM hv₁⟩, ⟨v₂, htr.mem_of_mem hAM hv₂⟩,
          ⟨u₁, htr.mem_of_mem hηM hu₁⟩, ⟨u₂, htr.mem_of_mem hηM hu₂⟩,
          rfl, hu₁, hu₂, hlt, h1, h2⟩,
        fun ⟨_, a, b, α', β', hp, hα', hβ', hlt, ha, hb⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
          exact (hg.2 α'.val hα' u₁ hu₁ a.val ha h1) ▸ (hg.2 β'.val hβ' u₂ hu₂ b.val hb h2) ▸ hlt⟩
  have hηH : η.toZFSet ∈ H := (hH η.toZFSet).mpr
    ⟨hηM, ⟨ZFSet.pair A R, hrud.pair_mem hAM hRM⟩, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hAM⟩,
         ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hRM⟩⟩,
      .inl ⟨⟨A, hAM⟩, ⟨R, hRM⟩, ⟨g, hgM⟩, rfl, hgIso⟩⟩
  exact ZFSet.mem_irrefl U (by
    have h := ZFSet.mem_sUnion.mpr
      ⟨η.toZFSet, hηH, Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one U.rank)⟩
    rwa [hUord.toZFSet_rank_eq] at h)

/-- **Well-Ordering Theorem** inside any transitive `ZFC` model `M`: every set `S ∈ M` is in
internal bijection in `M` with some ordinal `α.toZFSet ∈ M`. -/
theorem IsZFCModel.exists_ord_bijection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet S f := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  obtain ⟨η, hηM, hno⟩ := hZF.exists_hartogs_ord hSM
  let P := (S.powerset.sep (· ∈ M)).sep (fun A ↦ A ≠ ∅)
  have hPM : P ∈ M := (IsDef.congr (fun _ ↦ by simp) <|
    (IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).sep_mem htr hcomp
      (hZF.satisfiesPowerset S hSM)
  obtain ⟨c, hcM, hcF, hcMem⟩ :=
    hM.satisfiesChoice P hPM (fun h ↦ (ZFSet.mem_sep.mp h).2 rfl)
  let rem : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦
    S.sep (fun s ↦ ¬ ∃ w ∈ u, ZFSet.pair w s ∈ g)
  have hdefNotMem : IsDef M 3 fun xs ↦ ¬ ∃ w ∈ (xs 1).val, ZFSet.pair w (xs 0).val ∈ (xs 2).val :=
    (IsDef.ex ((IsDef.of_mem 0 2).and ((zfDef_pairMem.toIsDef hZF).relabel ![0, 1, 3]))).not.congr
      fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact not_congr ⟨fun ⟨w, hwu, hws⟩ ↦ ⟨⟨w, htr.mem_of_mem (xs 1).property hwu⟩, hwu, hws⟩,
          fun ⟨w, hwu, hws⟩ ↦ ⟨w.val, hwu, hws⟩⟩
  have hdefNotMem' : IsDef M 3 fun xs ↦
      ¬ ∃ w ∈ ((xs ∘ Fin.succ) 0).val, ZFSet.pair w (xs 0).val ∈ ((xs ∘ Fin.succ) 1).val :=
    hdefNotMem.congr fun _ ↦ by
      simp only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hremM : ∀ u ∈ M, ∀ g ∈ M, rem u g ∈ M := fun u hu g hg ↦
    hZF.sep_mem_param hSM (P := fun ps s ↦ ¬ ∃ w ∈ (ps 0).val, ZFSet.pair w s ∈ (ps 1).val)
      hdefNotMem' ![⟨u, hu⟩, ⟨g, hg⟩]
  have hdefRem : IsDef M 3 fun xs ↦ (xs 0).val = rem (xs 1).val (xs 2).val :=
    (hZF.isDef_eq_sep hSM (P := fun ps s ↦ ¬ ∃ w ∈ (ps 0).val, ZFSet.pair w s ∈ (ps 1).val)
      hdefNotMem').congr fun _ ↦ by
      simp only [rem, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦
    if h : rem u g ∈ P then Classical.choose (hcF.2 (rem u g) h) else S
  have hstep_mem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦ by
    dsimp only [step]; split_ifs with h
    · exact pair_right_mem_of_isTransitive htr
        (htr.mem_of_mem hcM (Classical.choose_spec (hcF.2 (rem u g) h)).1)
    · exact hSM
  have hstep_def : IsDef M 3 (fun xs ↦ (xs 2).val = step (xs 0).val (xs 1).val) := by
    refine IsDef.congr (fun xs ↦ ?_) <|
      IsDef.ex ((hdefRem.relabel ![0, 1, 2]).and <|
        (((IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and (IsDef.of_const_eq 3 ⟨S, hSM⟩)).or
         (((IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).and
           (isDef_pairMem_const hZF ⟨c, hcM⟩ 0 3))))
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hremP : rem (xs 0).val (xs 1).val ∈ P ↔ rem (xs 0).val (xs 1).val ≠ ∅ := by
      simp only [P, ZFSet.mem_sep, ZFSet.mem_powerset]
      exact ⟨(·.2), fun hne ↦ ⟨⟨ZFSet.sep_subset, hremM _ (xs 0).property _ (xs 1).property⟩, hne⟩⟩
    constructor
    · intro hEq
      refine ⟨⟨rem (xs 0).val (xs 1).val, hremM _ (xs 0).property _ (xs 1).property⟩, rfl, ?_⟩
      dsimp only [step] at hEq; by_cases hp : rem (xs 0).val (xs 1).val ∈ P
      · simp only [hp, ↓reduceDIte] at hEq
        exact .inr ⟨hremP.mp hp, hEq ▸ (Classical.choose_spec (hcF.2 _ hp)).1⟩
      · simp only [hp, ↓reduceDIte] at hEq
        exact .inl ⟨not_not.mp (mt hremP.mpr hp), hEq⟩
    · rintro ⟨_, hw, ⟨h0, hS⟩ | ⟨hne, hmem⟩⟩
      · rw [hw] at h0; dsimp only [step]
        have hnot : rem (xs 0).val (xs 1).val ∉ P := mt hremP.mp (not_not.mpr h0)
        simp only [hnot, ↓reduceDIte]; exact hS
      · rw [hw] at hne hmem; dsimp only [step]
        have hp : rem (xs 0).val (xs 1).val ∈ P := hremP.mpr hne
        simp only [hp, ↓reduceDIte]
        exact (hcF.2 _ hp).unique hmem (Classical.choose_spec (hcF.2 _ hp)).1
  obtain ⟨hrecM, hrecDef⟩ := hZF.wfRecStep_mem_and_def hstep_mem hstep_def
  let f : Ordinal.{u} → ZFSet.{u} := fun β ↦ wfRecStep step β.toZFSet
  have hrem_f : ∀ β : Ordinal.{u}, ∀ s : ZFSet.{u},
      s ∈ rem β.toZFSet (ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
        {ZFSet.pair w.val (wfRecStep step w.val)}) ↔ s ∈ S ∧ ∀ γ < β, f γ ≠ s := fun β s ↦ by
    simp only [rem, ZFSet.mem_sep, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    refine and_congr_right fun _ ↦ ⟨fun h γ hγ hEq ↦ ?_, fun h ⟨w, hwβ, ⟨w', _⟩, hpeq⟩ ↦ ?_⟩
    · have hγm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ
      exact h ⟨γ.toZFSet, hγm, ⟨γ.toZFSet, ZFSet.subset_transitiveClosure _ hγm⟩,
        congrArg (ZFSet.pair γ.toZFSet) hEq.symm⟩
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
      obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwβ
      exact h γ hγβ rfl
  have hgraph_mem : ∀ A ∈ M, ∃ F ∈ M, ∀ p, p ∈ F ↔ ∃ u ∈ A, p = ZFSet.pair u (wfRecStep step u) :=
    fun A hAM ↦ by
      have hd : IsDef M 2 (fun xs ↦ (xs 1).val =
          ZFSet.pair (xs 0).val (wfRecStep step (xs 0).val)) :=
        IsDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun h ↦ ⟨⟨_, hrecM _ (xs 0).property⟩, rfl, h⟩, fun ⟨_, hv, hp⟩ ↦ hv ▸ hp⟩) <|
        IsDef.ex ((hrecDef.relabel ![1, 0]).and ((zfDef_isPair.toIsDef hZF).relabel ![1, 0, 2]))
      obtain ⟨F, hFM, hF⟩ := hd.replacement
        (P := fun u p ↦ p.val =
            ZFSet.pair u.val (wfRecStep step u.val)) hZF.satisfiesReplacement hAM
        (fun u _ ↦ ⟨⟨_, hrud.pair_mem u.property
            (hrecM _ u.property)⟩, rfl, fun _ h ↦ Subtype.ext h⟩)
      exact ⟨F, hFM, fun p ↦ (hF p).trans ⟨fun ⟨_, u, hu, hp⟩ ↦ ⟨u.val, hu, hp⟩,
        fun ⟨u, hu, hp⟩ ↦ let huM := htr.mem_of_mem hAM hu
          ⟨hp ▸ hrud.pair_mem huM (hrecM _ huM), ⟨u, huM⟩, hu, hp⟩⟩⟩
  have hf_cases : ∀ β < η, (rem β.toZFSet (ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
      {ZFSet.pair w.val (wfRecStep step w.val)}) = ∅ ∧ f β = S) ∨
      (f β ∈ S ∧ ∀ γ < β, f γ ≠ f β) := fun β hβη ↦ by
    let g := ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
      {ZFSet.pair w.val (wfRecStep step w.val)}
    have hβM := hZF.toZFSet_mem_of_le hηM hβη.le
    have hfEq : f β = step β.toZFSet g := wfRecStep_eq step β.toZFSet
    have hgM : g ∈ M := by
      obtain ⟨G, hGM, hG⟩ := hgraph_mem _ (hZF.transitiveClosure_mem hβM)
      exact (ZFSet.ext fun p ↦ by rw [hG, ZFSet.mem_iUnion]; exact
        ⟨fun ⟨⟨w, hw⟩, hp⟩ ↦ ⟨w, hw, ZFSet.mem_singleton.mp hp⟩,
         fun ⟨w, hw, hp⟩ ↦ ⟨⟨w, hw⟩, ZFSet.mem_singleton.mpr hp⟩⟩ : g = G) ▸ hGM
    by_cases h0 : rem β.toZFSet g = ∅
    · refine .inl ⟨h0, ?_⟩
      rw [hfEq]; dsimp only [step]
      have hnot : rem β.toZFSet g ∉ P := fun hp ↦ (ZFSet.mem_sep.mp hp).2 h0
      simp only [hnot, ↓reduceDIte]
    · have hp : rem β.toZFSet g ∈ P := ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hremM _ hβM _ hgM⟩, h0⟩
      have hmem : f β ∈ rem β.toZFSet g := by
        rw [hfEq]; dsimp only [step]; simp only [hp, ↓reduceDIte]
        exact hcMem _ hp _ (Classical.choose_spec (hcF.2 _ hp)).1
      exact .inr ((hrem_f β (f β)).mp hmem)
  obtain ⟨F, hFM, hF⟩ := hgraph_mem _ hηM
  have hFiff : ∀ p, p ∈ F ↔ ∃ β < η, p = ZFSet.pair β.toZFSet (f β) := fun p ↦
    (hF p).trans ⟨fun ⟨_, hu, hp⟩ ↦ let ⟨β, hβ, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
        ⟨β, hβ, hp.trans (by rw [← e])⟩,
      fun ⟨β, hβ, hp⟩ ↦ ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, hp⟩⟩
  have hInjOn : ∀ γ ≤ η, (∀ β < γ, f β ≠ S) →
      ZFSet.IsZFInjection γ.toZFSet S ((γ.toZFSet.prod S).sep (· ∈ F)) := fun γ hγη hnotS ↦ by
    refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ h1 h2 ↦ ?_⟩
    · obtain ⟨β, hβγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      rcases hf_cases β (hβγ.trans_le hγη) with ⟨_, hEq⟩ | ⟨hS, _⟩
      · exact (hnotS β hβγ hEq).elim
      · refine ⟨f β, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hS⟩,
            (hFiff _).mpr ⟨β, hβγ.trans_le hγη, rfl⟩⟩, fun y hy ↦ ?_⟩
        obtain ⟨_, _, hp⟩ := (hFiff _).mp (ZFSet.mem_sep.mp hy).2
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hp
        rw [h2, Ordinal.toZFSet_injective h1]
    · obtain ⟨β₁, hβ₁, hp1⟩ := (hFiff _).mp (ZFSet.mem_sep.mp h1).2
      obtain ⟨β₂, hβ₂, hp2⟩ := (hFiff _).mp (ZFSet.mem_sep.mp h2).2
      obtain ⟨ea1, eb1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ea2, eb2⟩ := ZFSet.pair_injective hp2
      have h12 : β₁ = β₂ := by
        rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
        · rcases hf_cases β₂ hβ₂ with ⟨_, hEq⟩ | ⟨_, hne⟩
          · exact (hnotS β₂ (Ordinal.toZFSet_mem_toZFSet_iff.mp (ea2 ▸ ha₂)) hEq).elim
          · exact (hne β₁ hlt (eb1.symm.trans eb2)).elim
        · rfl
        · rcases hf_cases β₁ hβ₁ with ⟨_, hEq⟩ | ⟨_, hne⟩
          · exact (hnotS β₁ (Ordinal.toZFSet_mem_toZFSet_iff.mp (ea1 ▸ ha₁)) hEq).elim
          · exact (hne β₂ hgt (eb2.symm.trans eb1)).elim
      exact ea1.trans ((congrArg Ordinal.toZFSet h12).trans ea2.symm)
  let Hit : Set Ordinal.{u} := {β : Ordinal.{u} | β < η ∧ f β = S}
  have hexHit : Hit.Nonempty := by
    by_contra hne
    exact hno ⟨(η.toZFSet.prod S).sep (· ∈ F),
      (IsDef.of_mem_const 0 ⟨F, hFM⟩).sep_mem htr hcomp (hrud.prod_mem hηM hSM),
      hInjOn η le_rfl fun β hβη hEq ↦ hne ⟨β, hβη, hEq⟩⟩
  let α : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) Hit hexHit
  obtain ⟨hαη, hfα⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) Hit hexHit
  have hαM := hZF.toZFSet_mem_of_le hηM hαη.le
  have heInj := hInjOn α hαη.le fun β hβα hEq ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Hit ⟨hβα.trans hαη, hEq⟩ hβα
  refine ⟨α, hαM, (α.toZFSet.prod S).sep (· ∈ F),
    (IsDef.of_mem_const 0 ⟨F, hFM⟩).sep_mem htr hcomp (hrud.prod_mem hαM hSM),
    heInj.1, heInj.2, fun s hs ↦ ?_⟩
  rcases hf_cases α hαη with ⟨h0, _⟩ | ⟨hS, _⟩
  · have hsNot : s ∉ rem α.toZFSet (ZFSet.iUnion fun w : α.toZFSet.transitiveClosure ↦
        {ZFSet.pair w.val (wfRecStep step w.val)}) := h0.symm ▸ ZFSet.notMem_empty s
    rw [hrem_f] at hsNot; push Not at hsNot
    obtain ⟨β, hβα, hβEq⟩ := hsNot hs
    exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, hs⟩,
        (hFiff _).mpr ⟨β, hβα.trans hαη, by rw [hβEq]⟩⟩⟩
  · exact (ZFSet.mem_irrefl S (hfα ▸ hS)).elim

/-- Internal definable choice from an ordinal surjection `F` onto `B` in `M`: selects a graph
`g ∈ M` uniformizing a total definable relation `R ⊆ A × B`. -/
theorem IsZFModel.exists_isFunc_of_ord_surj {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B F : ZFSet.{u}} {α : Ordinal.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hFM : F ∈ M)
    (hαM : α.toZFSet ∈ M)
    (hFuniq : ∀ β y₁ y₂, ZFSet.pair β y₁ ∈ F → ZFSet.pair β y₂ ∈ F → y₁ = y₂)
    (hFsurj : ∀ y ∈ B, ∃ β < α, ZFSet.pair β.toZFSet y ∈ F)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hdR : IsDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val))
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) :
    ∃ g ∈ M, ZFSet.IsFunc A B g ∧ ∀ a b, ZFSet.pair a b ∈ g → R a b := by
  let htr := hM.isTransitiveClass
  let g := (A.prod B).sep fun p ↦ ∃ a b β : M, p = ZFSet.pair a.val b.val ∧ a.val ∈ A ∧ b.val ∈ B ∧
    R a.val b.val ∧ β.val ∈ α.toZFSet ∧ ZFSet.pair β.val b.val ∈ F ∧
    ∀ γ : M, γ.val ∈ β.val → ∀ b' : M, b'.val ∈ B → ZFSet.pair γ.val b'.val ∈ F → ¬ R a.val b'.val
  have hgM : g ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      ((zfDef_isPair.toIsDef hM).relabel ![2, 1, 3]).and <|
      (IsDef.of_mem_const 2 ⟨A, hAM⟩).and <|
      (IsDef.of_mem_const 1 ⟨B, hBM⟩).and <|
      (hdR.relabel ![2, 1]).and <|
      (IsDef.of_mem_const 0 ⟨_, hαM⟩).and <|
      (isDef_pairMem_const hM ⟨F, hFM⟩ 0 1).and <|
      IsDef.all ((IsDef.of_mem 0 1).imp <| IsDef.all ((IsDef.of_mem_const 0 ⟨B, hBM⟩).imp <|
        (isDef_pairMem_const hM ⟨F, hFM⟩ 1 0).imp (hdR.relabel ![4, 0]).not))))).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hBM)
  refine ⟨g, hgM, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · let Sa : Set Ordinal.{u} := {β | β < α ∧ ∃ b ∈ B, R a b ∧ ZFSet.pair β.toZFSet b ∈ F}
    have hSne : Sa.Nonempty := let ⟨b, hbB, hab⟩ := htot a ha; let ⟨β, hβα, hβb⟩ := hFsurj b hbB
      ⟨β, hβα, b, hbB, hab, hβb⟩
    let β := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) Sa hSne
    obtain ⟨hβα, b, hbB, hab, hβb⟩ :=
      WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) Sa hSne
    have hβm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα
    have hmin : ∀ γ : M, γ.val ∈ β.toZFSet → ∀ b' : M, b'.val ∈ B → ZFSet.pair γ.val b'.val ∈ F →
        ¬ R a b'.val := fun γ hγ b' hb'B hγb' hab' ↦
      let ⟨δ, hδβ, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Sa
        ⟨hδβ.trans hβα, b'.val, hb'B, hab', hδEq ▸ hγb'⟩ hδβ
    refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hbB⟩,
        ⟨a, htr.mem_of_mem hAM ha⟩, ⟨b, htr.mem_of_mem hBM hbB⟩, ⟨_, htr.mem_of_mem hαM hβm⟩,
        rfl, ha, hbB, hab, hβm, hβb, hmin⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨_, a', b'', β', hpEq, _, hb''B, hab'', hβ'α, hβ'b'', hmin'⟩ := ZFSet.mem_sep.mp hb'
    obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hpEq
    rw [← haEq] at hab'' hmin'
    obtain ⟨δ, _, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ'α
    have hδβ : δ = β := by
      rcases lt_trichotomy δ β with hlt | hEq | hgt
      · exact (hmin β' (hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) b'' hb''B hβ'b'' hab'').elim
      · exact hEq
      · exact (hmin' ⟨_, htr.mem_of_mem hαM hβm⟩ (hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          ⟨b, htr.mem_of_mem hBM hbB⟩ hbB hβb hab).elim
    exact hbEq.trans (hFuniq β.toZFSet b''.val b ((hδβ ▸ hδEq) ▸ hβ'b'') hβb)
  · obtain ⟨_, a', b', _, hpEq, _, _, hab', _, _, _⟩ := ZFSet.mem_sep.mp hab
    obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hpEq
    exact haEq ▸ hbEq ▸ hab'

/-- Internal definable choice in a transitive `ZFC` model `M`: every total definable relation
`R ⊆ A × B` admits a uniformizing function `g ∈ M`. -/
theorem IsZFCModel.exists_isFunc_of_isDef_rel {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hdR : IsDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val))
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) :
    ∃ g ∈ M, ZFSet.IsFunc A B g ∧ ∀ a b, ZFSet.pair a b ∈ g → R a b := by
  obtain ⟨α, hαM, F, hFM, hF⟩ := hM.exists_ord_bijection hBM
  exact hM.isZFModel.exists_isFunc_of_ord_surj hAM hBM hFM hαM
    (fun β y₁ y₂ h1 h2 ↦ (hF.1.2 β (ZFSet.pair_mem_prod.mp (hF.1.1 h1)).1).unique h1 h2)
    (fun y hy ↦ let ⟨u, hu, huy⟩ := hF.2.2 y hy
      let ⟨β, hβα, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hu; ⟨β, hβα, hEq ▸ huy⟩) hdR htot

/-- Constructs an internal injection `A ↪ θ` in `M` from a definable total injective relation
between `A` and `θ.toZFSet`. -/
theorem IsZFModel.exists_isZFInjection_of_ord_rel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A : ZFSet.{u}} {θ : Ordinal.{u}} (hAM : A ∈ M) (hθM : θ.toZFSet ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hdR : IsDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val))
    (htot : ∀ a ∈ A, ∃ b ∈ θ.toZFSet, R a b)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ θ.toZFSet, R a₁ b → R a₂ b → a₁ = a₂) :
    ∃ f ∈ M, ZFSet.IsZFInjection A θ.toZFSet f := by
  have hid := zfId_isZFBijection θ.toZFSet
  obtain ⟨f, hfM, hf, hfR⟩ := hM.exists_isFunc_of_ord_surj hAM hθM (hM.zfId_mem hθM) hθM
    (fun β _ _ h1 h2 ↦ (hid.1.2 β (ZFSet.pair_mem_prod.mp (hid.1.1 h1)).1).unique h1 h2)
    (fun y hy ↦ let ⟨β, hβθ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hy
      ⟨β, hβθ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hEq ▸ hy, hy⟩, y, hy, by rw [hEq]⟩⟩)
    hdR htot
  exact ⟨f, hfM, hf, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
    hinj a₁ ha₁ a₂ ha₂ b (ZFSet.pair_mem_prod.mp (hf.1 h1)).2 (hfR _ _ h1) (hfR _ _ h2)⟩

end WellOrdering

section GenericChoice

/-- The Axiom of Choice holds in every generic extension `M.genericExtension G` of a transitive
`ZFC` model `M`. -/
theorem satisfiesChoice_genericExtension {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesChoice := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hN := isZFModel_genericExtension hZF hP hpM hleM honeM hG
  let hrudN := hN.isRudimentaryClosed
  let hsub := subset_genericExtension hZF honeM hG
  intro x hxN h0notx
  have hsuN : x.sUnion ∈ M.genericExtension G := hrudN.sUnion_mem hxN
  obtain ⟨τ, hτM, hτEq⟩ := mem_genericExtension_iff.mp hsuN
  let D := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  obtain ⟨α, hαM, e, heM, he⟩ := hM.exists_ord_bijection hDM
  have hdPair := zfDef_isPair.toIsDef hZF
  have hdCheck := (hZF.checkName_mem_and_def honeM).2
  have hdPN := isDef_pairName hZF honeM
  have hdefFdot : IsDef M 2 (fun xs ↦ ∃ β σ b pn : M,
      (xs 0).val = ZFSet.pair β.val σ.val ∧ b.val = ZFSet.checkName one β.val ∧
      pn.val = ZFSet.pairName one b.val σ.val ∧ (xs 1).val = ZFSet.pair pn.val one) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![3, 2, 4]).and <|
      (hdCheck.relabel ![3, 1]).and <|
      (hdPN.relabel ![1, 2, 0]).and
      ((hdPair.relabel ![1, 0, 2]).fix ⟨one, honeM⟩ |>.relabel ![0, 5]))))
  have huniqE : ∀ u : M, u.val ∈ e → ∃! v : M, ∃ β σ b pn : M,
      u.val = ZFSet.pair β.val σ.val ∧ b.val = ZFSet.checkName one β.val ∧
      pn.val = ZFSet.pairName one b.val σ.val ∧ v.val = ZFSet.pair pn.val one := fun u hu ↦ by
    obtain ⟨β, hβα, σ, hσD, huEq⟩ := ZFSet.mem_prod.mp (he.1.1 hu)
    have hβM := htr.mem_of_mem hαM hβα
    have hσM := htr.mem_of_mem hDM hσD
    have hbM := hZF.checkName_mem honeM hβM
    have hpnM := hrud.pairName_mem honeM hbM hσM
    refine ⟨⟨ZFSet.pair (ZFSet.pairName one (ZFSet.checkName one β) σ) one,
        hrud.pair_mem hpnM honeM⟩,
      ⟨⟨β, hβM⟩, ⟨σ, hσM⟩, ⟨_, hbM⟩, ⟨_, hpnM⟩, huEq, rfl, rfl, rfl⟩,
      fun v ⟨β', σ', b', pn', huEq', hb', hpn', hv'⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (huEq.symm.trans huEq')
    exact Subtype.ext (by dsimp only; rw [hv', hpn', hb'])
  obtain ⟨Fdot, hFdotM, hFdot⟩ := hdefFdot.replacement hZF.satisfiesReplacement heM huniqE
  let F := ZFSet.nameVal G Fdot
  have hFN : F ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨Fdot, hFdotM, rfl⟩
  have hFiff : ∀ β y, ZFSet.pair β y ∈ F ↔
      ∃ σ, ZFSet.pair β σ ∈ e ∧ ZFSet.nameVal G σ = y := fun β y ↦ by
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨π, q, _, hπq, hval⟩
      obtain ⟨_, u, hue, β', σ', b', pn', huEq, hb', hpn', hpEq⟩ := (hFdot _).mp hπq
      obtain ⟨hπEq, _⟩ := ZFSet.pair_injective hpEq
      rw [hπEq, hpn', hb', ZFSet.nameVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1] at hval
      obtain ⟨hβEq, hyEq⟩ := ZFSet.pair_injective hval
      exact ⟨σ'.val, hβEq.symm ▸ huEq ▸ hue, hyEq⟩
    · rintro ⟨σ, hβσ, rfl⟩
      have hβM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem heM hβσ)
      have hσM := pair_right_mem_of_isTransitive htr (htr.mem_of_mem heM hβσ)
      have hbM := hZF.checkName_mem honeM hβM
      have hpnM := hrud.pairName_mem honeM hbM hσM
      refine ⟨ZFSet.pairName one (ZFSet.checkName one β) σ, one, hG.2.1,
        (hFdot _).mpr ⟨hrud.pair_mem hpnM honeM, ⟨ZFSet.pair β σ, htr.mem_of_mem heM hβσ⟩, hβσ,
          ⟨β, hβM⟩, ⟨σ, hσM⟩, ⟨_, hbM⟩, ⟨_, hpnM⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [ZFSet.nameVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1]
  have hFuniq : ∀ β y₁ y₂, ZFSet.pair β y₁ ∈ F → ZFSet.pair β y₂ ∈ F → y₁ = y₂ :=
    fun β y₁ y₂ h1 h2 ↦ by
      obtain ⟨σ₁, he1, rfl⟩ := (hFiff β y₁).mp h1
      obtain ⟨σ₂, he2, rfl⟩ := (hFiff β y₂).mp h2
      rw [(he.1.2 β (ZFSet.pair_mem_prod.mp (he.1.1 he1)).1).unique he1 he2]
  have hFsurj : ∀ y ∈ x.sUnion, ∃ β < α, ZFSet.pair β.toZFSet y ∈ F := fun y hy ↦ by
    rw [← hτEq, ZFSet.mem_nameVal_iff] at hy
    obtain ⟨σ, p, _, hσp, rfl⟩ := hy
    obtain ⟨u, huα, huσ⟩ := he.2.2 σ (ZFSet.left_mem_sUnion_sUnion hσp)
    obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp huα
    exact ⟨β, hβα, (hFiff _ _).mpr ⟨σ, huσ, rfl⟩⟩
  obtain ⟨c, hcN, hcF, hcR⟩ := hN.exists_isFunc_of_ord_surj hxN hsuN hFN (hsub hαM) hFuniq hFsurj
    (R := fun a y ↦ y ∈ a) (IsDef.of_mem 1 0) fun a ha ↦ by
      have hne : ∃ y, y ∈ a := by
        by_contra! hemp
        exact h0notx ((ZFSet.ext fun z ↦ ⟨fun hz ↦ (hemp z hz).elim,
          fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩) ▸ ha)
      obtain ⟨y, hya⟩ := hne
      exact ⟨y, ZFSet.mem_sUnion.mpr ⟨a, ha, hya⟩, hya⟩
  exact ⟨c, hcN, hcF, fun a _ y hay ↦ hcR a y hay⟩

/-- Every generic extension `M.genericExtension G` of a transitive `ZFC` model `M` is a
transitive `ZFC` model. -/
theorem isZFCModel_genericExtension_proof {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFCModel :=
  ⟨isZFModel_genericExtension hM.isZFModel hP hpM hleM honeM hG,
   satisfiesChoice_genericExtension hM hP hpM hleM honeM hG⟩

end GenericChoice

end ZFClass

module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenCondensation
public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples

/-!
# Internal Cardinal-Injection Combinators in Inner Models of $\mathrm{ZFC}$

Develops `IsD0`-definable cardinal-injection combinators inside any transitive inner model `M`
of ZFC: inversion, composition, restriction, `∈`-collapse of subsets of ordinals, Gödel pairing
`κ × κ ↪ κ` for infinite `M`-cardinals `κ`, partial surjections via minimal ordinal preimages,
`finSeqs A ↪ o` via bounded running-fold codes, `M`-indexed unions via `M.SatisfiesChoice`, and
`ω * κ = κ` for internal successor cardinals `κ = M.innerModelOrdSucc α`.

## Main declarations
* `ZFSet.isD0_isZFInjection`, `ZFSet.exists_ord_relIso_eps`,
  `ZFSet.exists_isZFInjection_prod_self`, `ZFSet.exists_isZFInjection_finSeqs`,
  `ZFSet.exists_isZFInjection_sUnion_indexed`, `ZFSet.omega0_mul_innerModelOrdSucc_eq`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Internal Cardinal-Injection Combinators in Inner Models of $\mathrm{ZFC}$ -/

theorem zfId_mem_isZFBijection {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {A : ZFSet.{u}} (hAM : A ∈ M) :
    ∃ f ∈ M, IsZFBijection A A f ∧ ∀ a b, pair a b ∈ f ↔ a ∈ A ∧ a = b := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hP : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ ∃ a b, xs 0 = pair a b ∧ a = b) :=
    IsD0.bdEx_eq_pair 0 (IsD0.of_eq 0 1)
  let f : ZFSet.{u} := (prod A A).sep (fun p ↦ ∃ a b, p = pair a b ∧ a = b)
  have hfM : f ∈ M := hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
    (hrc.prod_mem hAM hAM) Fin.elim0
  have hmem : ∀ a b, pair a b ∈ f ↔ a ∈ A ∧ a = b := fun a b ↦ by
    simp only [f, mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, _⟩, a', b', hEq, rfl⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      exact ⟨ha, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨⟨ha, ha⟩, a, a, rfl, rfl⟩
  refine ⟨f, hfM, ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦
      ⟨a, (hmem a a).mpr ⟨ha, rfl⟩, fun b hb ↦ ((hmem a b).mp hb).2.symm⟩⟩,
    fun a₁ _ a₂ _ b h1 h2 ↦ ((hmem a₁ b).mp h1).2.trans ((hmem a₂ b).mp h2).2.symm,
    fun b hb ↦ ⟨b, hb, (hmem b b).mpr ⟨hb, rfl⟩⟩⟩, hmem⟩

theorem zfInv_mem_isZFBijection {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M)
    (hf : IsZFBijection A B f) :
    ∃ g ∈ M, IsZFBijection B A g ∧ ∀ a b, pair b a ∈ g ↔ pair a b ∈ f := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ b a, xs 0 = pair b a ∧ pair a b ∈ xs 1) :=
    IsD0.bdEx_eq_pair 0 (isD0_pair_mem.relabel ![1, 0, 3])
  let g : ZFSet.{u} := (prod B A).sep (fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f)
  have hgM : g ∈ M := hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
    (hrc.prod_mem hBM hAM) ![⟨f, hfM⟩]
  have hmem : ∀ a b, pair b a ∈ g ↔ pair a b ∈ f := fun a b ↦ by
    simp only [g, mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, b', a', hEq, hp⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      exact hp
    · intro hp
      have hpr := pair_mem_prod.mp (hf.1.1 hp)
      exact ⟨⟨hpr.2, hpr.1⟩, b, a, rfl, hp⟩
  refine ⟨g, hgM, ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun b hb ↦ ?_⟩, ?_, ?_⟩, hmem⟩
  · obtain ⟨a, ha, hp⟩ := hf.2.2 b hb
    exact ⟨a, (hmem a b).mpr hp, fun a' hp' ↦
      hf.2.1 a' (pair_mem_prod.mp (hf.1.1 ((hmem a' b).mp hp'))).1 a ha b
        ((hmem a' b).mp hp') hp⟩
  · intro b₁ _ b₂ _ a h1 h2
    have ha := (pair_mem_prod.mp (hf.1.1 ((hmem a b₁).mp h1))).1
    exact (hf.1.2 a ha).unique ((hmem a b₁).mp h1) ((hmem a b₂).mp h2)
  · intro a ha
    obtain ⟨b, hp, _⟩ := hf.1.2 a ha
    exact ⟨b, (pair_mem_prod.mp (hf.1.1 hp)).2, (hmem a b).mpr hp⟩

theorem zfComp_mem_isZFInjection {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {A B C f g : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M)
    (hfM : f ∈ M) (hgM : g ∈ M)
    (hf : IsZFInjection A B f) (hg : IsZFInjection B C g) :
    ∃ h ∈ M, IsZFInjection A C h ∧
      ∀ a c, pair a c ∈ h ↔ ∃ b ∈ B, pair a b ∈ f ∧ pair b c ∈ g := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hP : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∃ a c, xs 0 = pair a c ∧ ∃ b ∈ xs 1, pair a b ∈ xs 2 ∧ pair b c ∈ xs 3) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 3 <|
      (isD0_pair_mem.relabel ![1, 0, 5]).and (isD0_pair_mem.relabel ![0, 2, 6])
  let h : ZFSet.{u} := (prod A C).sep
    (fun p ↦ ∃ a c, p = pair a c ∧ ∃ b ∈ B, pair a b ∈ f ∧ pair b c ∈ g)
  have hhM : h ∈ M := hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
    (hrc.prod_mem hAM hCM) ![⟨B, hBM⟩, ⟨f, hfM⟩, ⟨g, hgM⟩]
  have hmem : ∀ a c, pair a c ∈ h ↔ ∃ b ∈ B, pair a b ∈ f ∧ pair b c ∈ g := fun a c ↦ by
    simp only [h, mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, a', c', hEq, b, hb, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      exact ⟨b, hb, h1, h2⟩
    · rintro ⟨b, hb, h1, h2⟩
      exact ⟨⟨(pair_mem_prod.mp (hf.1.1 h1)).1, (pair_mem_prod.mp (hg.1.1 h2)).2⟩,
        a, c, rfl, b, hb, h1, h2⟩
  refine ⟨h, hhM, ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ?_⟩, ?_⟩, hmem⟩
  · obtain ⟨b, hfb, hfbU⟩ := hf.1.2 a ha
    have hbB : b ∈ B := (pair_mem_prod.mp (hf.1.1 hfb)).2
    obtain ⟨c, hgc, hgcU⟩ := hg.1.2 b hbB
    refine ⟨c, (hmem a c).mpr ⟨b, hbB, hfb, hgc⟩, fun c' hc' ↦ ?_⟩
    obtain ⟨b', _, hfb', hgc'⟩ := (hmem a c').mp hc'
    have hbb : b' = b := hfbU b' hfb'
    exact hgcU c' (hbb ▸ hgc')
  · intro a₁ ha₁ a₂ ha₂ c h1 h2
    obtain ⟨b₁, hb₁, hf1, hg1⟩ := (hmem a₁ c).mp h1
    obtain ⟨b₂, hb₂, hf2, hg2⟩ := (hmem a₂ c).mp h2
    have hb : b₁ = b₂ := hg.2 b₁ hb₁ b₂ hb₂ c hg1 hg2
    exact hf.2 a₁ ha₁ a₂ ha₂ b₂ (hb ▸ hf1) hf2

theorem zfComp_mem_isZFBijection {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {A B C f g : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M)
    (hfM : f ∈ M) (hgM : g ∈ M)
    (hf : IsZFBijection A B f) (hg : IsZFBijection B C g) :
    ∃ h ∈ M, IsZFBijection A C h := by
  obtain ⟨h, hhM, hhInj, hmem⟩ :=
    zfComp_mem_isZFInjection hM hAM hBM hCM hfM hgM hf.isZFInjection hg.isZFInjection
  refine ⟨h, hhM, hhInj.1, hhInj.2, fun c hc ↦ ?_⟩
  obtain ⟨b, hbB, hgb⟩ := hg.2.2 c hc
  obtain ⟨a, haA, hfa⟩ := hf.2.2 b hbB
  exact ⟨a, haA, (hmem a c).mpr ⟨b, hbB, hfa, hgb⟩⟩

theorem zfRestrict_mem_isZFInjection {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {A B C f : ZFSet.{u}} (hAM : A ∈ M) (hCM : C ∈ M) (hfM : f ∈ M)
    (hAB : A ⊆ B) (hf : IsZFInjection B C f) :
    ∃ g ∈ M, IsZFInjection A C g := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ xs 1) := IsD0.of_mem 0 1
  let g : ZFSet.{u} := (prod A C).sep (fun p ↦ p ∈ f)
  have hgM : g ∈ M := hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
    (hrc.prod_mem hAM hCM) ![⟨f, hfM⟩]
  refine ⟨g, hgM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hfc, hfcU⟩ := hf.1.2 a (hAB ha)
    have hcC : c ∈ C := (pair_mem_prod.mp (hf.1.1 hfc)).2
    exact ⟨c, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, hcC⟩, hfc⟩,
      fun c' hc' ↦ hfcU c' (mem_sep.mp hc').2⟩
  · intro a₁ ha₁ a₂ ha₂ c h1 h2
    exact hf.2 a₁ (hAB ha₁) a₂ (hAB ha₂) c (mem_sep.mp h1).2 (mem_sep.mp h2).2

theorem isZFInjection_widen_codomain {A B C f : ZFSet.{u}}
    (hBC : B ⊆ C) (hf : IsZFInjection A B f) : IsZFInjection A C f :=
  ⟨⟨fun _ hp ↦ let ⟨_, ha, _, hb, hEq⟩ := mem_prod.mp (hf.1.1 hp)
      hEq ▸ pair_mem_prod.mpr ⟨ha, hBC hb⟩, hf.1.2⟩, hf.2⟩

/-- `IsZFInjection` is $\Delta_0$-definable. -/
theorem isD0_isZFInjection :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsZFInjection (xs 0) (xs 1) (xs 2)) := by
  have hEq : (fun xs : Fin 3 → ZFSet.{u} ↦ IsZFInjection (xs 0) (xs 1) (xs 2)) =
      (fun xs : Fin 3 → ZFSet.{u} ↦
        (∀ p ∈ xs 2, ∃ a ∈ xs 0, ∃ b ∈ xs 1, p = pair a b) ∧
        (∀ a ∈ xs 0, ∃ b ∈ xs 1, pair a b ∈ xs 2 ∧
          ∀ b' ∈ xs 1, pair a b' ∈ xs 2 → b' = b) ∧
        (∀ a₁ ∈ xs 0, ∀ a₂ ∈ xs 0, ∀ b ∈ xs 1,
          pair a₁ b ∈ xs 2 → pair a₂ b ∈ xs 2 → a₁ = a₂)) := by
    funext xs; apply propext
    rw [isZFInjection_iff]
    constructor
    · rintro ⟨⟨hsub, htot⟩, hinj⟩
      refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_,
        fun a₁ ha₁ a₂ ha₂ b _ h1 h2 ↦ hinj a₁ ha₁ a₂ ha₂ b h1 h2⟩
      · obtain ⟨a, ha, b, hb, hEq⟩ := mem_prod.mp (hsub hp)
        exact ⟨a, ha, b, hb, hEq⟩
      · obtain ⟨b, hpb, hbU⟩ := htot a ha
        exact ⟨b, (pair_mem_prod.mp (hsub hpb)).2, hpb, fun b' _ hpb' ↦ hbU b' hpb'⟩
    · rintro ⟨hsub, htot, hinj⟩
      have hprod : xs 2 ⊆ prod (xs 0) (xs 1) := fun p hp ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := hsub p hp
        exact pair_mem_prod.mpr ⟨ha, hb⟩
      refine ⟨⟨hprod, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
        hinj a₁ ha₁ a₂ ha₂ b (pair_mem_prod.mp (hprod h1)).2 h1 h2⟩
      obtain ⟨b, _, hpb, hbU⟩ := htot a ha
      exact ⟨b, hpb, fun b' hpb' ↦ hbU b' (pair_mem_prod.mp (hprod hpb')).2 hpb'⟩
  rw [hEq]
  refine (IsD0.bdAll 2 <| IsD0.bdEx 1 <| IsD0.bdEx 3 <| isD0_eq_pair.relabel ![2, 1, 0]).and <|
    (IsD0.bdAll 0 <| IsD0.bdEx 2 <| (isD0_pair_mem.relabel ![1, 0, 4]).and <|
      IsD0.bdAll 3 <| (isD0_pair_mem.relabel ![2, 0, 5]).imp (IsD0.of_eq 0 1)).and <|
    (IsD0.bdAll 0 <| IsD0.bdAll 1 <| IsD0.bdAll 3 <|
      (isD0_pair_mem.relabel ![2, 0, 5]).imp <|
        (isD0_pair_mem.relabel ![1, 0, 5]).imp (IsD0.of_eq 2 1))

/-- Every `M`-set `B ⊆ γ.toZFSet` of ordinals is order-isomorphic inside `M` (under `∈`) to a
unique von Neumann ordinal `ξ ≤ γ`. -/
theorem exists_ord_relIso_eps {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {γ : Ordinal.{u}} {B : ZFSet.{u}} (hBM : B ∈ M) (hBsub : B ⊆ γ.toZFSet) :
    ∃ ξ : Ordinal.{u}, ξ ≤ γ ∧ ∃ f ∈ M,
      IsZFOrdRelIso f ξ.toZFSet B ((prod B B).sep (fun p ↦ ∃ a b, p = pair a b ∧ a ∈ b)) := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hP : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ ∃ a b, xs 0 = pair a b ∧ a ∈ b) :=
    IsD0.bdEx_eq_pair 0 (IsD0.of_mem 0 1)
  let R : ZFSet.{u} := (prod B B).sep (fun p ↦ ∃ a b, p = pair a b ∧ a ∈ b)
  have hRM : R ∈ M := hP.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
    (hrc.prod_mem hBM hBM) Fin.elim0
  have hRiff : ∀ x y : B, pair x.val y.val ∈ R ↔ x.val ∈ y.val := fun x y ↦ by
    simp only [R, mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, a, b, hEq, hab⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      exact hab
    · intro hxy
      exact ⟨⟨x.property, y.property⟩, x.val, y.val, rfl, hxy⟩
  have hlt : ∀ x y : B, x.val ∈ y.val ↔ x.val.rank < y.val.rank := fun x y ↦ by
    have hx := (isOrdinal_toZFSet γ).mem (hBsub x.property)
    have hy := (isOrdinal_toZFSet γ).mem (hBsub y.property)
    rw [← Ordinal.toZFSet_mem_toZFSet_iff, hx.toZFSet_rank_eq, hy.toZFSet_rank_eq]
  have hwo : IsWellOrder B (fun x y : B ↦ pair x.val y.val ∈ R) := by
    refine @IsWellOrder.mk _ _ ⟨fun x y h1 h2 ↦ Subtype.ext ?_⟩
      (Subrelation.wf (r := InvImage (· < ·) (fun z : B ↦ z.val.rank))
        (fun h ↦ (hlt _ _).mp ((hRiff _ _).mp h)) (InvImage.wf _ wellFounded_lt))
    have hEq : x.val.rank = y.val.rank := le_antisymm
      (not_lt.mp fun h ↦ h2 ((hRiff y x).mpr ((hlt y x).mpr h)))
      (not_lt.mp fun h ↦ h1 ((hRiff x y).mpr ((hlt x y).mpr h)))
    have hx := (isOrdinal_toZFSet γ).mem (hBsub x.property)
    have hy := (isOrdinal_toZFSet γ).mem (hBsub y.property)
    rw [← hx.toZFSet_rank_eq, ← hy.toZFSet_rank_eq, hEq]
  obtain ⟨ξ, f, hfM, hf⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hM hBM hRM hwo
  have hmono : ∀ ζ : Ordinal.{u}, ζ < ξ → ∀ v ∈ B, pair ζ.toZFSet v ∈ f → ζ ≤ v.rank := by
    intro ζ
    induction ζ using WellFoundedLT.induction with
    | ind ζ ih =>
      intro hζξ v hvB hpv
      refine le_of_forall_lt fun η hηζ ↦ ?_
      have hηξ : η < ξ := hηζ.trans hζξ
      obtain ⟨w, hpw, _⟩ := hf.2.1.2 η.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ)
      have hwB : w ∈ B := (pair_mem_prod.mp (hf.2.1.1 hpw)).2
      have hle : η ≤ w.rank := ih η hηζ hηξ w hwB hpw
      have hwv : pair w v ∈ R :=
        (hf.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ)
          _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζξ) w hwB v hvB hpw hpv).mp
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηζ)
      exact hle.trans_lt ((hlt ⟨w, hwB⟩ ⟨v, hvB⟩).mp ((hRiff ⟨w, hwB⟩ ⟨v, hvB⟩).mp hwv))
  have hξγ : ξ ≤ γ := by
    refine le_of_forall_lt fun ζ hζξ ↦ ?_
    obtain ⟨v, hpv, _⟩ := hf.2.1.2 ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζξ)
    have hvB : v ∈ B := (pair_mem_prod.mp (hf.2.1.1 hpv)).2
    have hvrk : v.rank < γ := by
      have hvγ := hBsub hvB
      simpa using rank_lt_of_mem hvγ
    exact (hmono ζ hζξ v hvB hpv).trans_lt hvrk
  exact ⟨ξ, hξγ, f, hfM, hf⟩

theorem not_exists_isZFInjection_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {κ β : Ordinal.{u}}
    (hκ : M.IsInnerModelCardinal κ) (hβ : β < κ) :
    ¬ ∃ f ∈ M, IsZFInjection κ.toZFSet β.toZFSet f := by
  rintro ⟨f, hfM, hf⟩
  have htr := hM.isInnerModel.isTransitiveClass
  have hord := hM.isInnerModel.toZFSet_mem
  have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ ∃ a ∈ xs 1, pair a (xs 0) ∈ xs 2) :=
    IsD0.bdEx 1 (isD0_pair_mem.relabel ![0, 1, 3])
  let B : ZFSet.{u} := β.toZFSet.sep (fun b ↦ ∃ a ∈ κ.toZFSet, pair a b ∈ f)
  have hBM : B ∈ M := hP.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
    (hord β) ![⟨κ.toZFSet, hord κ⟩, ⟨f, hfM⟩]
  have hBsub : B ⊆ β.toZFSet := fun _ hb ↦ (mem_sep.mp hb).1
  obtain ⟨ξ, hξβ, g, hgM, hg⟩ := exists_ord_relIso_eps hM hBM hBsub
  have hfBij : IsZFBijection κ.toZFSet B f := by
    refine ⟨⟨fun p hp ↦ ?_, hf.1.2⟩, hf.2, fun b hb ↦ (mem_sep.mp hb).2⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (hf.1.1 hp)
    exact pair_mem_prod.mpr ⟨ha, mem_sep.mpr ⟨hb, a, ha, hp⟩⟩
  obtain ⟨fInv, hfInvM, hfInv, _⟩ := zfInv_mem_isZFBijection hM.isInnerModel (hord κ) hBM hfM hfBij
  obtain ⟨h, hhM, hh⟩ := zfComp_mem_isZFBijection hM.isInnerModel (hord ξ) hBM (hord κ)
    hgM hfInvM hg.isZFBijection hfInv
  exact (ZFClass.isInnerModelCardinal_iff.mp hκ).2 ξ (hξβ.trans_lt hβ) ⟨h, hhM, hh⟩

private lemma exists_isInnerModelCardinal_bij {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    (δ : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, θ ≤ δ ∧ M.IsInnerModelCardinal θ ∧
      ∃ e ∈ M, IsZFBijection θ.toZFSet δ.toZFSet e := by
  have hord := hM.isInnerModel.toZFSet_mem
  let S : Set Ordinal.{u} := {γ | ∃ e ∈ M, IsZFBijection γ.toZFSet δ.toZFSet e}
  have hδS : δ ∈ S := by
    obtain ⟨idδ, hidM, hid, _⟩ := zfId_mem_isZFBijection hM.isInnerModel (hord δ)
    exact ⟨idδ, hidM, hid⟩
  let θ : Ordinal.{u} := sInf S
  have hθS : θ ∈ S := csInf_mem ⟨δ, hδS⟩
  have hθδ : θ ≤ δ := csInf_le' hδS
  obtain ⟨e, heM, he⟩ := hθS
  refine ⟨θ, hθδ, ZFClass.isInnerModelCardinal_iff.mpr ⟨hord θ, fun β hβ ⟨g, hgM, hg⟩ ↦ ?_⟩,
    e, heM, he⟩
  obtain ⟨h, hhM, hh⟩ :=
    zfComp_mem_isZFBijection hM.isInnerModel (hord β) (hord θ) (hord δ) hgM heM hg he
  exact hβ.not_ge (csInf_le' ⟨h, hhM, hh⟩)

theorem exists_isZFInjection_of_lt_innerModelOrdSucc {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {α β : Ordinal.{u}} (hβ : β < M.innerModelOrdSucc α) :
    ∃ f ∈ M, IsZFInjection β.toZFSet α.toZFSet f := by
  have hord := hM.isInnerModel.toZFSet_mem
  obtain ⟨θ, hθβ, hθC, e, heM, he⟩ := exists_isInnerModelCardinal_bij hM β
  have hθα : θ ≤ α := by
    by_contra hlt
    exact hβ.not_ge
      ((ZFClass.innerModelOrdSucc_le_of_isInnerModelCardinal hord (lt_of_not_ge hlt) hθC).trans hθβ)
  obtain ⟨eInv, heInvM, heInv, _⟩ :=
    zfInv_mem_isZFBijection hM.isInnerModel (hord θ) (hord β) heM he
  refine ⟨eInv, heInvM, isZFInjection_widen_codomain ?_ heInv.isZFInjection⟩
  intro x hx
  obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hθα)

/-- Gödel pairing in an inner model of ZFC: every infinite `M`-cardinal `κ` satisfies
`κ × κ ↪ κ` inside `M`. -/
theorem exists_isZFInjection_prod_self {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ π ∈ M, IsZFInjection (prod κ.toZFSet κ.toZFSet) κ.toZFSet π := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    have htr := hM.isInnerModel.isTransitiveClass
    have hrc := hM.isInnerModel.isRudimentaryClosed
    have hord := hM.isInnerModel.toZFSet_mem
    let P : ZFSet.{u} := prod κ.toZFSet κ.toZFSet
    have hPM : P ∈ M := hrc.prod_mem (hord κ) (hord κ)
    let mlt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a₁ b₁ a₂ b₂ ↦
      (a₁ ∈ a₂ ∨ a₁ ∈ b₂) ∧ (b₁ ∈ a₂ ∨ b₁ ∈ b₂)
    let glt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a₁ b₁ a₂ b₂ ↦
      mlt a₁ b₁ a₂ b₂ ∨
        (¬ mlt a₁ b₁ a₂ b₂ ∧ ¬ mlt a₂ b₂ a₁ b₁ ∧ (a₁ ∈ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ b₂)))
    have hD0mlt : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ mlt (xs 0) (xs 1) (xs 2) (xs 3)) :=
      ((IsD0.of_mem 0 2).or (IsD0.of_mem 0 3)).and ((IsD0.of_mem 1 2).or (IsD0.of_mem 1 3))
    have hD0glt : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ glt (xs 0) (xs 1) (xs 2) (xs 3)) :=
      hD0mlt.or (hD0mlt.not.and ((hD0mlt.relabel ![2, 3, 0, 1]).not.and
        ((IsD0.of_mem 0 2).or ((IsD0.of_eq 0 2).and (IsD0.of_mem 1 3)))))
    have hD0R : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦
        ∃ p₁ p₂, xs 0 = pair p₁ p₂ ∧ ∃ a₁ b₁, p₁ = pair a₁ b₁ ∧
          ∃ a₂ b₂, p₂ = pair a₂ b₂ ∧ glt a₁ b₁ a₂ b₂) :=
      IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 3 <|
        hD0glt.relabel ![2, 3, 0, 1]
    let R : ZFSet.{u} := (prod P P).sep (fun q ↦
      ∃ p₁ p₂, q = pair p₁ p₂ ∧ ∃ a₁ b₁, p₁ = pair a₁ b₁ ∧
        ∃ a₂ b₂, p₂ = pair a₂ b₂ ∧ glt a₁ b₁ a₂ b₂)
    have hRM : R ∈ M := hD0R.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
      (hrc.prod_mem hPM hPM) Fin.elim0
    classical
    let key : ZFSet.{u} → Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} := fun p ↦
      if h : ∃ a b, p = pair a b then
        toLex (max (Classical.choose h).rank (Classical.choose (Classical.choose_spec h)).rank,
          toLex ((Classical.choose h).rank, (Classical.choose (Classical.choose_spec h)).rank))
      else toLex (0, toLex (0, 0))
    have hkey : ∀ a b, key (pair a b) = toLex (max a.rank b.rank, toLex (a.rank, b.rank)) := by
      intro a b
      have hex : ∃ x y, pair a b = pair x y := ⟨a, b, rfl⟩
      simp only [key, hex, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := pair_injective (Classical.choose_spec (Classical.choose_spec hex))
      rw [congrArg rank h1.symm, congrArg rank h2.symm]
    have hltκ : ∀ u v, u ∈ κ.toZFSet → v ∈ κ.toZFSet → (u ∈ v ↔ u.rank < v.rank) := by
      intro u v hu hv
      rw [← Ordinal.toZFSet_mem_toZFSet_iff,
        ((isOrdinal_toZFSet κ).mem hu).toZFSet_rank_eq,
        ((isOrdinal_toZFSet κ).mem hv).toZFSet_rank_eq]
    have hRiff : ∀ p₁ p₂ : P, pair p₁.val p₂.val ∈ R ↔ key p₁.val < key p₂.val := fun p₁ p₂ ↦ by
      obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := mem_prod.mp p₁.property
      obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ := mem_prod.mp p₂.property
      have hmlt_iff : ∀ x₁ y₁ x₂ y₂, x₁ ∈ κ.toZFSet → y₁ ∈ κ.toZFSet →
          x₂ ∈ κ.toZFSet → y₂ ∈ κ.toZFSet →
          (mlt x₁ y₁ x₂ y₂ ↔ max x₁.rank y₁.rank < max x₂.rank y₂.rank) := by
        intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
        rw [max_lt_iff, lt_max_iff, lt_max_iff]
        simp only [mlt, hltκ _ _ hx₁ hx₂, hltκ _ _ hx₁ hy₂, hltκ _ _ hy₁ hx₂, hltκ _ _ hy₁ hy₂]
      have hglt_iff : glt a₁ b₁ a₂ b₂ ↔ key (pair a₁ b₁) < key (pair a₂ b₂) := by
        have heq : a₁ = a₂ ↔ a₁.rank = a₂.rank := ⟨congrArg rank, fun h ↦ by
          rw [← ((isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
            ← ((isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq, h]⟩
        rw [hkey, hkey, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
        simp only [glt, hmlt_iff _ _ _ _ ha₁ hb₁ ha₂ hb₂, hmlt_iff _ _ _ _ ha₂ hb₂ ha₁ hb₁,
          hltκ _ _ ha₁ ha₂, hltκ _ _ hb₁ hb₂, heq, ofLex_toLex, not_lt]
        exact or_congr_right
          (and_assoc.symm.trans (and_congr_left fun _ ↦ and_comm.trans le_antisymm_iff.symm))
      rw [hp₁, hp₂, ← hglt_iff]
      simp only [R, P, mem_sep, pair_mem_prod]
      constructor
      · rintro ⟨_, q₁, q₂, hEq, x₁, y₁, h1, x₂, y₂, h2, hg⟩
        obtain ⟨e1, e2⟩ := pair_injective hEq
        obtain ⟨ea1, eb1⟩ := pair_injective (e1.trans h1)
        obtain ⟨ea2, eb2⟩ := pair_injective (e2.trans h2)
        exact ea1 ▸ eb1 ▸ ea2 ▸ eb2 ▸ hg
      · intro hg
        exact ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, pair a₁ b₁, pair a₂ b₂, rfl, a₁, b₁, rfl, a₂, b₂, rfl, hg⟩
    have hwo : IsWellOrder P (fun p₁ p₂ : P ↦ pair p₁.val p₂.val ∈ R) :=
      @IsWellOrder.mk _ _ ⟨fun p₁ p₂ h1 h2 ↦ Subtype.ext <| by
        have hEq : key p₁.val = key p₂.val := le_antisymm
          (not_lt.mp fun h ↦ h2 ((hRiff p₂ p₁).mpr h))
          (not_lt.mp fun h ↦ h1 ((hRiff p₁ p₂).mpr h))
        obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := mem_prod.mp p₁.property
        obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ := mem_prod.mp p₂.property
        rw [hp₁, hp₂, hkey, hkey] at hEq
        have haEq : a₁.rank = a₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).1) hEq
        have hbEq : b₁.rank = b₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).2) hEq
        rw [hp₁, hp₂, ← ((isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
          ← ((isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq,
          ← ((isOrdinal_toZFSet κ).mem hb₁).toZFSet_rank_eq,
          ← ((isOrdinal_toZFSet κ).mem hb₂).toZFSet_rank_eq, haEq, hbEq]⟩
        (Subrelation.wf (r := InvImage (· < ·) (fun p : P ↦ key p.val))
          (fun h ↦ (hRiff _ _).mp h) (InvImage.wf _ wellFounded_lt))
    obtain ⟨ξ, e, heM, he⟩ :=
      PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hM hPM hRM hwo
    have hξle : ξ ≤ κ := by
      by_contra hlt
      have hκξ : κ < ξ := lt_of_not_ge hlt
      obtain ⟨q, hκq, _⟩ := he.2.1.2 κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
      have hqP := (pair_mem_prod.mp (he.2.1.1 hκq)).2
      obtain ⟨a, ha, b, hb, hqEq⟩ := mem_prod.mp hqP
      let δ : Ordinal.{u} := max a.rank b.rank + 1
      have hδκ : δ < κ :=
        (PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal hM hω hκ).succ_lt
        (max_lt (by simpa using rank_lt_of_mem ha) (by simpa using rank_lt_of_mem hb))
      have htrξ : ∀ {u}, u ∈ κ.toZFSet → u ∈ ξ.toZFSet := fun hu ↦
        (isOrdinal_toZFSet ξ).isTransitive.mem_trans hu (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
      have heDom : ∀ u ∈ κ.toZFSet, ∃ x ∈ δ.toZFSet, ∃ y ∈ δ.toZFSet,
          pair u (pair x y) ∈ e := fun u hu ↦ by
        obtain ⟨v, huv, _⟩ := he.2.1.2 u (htrξ hu)
        have hvP := (pair_mem_prod.mp (he.2.1.1 huv)).2
        have hltK : key v < key q := (hRiff ⟨v, hvP⟩ ⟨q, hqP⟩).mp <|
          (he.2.2.2 u (htrξ hu) κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
            v hvP q hqP huv hκq).mp hu
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hvP
        rw [hqEq, hkey, hkey, Prod.Lex.lt_iff] at hltK
        have hmle := hltK.elim le_of_lt fun ⟨h, _⟩ ↦ le_of_eq h
        exact ⟨x, ((isOrdinal_toZFSet κ).mem hx).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_left _ _).trans hmle |>.trans_lt (lt_add_one _)),
          y, ((isOrdinal_toZFSet κ).mem hy).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_right _ _).trans hmle |>.trans_lt (lt_add_one _)), huv⟩
      by_cases hδom : δ < Ordinal.omega0
      · have hδf : δ.toZFSet.card < ℵ₀ := by
          obtain ⟨n, hδn⟩ := Ordinal.lt_omega0.mp hδom
          rw [hδn]; simp [Cardinal.natCast_lt_aleph0]
        have hle : κ.toZFSet.card ≤ δ.toZFSet.card * δ.toZFSet.card := by
          rw [← Cardinal.lift_le.{u + 1}, Cardinal.lift_mul, ← cardinalMk_coe_sort,
            ← cardinalMk_coe_sort]
          simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_le_of_injective
            (f := fun u : κ.toZFSet ↦ ((⟨(heDom u.val u.property).choose,
                (heDom u.val u.property).choose_spec.1⟩,
              ⟨(heDom u.val u.property).choose_spec.2.choose,
                (heDom u.val u.property).choose_spec.2.choose_spec.1⟩) : δ.toZFSet × δ.toZFSet))
            fun u₁ u₂ hEq ↦ Subtype.ext <| he.isZFBijection.2.1 u₁.val (htrξ u₁.property) u₂.val
                (htrξ u₂.property)
              _ (heDom u₁.val u₁.property).choose_spec.2.choose_spec.2
              ((congrArg₂ pair (congrArg (fun t ↦ t.1.val) hEq)
                (congrArg (fun t ↦ t.2.val) hEq)) ▸
                    (heDom u₂.val u₂.property).choose_spec.2.choose_spec.2)
        exact (hle.trans_lt (Cardinal.mul_lt_aleph0 hδf hδf)).not_ge
          (by simpa using Ordinal.card_le_card hω : ℵ₀ ≤ κ.toZFSet.card)
      · obtain ⟨θ, hθδ, hθC, g, hgM, hg⟩ := exists_isInnerModelCardinal_bij hM δ
        have hθom : Ordinal.omega0 ≤ θ := by
          by_contra hltθ
          obtain ⟨n, hθn⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hltθ)
          have hfin : θ.toZFSet.card < ℵ₀ := by rw [hθn]; simp [Cardinal.natCast_lt_aleph0]
          exact hfin.not_ge <|
            (by simpa using Ordinal.card_le_card (not_lt.mp hδom) : ℵ₀ ≤ δ.toZFSet.card).trans_eq
              (card_eq_of_isZFBijection hg).symm
        obtain ⟨πθ, hπθM, hπθ⟩ := ih θ (hθδ.trans_lt hδκ) hθom hθC
        let Dδ : ZFSet.{u} := prod δ.toZFSet δ.toZFSet
        let Dθ : ZFSet.{u} := prod θ.toZFSet θ.toZFSet
        have hDδM : Dδ ∈ M := hrc.prod_mem (hord δ) (hord δ)
        have hDθM : Dθ ∈ M := hrc.prod_mem (hord θ) (hord θ)
        have hD0F : IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
            ∃ u w, xs 0 = pair u w ∧ ∃ q1 ∈ xs 1, pair u q1 ∈ xs 4 ∧
              ∃ x y, q1 = pair x y ∧ ∃ a ∈ xs 3, ∃ b ∈ xs 3,
                pair a x ∈ xs 5 ∧ pair b y ∈ xs 5 ∧
                ∃ q2 ∈ xs 2, q2 = pair a b ∧ pair q2 w ∈ xs 6) :=
          IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 3 <| (isD0_pair_mem.relabel ![1, 0, 7]).and <|
            IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 8 <| IsD0.bdEx 9 <|
              (isD0_pair_mem.relabel ![1, 2, 12]).and <| (isD0_pair_mem.relabel ![0, 3, 12]).and <|
                IsD0.bdEx 9 <| (isD0_eq_pair.relabel ![0, 2, 1]).and
                  (isD0_pair_mem.relabel ![0, 7, 14])
        let F : ZFSet.{u} := (prod κ.toZFSet θ.toZFSet).sep (fun p ↦
          ∃ u w, p = pair u w ∧ ∃ q1 ∈ Dδ, pair u q1 ∈ e ∧
            ∃ x y, q1 = pair x y ∧ ∃ a ∈ θ.toZFSet, ∃ b ∈ θ.toZFSet,
              pair a x ∈ g ∧ pair b y ∈ g ∧
              ∃ q2 ∈ Dθ, q2 = pair a b ∧ pair q2 w ∈ πθ)
        have hFM : F ∈ M := hD0F.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
          (hrc.prod_mem (hord κ) (hord θ))
          ![⟨Dδ, hDδM⟩, ⟨Dθ, hDθM⟩, ⟨θ.toZFSet, hord θ⟩, ⟨e, heM⟩, ⟨g, hgM⟩, ⟨πθ, hπθM⟩]
        refine not_exists_isZFInjection_of_isInnerModelCardinal hM hκ (hθδ.trans_lt hδκ)
          ⟨F, hFM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ w h1 h2 ↦ ?_⟩
        · obtain ⟨x0, hx0, y0, hy0, huxy⟩ := heDom u hu
          obtain ⟨a0, ha0, hax0⟩ := hg.2.2 x0 hx0
          obtain ⟨b0, hb0, hby0⟩ := hg.2.2 y0 hy0
          obtain ⟨w, habw, habwU⟩ := hπθ.1.2 (pair a0 b0) (pair_mem_prod.mpr ⟨ha0, hb0⟩)
          have hw : w ∈ θ.toZFSet := (pair_mem_prod.mp (hπθ.1.1 habw)).2
          refine ⟨w, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, hw⟩, u, w, rfl, pair x0 y0,
              pair_mem_prod.mpr ⟨hx0, hy0⟩, huxy, x0, y0, rfl, a0, ha0, b0, hb0, hax0, hby0,
              pair a0 b0, pair_mem_prod.mpr ⟨ha0, hb0⟩, rfl, habw⟩, fun w' hw' ↦ ?_⟩
          obtain ⟨_, u', w'', hEq, q1, _, huq1, x', y', hq1, a', ha', b', hb', hax', hby',
            q2, _, hq2, hq2w'⟩ := mem_sep.mp hw'
          obtain ⟨rfl, rfl⟩ := pair_injective hEq
          have hqEq' : q1 = pair x0 y0 := (he.2.1.2 u (htrξ hu)).unique huq1 huxy
          obtain ⟨rfl, rfl⟩ := pair_injective (hqEq'.symm.trans hq1)
          have haEq : a' = a0 := hg.2.1 a' ha' a0 ha0 x0 hax' hax0
          have hbEq : b' = b0 := hg.2.1 b' hb' b0 hb0 y0 hby' hby0
          exact habwU w' (haEq ▸ hbEq ▸ hq2 ▸ hq2w')
        · obtain ⟨_, u1', w1', hEq1, q1, _, hu1q1, x1, y1, hq1, a1, ha1, b1, hb1, ha1x1, hb1y1,
            q2, hq2D, hq2, hq2w⟩ := mem_sep.mp h1
          obtain ⟨_, u2', w2', hEq2, q1', _, hu2q1', x2, y2, hq1', a2, ha2, b2, hb2, ha2x2, hb2y2,
            q2', hq2'D, hq2', hq2'w⟩ := mem_sep.mp h2
          obtain ⟨rfl, rfl⟩ := pair_injective hEq1
          obtain ⟨rfl, rfl⟩ := pair_injective hEq2
          have hq2Eq : q2 = q2' := hπθ.2 q2 hq2D q2' hq2'D w hq2w hq2'w
          obtain ⟨rfl, rfl⟩ := pair_injective (hq2.symm.trans (hq2Eq.trans hq2'))
          have hxEq : x1 = x2 := (hg.1.2 a1 ha1).unique ha1x1 ha2x2
          have hyEq : y1 = y2 := (hg.1.2 b1 hb1).unique hb1y1 hb2y2
          exact he.isZFBijection.2.1 u₁ (htrξ hu₁) u₂ (htrξ hu₂) q1 hu1q1
            (hq1.symm ▸ hxEq ▸ hyEq ▸ hq1' ▸ hu2q1')
    obtain ⟨eInv, heInvM, heInv, _⟩ :=
      zfInv_mem_isZFBijection hM.isInnerModel (hord ξ) hPM heM he.isZFBijection
    refine ⟨eInv, heInvM, isZFInjection_widen_codomain ?_ heInv.isZFInjection⟩
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hξle)

theorem exists_isZFInjection_prod {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {α A B : ZFSet.{u}} {o : Ordinal.{u}} (hαEq : α = o.toZFSet)
    (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    (hAM : A ∈ M) (hBM : B ∈ M)
    (hf : ∃ f ∈ M, IsZFInjection A α f) (hg : ∃ g ∈ M, IsZFInjection B α g) :
    ∃ h ∈ M, IsZFInjection (prod A B) α h := by
  subst hαEq
  obtain ⟨f, hfM, hf⟩ := hf
  obtain ⟨g, hgM, hg⟩ := hg
  obtain ⟨π, hπM, hπ⟩ := exists_isZFInjection_prod_self hM hω ho
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hord := hM.isInnerModel.toZFSet_mem
  have hD0 : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      ∃ q w, xs 0 = pair q w ∧ ∃ a b, q = pair a b ∧
        ∃ u ∈ xs 1, ∃ v ∈ xs 1, pair a u ∈ xs 3 ∧ pair b v ∈ xs 4 ∧
          ∃ r ∈ xs 2, r = pair u v ∧ pair r w ∈ xs 5) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 5 <| IsD0.bdEx 6 <|
      (isD0_pair_mem.relabel ![2, 1, 9]).and <| (isD0_pair_mem.relabel ![3, 0, 10]).and <|
        IsD0.bdEx 8 <| (isD0_eq_pair.relabel ![0, 2, 1]).and (isD0_pair_mem.relabel ![0, 6, 12])
  let Pα := prod o.toZFSet o.toZFSet
  let h : ZFSet.{u} := (prod (prod A B) o.toZFSet).sep (fun p ↦
    ∃ q w, p = pair q w ∧ ∃ a b, q = pair a b ∧
      ∃ u ∈ o.toZFSet, ∃ v ∈ o.toZFSet, pair a u ∈ f ∧ pair b v ∈ g ∧
        ∃ r ∈ Pα, r = pair u v ∧ pair r w ∈ π)
  have hhM : h ∈ M := hD0.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
    (hrc.prod_mem (hrc.prod_mem hAM hBM) (hord o))
    ![⟨o.toZFSet, hord o⟩, ⟨Pα, hrc.prod_mem (hord o) (hord o)⟩, ⟨f, hfM⟩, ⟨g, hgM⟩, ⟨π, hπM⟩]
  refine ⟨h, hhM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun q hq ↦ ?_⟩, fun q₁ _ q₂ _ w h1 h2 ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hq
    obtain ⟨u, hfu, hfuU⟩ := hf.1.2 a ha
    obtain ⟨v, hgv, hgvU⟩ := hg.1.2 b hb
    have hu := (pair_mem_prod.mp (hf.1.1 hfu)).2
    have hv := (pair_mem_prod.mp (hg.1.1 hgv)).2
    obtain ⟨w, hπw, hπwU⟩ := hπ.1.2 (pair u v) (pair_mem_prod.mpr ⟨hu, hv⟩)
    have hw := (pair_mem_prod.mp (hπ.1.1 hπw)).2
    refine ⟨w, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hq, hw⟩, pair a b, w, rfl, a, b, rfl,
        u, hu, v, hv, hfu, hgv, pair u v, pair_mem_prod.mpr ⟨hu, hv⟩, rfl, hπw⟩, fun w' hw' ↦ ?_⟩
    obtain ⟨_, q', w'', hEq, a', b', hq', u', _, v', _, hfu', hgv', r', _, hr', hπw'⟩ :=
      mem_sep.mp hw'
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    obtain ⟨rfl, rfl⟩ := pair_injective hq'
    rw [hfuU u' hfu', hgvU v' hgv'] at hr'
    exact hπwU w' (hr' ▸ hπw')
  · obtain ⟨_, q1', w1', hEq1, a1, b1, hq1, u1, _, v1, _, hf1, hg1, r1, hr1P, hr1, hπ1⟩ :=
      mem_sep.mp h1
    obtain ⟨_, q2', w2', hEq2, a2, b2, hq2, u2, _, v2, _, hf2, hg2, r2, hr2P, hr2, hπ2⟩ :=
      mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := pair_injective hEq2
    have hrEq : r1 = r2 := hπ.2 r1 hr1P r2 hr2P w hπ1 hπ2
    obtain ⟨rfl, rfl⟩ := pair_injective (hr1.symm.trans (hrEq.trans hr2))
    have ha1 := (pair_mem_prod.mp (hf.1.1 hf1)).1
    have ha2 := (pair_mem_prod.mp (hf.1.1 hf2)).1
    have hb1 := (pair_mem_prod.mp (hg.1.1 hg1)).1
    have hb2 := (pair_mem_prod.mp (hg.1.1 hg2)).1
    rw [hq1, hq2, hf.2 a1 ha1 a2 ha2 u1 hf1 hf2, hg.2 b1 hb1 b2 hb2 v1 hg1 hg2]

theorem exists_isZFInjection_union {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    (hf : ∃ f ∈ M, IsZFInjection A o.toZFSet f) (hg : ∃ g ∈ M, IsZFInjection B o.toZFSet g) :
    ∃ h ∈ M, IsZFInjection (A ∪ B) o.toZFSet h := by
  obtain ⟨f, hfM, hf⟩ := hf
  obtain ⟨g, hgM, hg⟩ := hg
  obtain ⟨π, hπM, hπ⟩ := exists_isZFInjection_prod_self hM hω ho
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hord := hM.isInnerModel.toZFSet_mem
  have h0o : (∅ : ZFSet.{u}) ∈ o.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
  have h1Eq : (1 : Ordinal.{u}).toZFSet = ({∅} : ZFSet.{u}) := by
    rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
      Ordinal.toZFSet_zero, insert_empty_eq]
  have h1o : ({∅} : ZFSet.{u}) ∈ o.toZFSet := by
    have h1 : (1 : Ordinal.{u}) < o := by
      simpa using (Ordinal.natCast_lt_omega0 1).trans_le hω
    exact h1Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h1
  have h0ne1 : (∅ : ZFSet.{u}) ≠ ({∅} : ZFSet.{u}) := fun h ↦ by
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
    rw [← h] at hmem
    exact notMem_empty ∅ hmem
  let Pα := prod o.toZFSet o.toZFSet
  have hD0 : IsD0 9 (fun xs : Fin 9 → ZFSet.{u} ↦
      ∃ x w, xs 0 = pair x w ∧
        ((x ∈ xs 1 ∧ ∃ u ∈ xs 2, pair x u ∈ xs 6 ∧
            ∃ r ∈ xs 3, r = pair (xs 4) u ∧ pair r w ∈ xs 8) ∨
         (x ∉ xs 1 ∧ ∃ u ∈ xs 2, pair x u ∈ xs 7 ∧
            ∃ r ∈ xs 3, r = pair (xs 5) u ∧ pair r w ∈ xs 8))) :=
    IsD0.bdEx_eq_pair 0 <|
      ((IsD0.of_mem 0 3).and <| IsD0.bdEx 4 <| (isD0_pair_mem.relabel ![1, 0, 9]).and <|
        IsD0.bdEx 6 <| (isD0_eq_pair.relabel ![0, 8, 1]).and
          (isD0_pair_mem.relabel ![0, 3, 12])).or <|
      ((IsD0.of_mem 0 3).not.and <| IsD0.bdEx 4 <| (isD0_pair_mem.relabel ![1, 0, 10]).and <|
        IsD0.bdEx 6 <| (isD0_eq_pair.relabel ![0, 9, 1]).and
          (isD0_pair_mem.relabel ![0, 3, 12]))
  let h : ZFSet.{u} := (prod (A ∪ B) o.toZFSet).sep (fun p ↦
    ∃ x w, p = pair x w ∧
      ((x ∈ A ∧ ∃ u ∈ o.toZFSet, pair x u ∈ f ∧
          ∃ r ∈ Pα, r = pair ∅ u ∧ pair r w ∈ π) ∨
       (x ∉ A ∧ ∃ u ∈ o.toZFSet, pair x u ∈ g ∧
          ∃ r ∈ Pα, r = pair ({∅} : ZFSet.{u}) u ∧ pair r w ∈ π)))
  have hhM : h ∈ M := hD0.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
    (hrc.prod_mem (hrc.union_mem hAM hBM) (hord o))
    ![⟨A, hAM⟩, ⟨o.toZFSet, hord o⟩, ⟨Pα, hrc.prod_mem (hord o) (hord o)⟩,
      ⟨∅, hrc.empty_mem⟩, ⟨{∅}, hrc.singleton_mem hrc.empty_mem⟩,
      ⟨f, hfM⟩, ⟨g, hgM⟩, ⟨π, hπM⟩]
  refine ⟨h, hhM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ w h1 h2 ↦ ?_⟩
  · by_cases hxA : x ∈ A
    · obtain ⟨u, hfu, hfuU⟩ := hf.1.2 x hxA
      have hu := (pair_mem_prod.mp (hf.1.1 hfu)).2
      obtain ⟨w, hπw, hπwU⟩ := hπ.1.2 (pair ∅ u) (pair_mem_prod.mpr ⟨h0o, hu⟩)
      have hw := (pair_mem_prod.mp (hπ.1.1 hπw)).2
      refine ⟨w, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, hw⟩, x, w, rfl,
          Or.inl ⟨hxA, u, hu, hfu, pair ∅ u, pair_mem_prod.mpr ⟨h0o, hu⟩, rfl, hπw⟩⟩,
        fun w' hw' ↦ ?_⟩
      obtain ⟨_, x', w'', hEq, hcase⟩ := mem_sep.mp hw'
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      rcases hcase with ⟨_, u', _, hfu', r', _, hr', hπw'⟩ | ⟨hnot, _⟩
      · rw [hfuU u' hfu'] at hr'
        exact hπwU w' (hr' ▸ hπw')
      · exact (hnot hxA).elim
    · have hxB : x ∈ B := (mem_union.mp hx).resolve_left hxA
      obtain ⟨u, hgu, hguU⟩ := hg.1.2 x hxB
      have hu := (pair_mem_prod.mp (hg.1.1 hgu)).2
      obtain ⟨w, hπw, hπwU⟩ := hπ.1.2 (pair ({∅} : ZFSet.{u}) u) (pair_mem_prod.mpr ⟨h1o, hu⟩)
      have hw := (pair_mem_prod.mp (hπ.1.1 hπw)).2
      refine ⟨w, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, hw⟩, x, w, rfl,
          Or.inr ⟨hxA, u, hu, hgu, pair ({∅} : ZFSet.{u}) u,
            pair_mem_prod.mpr ⟨h1o, hu⟩, rfl, hπw⟩⟩,
        fun w' hw' ↦ ?_⟩
      obtain ⟨_, x', w'', hEq, hcase⟩ := mem_sep.mp hw'
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      rcases hcase with ⟨hA, _⟩ | ⟨_, u', _, hgu', r', _, hr', hπw'⟩
      · exact (hxA hA).elim
      · rw [hguU u' hgu'] at hr'
        exact hπwU w' (hr' ▸ hπw')
  · obtain ⟨_, x1', w1', hEq1, hc1⟩ := mem_sep.mp h1
    obtain ⟨_, x2', w2', hEq2, hc2⟩ := mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := pair_injective hEq2
    rcases hc1 with ⟨hA1, u1, _, hf1, r1, hr1P, hr1, hπ1⟩ | ⟨_, u1, _, hg1, r1, hr1P, hr1, hπ1⟩ <;>
    rcases hc2 with ⟨hA2, u2, _, hf2, r2, hr2P, hr2, hπ2⟩ | ⟨_, u2, _, hg2, r2, hr2P, hr2, hπ2⟩
    · have hrEq := hπ.2 r1 hr1P r2 hr2P w hπ1 hπ2
      obtain ⟨_, rfl⟩ := pair_injective (hr1.symm.trans (hrEq.trans hr2))
      exact hf.2 x₁ hA1 x₂ hA2 u1 hf1 hf2
    · have hrEq := hπ.2 r1 hr1P r2 hr2P w hπ1 hπ2
      exact (h0ne1 (pair_injective (hr1.symm.trans (hrEq.trans hr2))).1).elim
    · have hrEq := hπ.2 r1 hr1P r2 hr2P w hπ1 hπ2
      exact (h0ne1 (pair_injective (hr1.symm.trans (hrEq.trans hr2))).1.symm).elim
    · have hrEq := hπ.2 r1 hr1P r2 hr2P w hπ1 hπ2
      obtain ⟨_, rfl⟩ := pair_injective (hr1.symm.trans (hrEq.trans hr2))
      exact hg.2 x₁ (pair_mem_prod.mp (hg.1.1 hg1)).1 x₂ (pair_mem_prod.mp (hg.1.1 hg2)).1
        u1 hg1 hg2

theorem exists_isZFInjection_singleton {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {o : Ordinal.{u}} (hpos : 0 < o) {x : ZFSet.{u}} (hxM : x ∈ M) :
    ∃ f ∈ M, IsZFInjection ({x} : ZFSet.{u}) o.toZFSet f := by
  have hrc := hM.isRudimentaryClosed
  have h0o : (∅ : ZFSet.{u}) ∈ o.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hpos
  refine ⟨{pair x ∅}, hrc.singleton_mem (hrc.pair_mem hxM hrc.empty_mem),
    ⟨fun p hp ↦ (mem_singleton.mp hp) ▸ pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, h0o⟩,
      fun a ha ↦ ⟨∅, mem_singleton.mpr (by rw [mem_singleton.mp ha]),
        fun b hb ↦ (pair_injective (mem_singleton.mp hb)).2⟩⟩,
    fun a₁ ha₁ a₂ ha₂ _ _ _ ↦ (mem_singleton.mp ha₁).trans (mem_singleton.mp ha₂).symm⟩

theorem exists_isZFInjection_of_partial_surj {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {o : Ordinal.{u}} {D B g G : ZFSet.{u}}
    (hDM : D ∈ M) (hBM : B ∈ M) (hgM : g ∈ M) (hGM : G ∈ M)
    (hg : IsZFInjection D o.toZFSet g)
    (hGfun : ∀ d b₁ b₂, pair d b₁ ∈ G → pair d b₂ ∈ G → b₁ = b₂)
    (hGsurj : ∀ b ∈ B, ∃ d ∈ D, pair d b ∈ G) :
    ∃ h ∈ M, IsZFInjection B o.toZFSet h := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hord := hM.toZFSet_mem
  have hD0 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∃ b u, xs 0 = pair b u ∧
        (∃ d ∈ xs 1, pair d u ∈ xs 2 ∧ pair d b ∈ xs 3) ∧
        ∀ u' ∈ u, ¬ ∃ d ∈ xs 1, pair d u' ∈ xs 2 ∧ pair d b ∈ xs 3) :=
    IsD0.bdEx_eq_pair 0 <|
      (IsD0.bdEx 3 <| (isD0_pair_mem.relabel ![0, 2, 5]).and (isD0_pair_mem.relabel ![0, 1, 6])).and
      (IsD0.bdAll 1 <| (IsD0.bdEx 4 <|
        (isD0_pair_mem.relabel ![0, 1, 6]).and (isD0_pair_mem.relabel ![0, 2, 7])).not)
  let h : ZFSet.{u} := (prod B o.toZFSet).sep (fun p ↦
    ∃ b u, p = pair b u ∧
      (∃ d ∈ D, pair d u ∈ g ∧ pair d b ∈ G) ∧
      ∀ u' ∈ u, ¬ ∃ d ∈ D, pair d u' ∈ g ∧ pair d b ∈ G)
  have hhM : h ∈ M := hD0.sep_mem_of_comprehension htr hM.satisfiesComprehension
    (hrc.prod_mem hBM (hord o)) ![⟨D, hDM⟩, ⟨g, hgM⟩, ⟨G, hGM⟩]
  refine ⟨h, hhM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun b hb ↦ ?_⟩, fun b₁ _ b₂ _ u h1 h2 ↦ ?_⟩
  · let S : Set Ordinal.{u} :=
      {γ | γ < o ∧ ∃ d ∈ D, pair d γ.toZFSet ∈ g ∧ pair d b ∈ G}
    have hSne : S.Nonempty := by
      obtain ⟨d, hd, hdb⟩ := hGsurj b hb
      obtain ⟨u, hdu, _⟩ := hg.1.2 d hd
      obtain ⟨γ, hγo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (hg.1.1 hdu)).2
      exact ⟨γ, hγo, d, hd, hdu, hdb⟩
    let γ₀ := sInf S
    have hγ₀S : γ₀ ∈ S := csInf_mem hSne
    have hγ₀o : γ₀.toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ₀S.1
    have hmin : ∀ u' ∈ γ₀.toZFSet, ¬ ∃ d ∈ D, pair d u' ∈ g ∧ pair d b ∈ G := by
      intro u' hu' hEx
      obtain ⟨γ', hγ'lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu'
      exact hγ'lt.not_ge (csInf_le' ⟨hγ'lt.trans hγ₀S.1, hEx⟩)
    refine ⟨γ₀.toZFSet, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hb, hγ₀o⟩,
        b, γ₀.toZFSet, rfl, hγ₀S.2, hmin⟩, fun u' hu' ↦ ?_⟩
    obtain ⟨hpr, b', u'', hEq, hex', hmin'⟩ := mem_sep.mp hu'
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    obtain ⟨γ', _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp hpr).2
    rcases lt_trichotomy γ' γ₀ with hlt | hEq | hgt
    · exact (hmin γ'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hex').elim
    · rw [hEq]
    · exact (hmin' γ₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hγ₀S.2).elim
  · obtain ⟨_, b1', u1', hEq1, ⟨d1, hd1, hdu1, hdb1⟩, _⟩ := mem_sep.mp h1
    obtain ⟨_, b2', u2', hEq2, ⟨d2, hd2, hdu2, hdb2⟩, _⟩ := mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := pair_injective hEq2
    have hd : d1 = d2 := hg.2 d1 hd1 d2 hd2 u hdu1 hdu2
    exact hGfun d2 b₁ b₂ (hd ▸ hdb1) hdb2

theorem exists_isZFInjection_finSeqs {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hf : ∃ f ∈ M, IsZFInjection A o.toZFSet f) :
    ∃ h ∈ M, IsZFInjection (finSeqs A) o.toZFSet h := by
  obtain ⟨f, hfM, hf⟩ := hf
  obtain ⟨π, hπM, hπ⟩ := exists_isZFInjection_prod_self hM hω ho
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hord := hM.isInnerModel.toZFSet_mem
  have hwM : ZFSet.omega ∈ M := omega_eq_toZFSet_omega0 ▸ hord Ordinal.omega0
  have hFA_M : finSeqs A ∈ M := finSeqs_mem_of_isInnerModel hM.isInnerModel hAM
  have hFo_M : finSeqs o.toZFSet ∈ M := finSeqs_mem_of_isInnerModel hM.isInnerModel (hord o)
  let Pα := prod o.toZFSet o.toZFSet
  have hPαM : Pα ∈ M := hrc.prod_mem (hord o) (hord o)
  have h0o : (∅ : ZFSet.{u}) ∈ o.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
  have hom_sub : ∀ {x}, x ∈ ZFSet.omega → x ∈ o.toZFSet := fun hx ↦ by
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hx
    rw [natZF_def]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 k).trans_le hω)
  have hD0_fin : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      xs 1 ∈ xs 0 ∧ (∀ p ∈ xs 3, ∃ k ∈ xs 1, ∃ a ∈ xs 2, p = pair k a) ∧
      (∀ k ∈ xs 1, ∃ a ∈ xs 2, pair k a ∈ xs 3) ∧
      (∀ k a₁, pair k a₁ ∈ xs 3 → ∀ k' a₂, pair k' a₂ ∈ xs 3 → k = k' → a₁ = a₂)) :=
    isD0_isFinSeq
  have hD0 : IsD0 9 (fun xs : Fin 9 → ZFSet.{u} ↦
      ∃ s w, xs 0 = pair s w ∧
        ∃ n ∈ xs 1,
          (n ∈ xs 1 ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ xs 2, p = pair k a) ∧
            (∀ k ∈ n, ∃ a ∈ xs 2, pair k a ∈ s) ∧
            (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
        ∃ t ∈ xs 4,
          pair (xs 8) (xs 8) ∈ t ∧
          (∀ k ∈ n, ∀ a ∈ xs 2, pair k a ∈ s →
            ∀ v ∈ xs 3, pair a v ∈ xs 6 →
            ∀ acc ∈ xs 3, pair k acc ∈ t →
            ∃ k' ∈ xs 1, k' = insert k k ∧
            ∃ nxt ∈ xs 3, pair k' nxt ∈ t ∧
            ∃ q ∈ xs 5, q = pair acc v ∧ pair q nxt ∈ xs 7) ∧
          ∃ acc ∈ xs 3, pair n acc ∈ t ∧
          ∃ q ∈ xs 5, q = pair n acc ∧ pair q w ∈ xs 7) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx 3 <|
      (hD0_fin.relabel ![4, 0, 5, 1]).and <| IsD0.bdEx 7 <|
        (isD0_pair_mem.relabel ![12, 12, 0]).and <|
        (IsD0.bdAll 1 <| IsD0.bdAll 7 <| (isD0_pair_mem.relabel ![1, 0, 4]).imp <|
          IsD0.bdAll 9 <| (isD0_pair_mem.relabel ![1, 0, 13]).imp <|
          IsD0.bdAll 10 <| (isD0_pair_mem.relabel ![3, 0, 4]).imp <|
          IsD0.bdEx 9 <| (isD0_eq_insert.relabel ![0, 4, 4]).and <|
          IsD0.bdEx 12 <| (isD0_pair_mem.relabel ![1, 0, 6]).and <|
          IsD0.bdEx 15 <| (isD0_eq_pair.relabel ![0, 3, 4]).and
            (isD0_pair_mem.relabel ![0, 1, 18])).and <|
        IsD0.bdEx 7 <| (isD0_pair_mem.relabel ![2, 0, 1]).and <|
          IsD0.bdEx 10 <| (isD0_eq_pair.relabel ![0, 3, 1]).and
            (isD0_pair_mem.relabel ![0, 5, 13])
  let stepRel : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun s n t ↦
    pair ∅ ∅ ∈ t ∧
    ∀ k ∈ n, ∀ a ∈ A, pair k a ∈ s → ∀ v ∈ o.toZFSet, pair a v ∈ f →
      ∀ acc ∈ o.toZFSet, pair k acc ∈ t →
      ∃ k' ∈ ZFSet.omega, k' = insert k k ∧
      ∃ nxt ∈ o.toZFSet, pair k' nxt ∈ t ∧
      ∃ q ∈ Pα, q = pair acc v ∧ pair q nxt ∈ π
  let h : ZFSet.{u} := (prod (finSeqs A) o.toZFSet).sep (fun p ↦
    ∃ s w, p = pair s w ∧ ∃ n ∈ ZFSet.omega, IsFinSeq n A s ∧
      ∃ t ∈ finSeqs o.toZFSet, stepRel s n t ∧
        ∃ acc ∈ o.toZFSet, pair n acc ∈ t ∧
        ∃ q ∈ Pα, q = pair n acc ∧ pair q w ∈ π)
  have hhM : h ∈ M := by
    have hD0' : IsD0 9 (fun xs : Fin 9 → ZFSet.{u} ↦
        ∃ s w, xs 0 = pair s w ∧ ∃ n ∈ xs 1,
          (n ∈ xs 1 ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ xs 2, p = pair k a) ∧
            (∀ k ∈ n, ∃ a ∈ xs 2, pair k a ∈ s) ∧
            (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
          ∃ t ∈ xs 4,
            pair (xs 8) (xs 8) ∈ t ∧
            (∀ k ∈ n, ∀ a ∈ xs 2, pair k a ∈ s →
              ∀ v ∈ xs 3, pair a v ∈ xs 6 →
              ∀ acc ∈ xs 3, pair k acc ∈ t →
              ∃ k' ∈ xs 1, k' = insert k k ∧
              ∃ nxt ∈ xs 3, pair k' nxt ∈ t ∧
              ∃ q ∈ xs 5, q = pair acc v ∧ pair q nxt ∈ xs 7) ∧
            ∃ acc ∈ xs 3, pair n acc ∈ t ∧
            ∃ q ∈ xs 5, q = pair n acc ∧ pair q w ∈ xs 7) := hD0
    have hsep := hD0'.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
      (hrc.prod_mem hFA_M (hord o))
      ![⟨ZFSet.omega, hwM⟩, ⟨A, hAM⟩, ⟨o.toZFSet, hord o⟩, ⟨finSeqs o.toZFSet, hFo_M⟩,
        ⟨Pα, hPαM⟩, ⟨f, hfM⟩, ⟨π, hπM⟩, ⟨∅, hrc.empty_mem⟩]
    have hEq : h = (prod (finSeqs A) o.toZFSet).sep (fun p ↦
        ∃ s w, p = pair s w ∧ ∃ n ∈ ZFSet.omega,
          (n ∈ ZFSet.omega ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ A, p = pair k a) ∧
            (∀ k ∈ n, ∃ a ∈ A, pair k a ∈ s) ∧
            (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
          ∃ t ∈ finSeqs o.toZFSet,
            pair ∅ ∅ ∈ t ∧
            (∀ k ∈ n, ∀ a ∈ A, pair k a ∈ s →
              ∀ v ∈ o.toZFSet, pair a v ∈ f →
              ∀ acc ∈ o.toZFSet, pair k acc ∈ t →
              ∃ k' ∈ ZFSet.omega, k' = insert k k ∧
              ∃ nxt ∈ o.toZFSet, pair k' nxt ∈ t ∧
              ∃ q ∈ Pα, q = pair acc v ∧ pair q nxt ∈ π) ∧
            ∃ acc ∈ o.toZFSet, pair n acc ∈ t ∧
            ∃ q ∈ Pα, q = pair n acc ∧ pair q w ∈ π) := by
      ext p; simp only [h, stepRel, isFinSeq_def, mem_sep, and_assoc]
    rw [hEq]; exact hsep
  have hfold_exists : ∀ (m : ℕ) (xs : Fin m → A),
      ∃ (ys : Fin (m + 1) → o.toZFSet),
        (ys 0).val = ∅ ∧
        ∀ j : Fin m, ∃ v ∈ o.toZFSet, pair (xs j).val v ∈ f ∧
          pair (pair (ys j.castSucc).val v) (ys j.succ).val ∈ π := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ ↦ ⟨∅, h0o⟩, rfl, fun j ↦ j.elim0⟩
    | succ m ih =>
      intro xs
      obtain ⟨ys0, h0, hstep⟩ := ih (Fin.init xs)
      let aLast := xs (Fin.last m)
      obtain ⟨vLast, hfv, _⟩ := hf.1.2 aLast.val aLast.property
      have hvLast : vLast ∈ o.toZFSet := (pair_mem_prod.mp (hf.1.1 hfv)).2
      let accLast := ys0 (Fin.last m)
      obtain ⟨nxt, hπnxt, _⟩ :=
        hπ.1.2 (pair accLast.val vLast) (pair_mem_prod.mpr ⟨accLast.property, hvLast⟩)
      have hnxt : nxt ∈ o.toZFSet := (pair_mem_prod.mp (hπ.1.1 hπnxt)).2
      let ys1 : Fin (m + 2) → o.toZFSet :=
        Fin.snoc (α := fun _ ↦ (o.toZFSet : ZFClass.{u})) ys0 ⟨nxt, hnxt⟩
      refine ⟨ys1, ?_, fun j ↦ ?_⟩
      · change (ys1 (Fin.castSucc (0 : Fin (m + 1)))).val = ∅
        simp only [ys1, Fin.snoc_castSucc]; exact h0
      · cases j using Fin.lastCases with
        | last =>
          refine ⟨vLast, hvLast, hfv, ?_⟩
          simpa [ys1, Fin.snoc_castSucc, Fin.snoc_last] using hπnxt
        | cast j =>
          obtain ⟨v, hv, hfj, hπj⟩ := hstep j
          refine ⟨v, hv, hfj, ?_⟩
          have h1 : (ys1 j.castSucc.castSucc).val = (ys0 j.castSucc).val := by
            simp [ys1, Fin.snoc_castSucc]
          have h2 : (ys1 j.castSucc.succ).val = (ys0 j.succ).val := by
            change (Fin.snoc (α := fun _ ↦ (o.toZFSet : ZFClass.{u})) ys0 ⟨nxt, hnxt⟩
              j.succ.castSucc).val = (ys0 j.succ).val
            rw [Fin.snoc_castSucc]
          rw [h1, h2]; exact hπj
  have hfold_unique : ∀ {m : ℕ} {xs : Fin m → A} {t₁ t₂ : ZFSet.{u}},
      t₁ ∈ finSeqs o.toZFSet → t₂ ∈ finSeqs o.toZFSet →
      stepRel (encodeTuple xs) (natZF m) t₁ → stepRel (encodeTuple xs) (natZF m) t₂ →
      ∀ j ≤ m, ∀ a₁ a₂, pair (natZF j) a₁ ∈ t₁ → pair (natZF j) a₂ ∈ t₂ → a₁ = a₂ := by
    intro m xs t₁ t₂ ht1 ht2 hst1 hst2 j
    obtain ⟨m1, zs1, rfl⟩ := mem_finSeqs_iff.mp ht1
    obtain ⟨m2, zs2, rfl⟩ := mem_finSeqs_iff.mp ht2
    induction j with
    | zero =>
      intro _ a₁ a₂ h1 h2
      have h10 := (isFinSeq_encodeTuple zs1).2.2.2 _ _ h1 _ _ (natZF_zero.symm ▸ hst1.1) rfl
      have h20 := (isFinSeq_encodeTuple zs2).2.2.2 _ _ h2 _ _ (natZF_zero.symm ▸ hst2.1) rfl
      exact h10.trans h20.symm
    | succ j ih =>
      intro hj a₁ a₂ h1 h2
      have hjlt : j < m := Nat.lt_of_succ_le hj
      have hexj : ∃ acc₁ ∈ o.toZFSet, pair (natZF j) acc₁ ∈ encodeTuple zs1 := by
        obtain ⟨h1lt, _⟩ := (pair_mem_encodeTuple_iff zs1).mp h1
        exact ⟨(zs1 ⟨j, Nat.lt_of_succ_lt h1lt⟩).val, (zs1 ⟨j, Nat.lt_of_succ_lt h1lt⟩).property,
          (pair_mem_encodeTuple_iff zs1).mpr ⟨Nat.lt_of_succ_lt h1lt, rfl⟩⟩
      have hexj2 : ∃ acc₂ ∈ o.toZFSet, pair (natZF j) acc₂ ∈ encodeTuple zs2 := by
        obtain ⟨h2lt, _⟩ := (pair_mem_encodeTuple_iff zs2).mp h2
        exact ⟨(zs2 ⟨j, Nat.lt_of_succ_lt h2lt⟩).val, (zs2 ⟨j, Nat.lt_of_succ_lt h2lt⟩).property,
          (pair_mem_encodeTuple_iff zs2).mpr ⟨Nat.lt_of_succ_lt h2lt, rfl⟩⟩
      obtain ⟨acc₁, hacc1o, hacc1⟩ := hexj
      obtain ⟨acc₂, hacc2o, hacc2⟩ := hexj2
      have haccEq : acc₁ = acc₂ := ih (Nat.le_of_lt hjlt) acc₁ acc₂ hacc1 hacc2
      obtain ⟨v, hfv, _⟩ := hf.1.2 (xs ⟨j, hjlt⟩).val (xs ⟨j, hjlt⟩).property
      have hvo := (pair_mem_prod.mp (hf.1.1 hfv)).2
      have hxsj : pair (natZF j) (xs ⟨j, hjlt⟩).val ∈ encodeTuple xs :=
        (pair_mem_encodeTuple_iff xs).mpr ⟨hjlt, rfl⟩
      obtain ⟨k1', _, hk1', nxt1, _, hnxt1, q1, _, hq1, hπ1⟩ :=
        hst1.2 (natZF j) (natZF_mem_natZF_iff.mpr hjlt) _ (xs ⟨j, hjlt⟩).property hxsj
          v hvo hfv acc₁ hacc1o hacc1
      obtain ⟨k2', _, hk2', nxt2, _, hnxt2, q2, _, hq2, hπ2⟩ :=
        hst2.2 (natZF j) (natZF_mem_natZF_iff.mpr hjlt) _ (xs ⟨j, hjlt⟩).property hxsj
          v hvo hfv acc₂ hacc2o hacc2
      have ha1Eq : a₁ = nxt1 := (isFinSeq_encodeTuple zs1).2.2.2 _ _ h1 _ _
        (by rw [natZF_succ j, ← hk1']; exact hnxt1) rfl
      have ha2Eq : a₂ = nxt2 := (isFinSeq_encodeTuple zs2).2.2.2 _ _ h2 _ _
        (by rw [natZF_succ j, ← hk2']; exact hnxt2) rfl
      rw [ha1Eq, ha2Eq]
      exact (hπ.1.2 (pair acc₁ v) (pair_mem_prod.mpr ⟨hacc1o, hvo⟩)).unique
        (hq1 ▸ hπ1) (haccEq ▸ hq2 ▸ hπ2)
  have hfold_inj : ∀ {m : ℕ} {xs₁ xs₂ : Fin m → A} {t₁ t₂ : ZFSet.{u}},
      t₁ ∈ finSeqs o.toZFSet → t₂ ∈ finSeqs o.toZFSet →
      stepRel (encodeTuple xs₁) (natZF m) t₁ → stepRel (encodeTuple xs₂) (natZF m) t₂ →
      ∀ j ≤ m, ∀ acc, pair (natZF j) acc ∈ t₁ → pair (natZF j) acc ∈ t₂ →
        ∀ i : Fin m, i.val < j → xs₁ i = xs₂ i := by
    intro m xs₁ xs₂ t₁ t₂ ht1 ht2 hst1 hst2 j
    obtain ⟨m1, zs1, rfl⟩ := mem_finSeqs_iff.mp ht1
    obtain ⟨m2, zs2, rfl⟩ := mem_finSeqs_iff.mp ht2
    induction j with
    | zero => intro _ _ _ _ i hi; exact (Nat.not_lt_zero _ hi).elim
    | succ j ih =>
      intro hj acc h1 h2 i hi
      have hjlt : j < m := Nat.lt_of_succ_le hj
      obtain ⟨h1lt, _⟩ := (pair_mem_encodeTuple_iff zs1).mp h1
      obtain ⟨h2lt, _⟩ := (pair_mem_encodeTuple_iff zs2).mp h2
      let acc₁ := (zs1 ⟨j, Nat.lt_of_succ_lt h1lt⟩).val
      let acc₂ := (zs2 ⟨j, Nat.lt_of_succ_lt h2lt⟩).val
      have hacc1o := (zs1 ⟨j, Nat.lt_of_succ_lt h1lt⟩).property
      have hacc2o := (zs2 ⟨j, Nat.lt_of_succ_lt h2lt⟩).property
      have hacc1 : pair (natZF j) acc₁ ∈ encodeTuple zs1 :=
        (pair_mem_encodeTuple_iff zs1).mpr ⟨Nat.lt_of_succ_lt h1lt, rfl⟩
      have hacc2 : pair (natZF j) acc₂ ∈ encodeTuple zs2 :=
        (pair_mem_encodeTuple_iff zs2).mpr ⟨Nat.lt_of_succ_lt h2lt, rfl⟩
      obtain ⟨v1, hfv1, _⟩ := hf.1.2 (xs₁ ⟨j, hjlt⟩).val (xs₁ ⟨j, hjlt⟩).property
      obtain ⟨v2, hfv2, _⟩ := hf.1.2 (xs₂ ⟨j, hjlt⟩).val (xs₂ ⟨j, hjlt⟩).property
      have hv1o := (pair_mem_prod.mp (hf.1.1 hfv1)).2
      have hv2o := (pair_mem_prod.mp (hf.1.1 hfv2)).2
      obtain ⟨k1', _, hk1', nxt1, _, hnxt1, q1, hq1P, hq1, hπ1⟩ :=
        hst1.2 (natZF j) (natZF_mem_natZF_iff.mpr hjlt) _ (xs₁ ⟨j, hjlt⟩).property
          ((pair_mem_encodeTuple_iff xs₁).mpr ⟨hjlt, rfl⟩) v1 hv1o hfv1 acc₁ hacc1o hacc1
      obtain ⟨k2', _, hk2', nxt2, _, hnxt2, q2, hq2P, hq2, hπ2⟩ :=
        hst2.2 (natZF j) (natZF_mem_natZF_iff.mpr hjlt) _ (xs₂ ⟨j, hjlt⟩).property
          ((pair_mem_encodeTuple_iff xs₂).mpr ⟨hjlt, rfl⟩) v2 hv2o hfv2 acc₂ hacc2o hacc2
      have hnxt1Eq : nxt1 = acc := (isFinSeq_encodeTuple zs1).2.2.2 _ _
        (by rw [natZF_succ j, ← hk1']; exact hnxt1) _ _ h1 rfl
      have hnxt2Eq : nxt2 = acc := (isFinSeq_encodeTuple zs2).2.2.2 _ _
        (by rw [natZF_succ j, ← hk2']; exact hnxt2) _ _ h2 rfl
      have hqEq : q1 = q2 := hπ.2 q1 hq1P q2 hq2P acc (hnxt1Eq ▸ hπ1) (hnxt2Eq ▸ hπ2)
      obtain ⟨haccEq, hvEq⟩ := pair_injective (hq1.symm.trans (hqEq.trans hq2))
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
      · exact ih (Nat.le_of_lt hjlt) acc₁ hacc1 (haccEq ▸ hacc2) i hilt
      · have hiFin : i = ⟨j, hjlt⟩ := Fin.ext hieq
        rw [hiFin]
        exact Subtype.ext (hf.2 _ (xs₁ ⟨j, hjlt⟩).property _ (xs₂ ⟨j, hjlt⟩).property v2
            (hvEq ▸ hfv1) hfv2)
  refine ⟨h, hhM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun s hs ↦ ?_⟩, fun s₁ _ s₂ _ w h1 h2 ↦ ?_⟩
  · obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
    obtain ⟨ys, hys0, hystep⟩ := hfold_exists m xs
    let t := encodeTuple ys
    have htM : t ∈ finSeqs o.toZFSet := encodeTuple_mem_finSeqs ys
    have hst : stepRel (encodeTuple xs) (natZF m) t := by
      have h0t : pair (∅ : ZFSet.{u}) ∅ ∈ t := by
        have h0' : pair (natZF 0) (ys 0).val ∈ t :=
          (pair_mem_encodeTuple_iff ys).mpr ⟨Nat.zero_lt_succ m, rfl⟩
        rwa [natZF_zero, hys0] at h0'
      refine ⟨h0t, fun k hk a _ hka v _ hfv acc _ hacc ↦ ?_⟩
      obtain ⟨j, hjm, rfl⟩ := mem_natZF_iff.mp hk
      obtain ⟨_, haEq⟩ := (pair_mem_encodeTuple_iff xs).mp hka
      obtain ⟨_, haccEq⟩ := (pair_mem_encodeTuple_iff ys).mp hacc
      obtain ⟨v', hv'o, hfv', hπ'⟩ := hystep ⟨j, hjm⟩
      have hvEq : v = v' :=
          (hf.1.2 (xs ⟨j, hjm⟩).val (xs ⟨j, hjm⟩).property).unique (haEq ▸ hfv) hfv'
      refine ⟨natZF (j + 1), natZF_mem_omega (j + 1), natZF_succ j,
        (ys ⟨j + 1, Nat.succ_lt_succ hjm⟩).val, (ys ⟨j + 1, Nat.succ_lt_succ hjm⟩).property,
        (pair_mem_encodeTuple_iff ys).mpr ⟨Nat.succ_lt_succ hjm, rfl⟩,
        pair acc v, pair_mem_prod.mpr ⟨haccEq ▸
            (ys ⟨j, Nat.lt_succ_of_lt hjm⟩).property, hvEq ▸ hv'o⟩,
        rfl, ?_⟩
      rw [haccEq, hvEq]; exact hπ'
    have hn_o : natZF m ∈ o.toZFSet := hom_sub (natZF_mem_omega m)
    let accM := (ys (Fin.last m)).val
    have haccMo := (ys (Fin.last m)).property
    have haccM : pair (natZF m) accM ∈ t :=
      (pair_mem_encodeTuple_iff ys).mpr ⟨Nat.lt_succ_self m, rfl⟩
    obtain ⟨w, hπw, hπwU⟩ := hπ.1.2 (pair (natZF m) accM) (pair_mem_prod.mpr ⟨hn_o, haccMo⟩)
    have hwo := (pair_mem_prod.mp (hπ.1.1 hπw)).2
    refine ⟨w, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hs, hwo⟩, encodeTuple xs, w, rfl,
        natZF m, natZF_mem_omega m, isFinSeq_encodeTuple xs, t, htM, hst,
        accM, haccMo, haccM, pair (natZF m) accM, pair_mem_prod.mpr ⟨hn_o, haccMo⟩, rfl, hπw⟩,
      fun w' hw' ↦ ?_⟩
    obtain ⟨_, s', w'', hEq, n', _, hfin', t', ht', hst', acc', _, hacc', q', _, hq', hπ'⟩ :=
      mem_sep.mp hw'
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    have hnEq : n' = natZF m := isFinSeq_length_unique hfin' (isFinSeq_encodeTuple xs)
    subst hnEq
    have haccEq : acc' = accM := hfold_unique ht' htM hst' hst m le_rfl acc' accM hacc' haccM
    exact hπwU w' (haccEq ▸ hq' ▸ hπ')
  · obtain ⟨_, s1', w1', hEq1, n1, _, hfin1, t1, ht1, hst1, acc1, _, hacc1, q1, hq1P, hq1, hπ1⟩ :=
      mem_sep.mp h1
    obtain ⟨_, s2', w2', hEq2, n2, _, hfin2, t2, ht2, hst2, acc2, _, hacc2, q2, hq2P, hq2, hπ2⟩ :=
      mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := pair_injective hEq2
    have hqEq : q1 = q2 := hπ.2 q1 hq1P q2 hq2P w hπ1 hπ2
    obtain ⟨hnEq, haccEq⟩ := pair_injective (hq1.symm.trans (hqEq.trans hq2))
    obtain ⟨m1, rfl, xs1, rfl⟩ := isFinSeq_iff.mp hfin1
    obtain ⟨m2, rfl, xs2, rfl⟩ := isFinSeq_iff.mp hfin2
    obtain rfl : m1 = m2 := natZF_injective hnEq
    have hxs : xs1 = xs2 := funext fun i ↦
      hfold_inj ht1 ht2 hst1 hst2 m1 le_rfl acc1 hacc1 (haccEq ▸ hacc2) i i.isLt
    rw [hxs]

theorem exists_isZFInjection_sUnion_indexed {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {o : Ordinal.{u}} (hω : Ordinal.omega0 ≤ o) (ho : M.IsInnerModelCardinal o)
    {I F U : ZFSet.{u}} (hIM : I ∈ M) (hFM : F ∈ M) (hUM : U ∈ M)
    (hFdom : ∀ p ∈ F, ∃ i ∈ I, ∃ s, p = pair i s)
    (hFfun : ∀ i s₁ s₂, pair i s₁ ∈ F → pair i s₂ ∈ F → s₁ = s₂)
    (hUeq : U = ⋃₀ (zfRan F))
    (hIinj : ∃ gI ∈ M, IsZFInjection I o.toZFSet gI)
    (hSinj : ∀ i ∈ I, ∀ s, pair i s ∈ F → ∃ g ∈ M, IsZFInjection s o.toZFSet g) :
    ∃ h ∈ M, IsZFInjection U o.toZFSet h := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hord := hM.isInnerModel.toZFSet_mem
  have hcomp := hM.isInnerModel.satisfiesComprehension
  let B : ZFSet.{u} := zfRan F
  have hBM : B ∈ M := zfRan_mem_of_isInnerModel hM.isInnerModel hFM
  let W : ZFSet.{u} := (prod U o.toZFSet).powerset.sep (· ∈ M)
  have hWM : W ∈ M := hM.isInnerModel.satisfiesPowerset _ (hrc.prod_mem hUM (hord o))
  let PW : ZFSet.{u} := W.powerset.sep (· ∈ M)
  have hPWM : PW ∈ M := hM.isInnerModel.satisfiesPowerset _ hWM
  have hD0_E : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∃ s e, xs 0 = pair s e ∧
        (∀ g ∈ xs 1, g ∈ e ↔ IsZFInjection s (xs 2) g)) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdAll 3 <|
      (IsD0.of_mem 0 2).iff (isD0_isZFInjection.relabel ![1, 5, 0])
  let Emap : ZFSet.{u} := (prod B PW).sep (fun p ↦
    ∃ s e, p = pair s e ∧ ∀ g ∈ W, g ∈ e ↔ IsZFInjection s o.toZFSet g)
  have hEmapM : Emap ∈ M := hD0_E.sep_mem_of_comprehension htr hcomp
    (hrc.prod_mem hBM hPWM) ![⟨W, hWM⟩, ⟨o.toZFSet, hord o⟩]
  have hEmap_tot : ∀ s ∈ B, ∃! e, pair s e ∈ Emap := by
    intro s hsB
    let es : ZFSet.{u} := W.sep (fun g ↦ IsZFInjection s o.toZFSet g)
    have hsM : s ∈ M := htr.mem_of_mem hBM hsB
    have hesM : es ∈ M := (isD0_isZFInjection.relabel ![1, 2, 0]).sep_mem_of_comprehension
      htr hcomp hWM ![⟨s, hsM⟩, ⟨o.toZFSet, hord o⟩]
    have hesPW : es ∈ PW := mem_sep.mpr ⟨mem_powerset.mpr fun _ hg ↦ (mem_sep.mp hg).1, hesM⟩
    refine ⟨es, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hsB, hesPW⟩, s, es, rfl,
        fun g hgW ↦ ⟨fun hge ↦ (mem_sep.mp hge).2, fun hgI ↦ mem_sep.mpr ⟨hgW, hgI⟩⟩⟩,
      fun e' he' ↦ ?_⟩
    obtain ⟨hpr, s', e'', hEq, hiff⟩ := mem_sep.mp he'
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    have he'sub : e' ⊆ W := mem_powerset.mp (mem_sep.mp (pair_mem_prod.mp hpr).2).1
    ext g
    simp only [es, mem_sep]
    exact ⟨fun hg ↦ ⟨he'sub hg, (hiff g (he'sub hg)).mp hg⟩, fun ⟨hgW, hgI⟩ ↦ (hiff g hgW).mpr hgI⟩
  let C : ZFSet.{u} := zfRan Emap
  have hCM : C ∈ M := zfRan_mem_of_isInnerModel hM.isInnerModel hEmapM
  have hneC : (∅ : ZFSet.{u}) ∉ C := by
    intro h0C
    obtain ⟨s, hp⟩ := mem_zfRan_iff.mp h0C
    obtain ⟨hpr, s', e', hEq, hiff⟩ := mem_sep.mp hp
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    obtain ⟨i, hiF⟩ := mem_zfRan_iff.mp (pair_mem_prod.mp hpr).1
    obtain ⟨i', hi'I, s'', hEqF⟩ := hFdom _ hiF
    obtain ⟨rfl, rfl⟩ := pair_injective hEqF
    obtain ⟨g, hgM, hg⟩ := hSinj i hi'I s hiF
    have hgW : g ∈ W := mem_sep.mpr ⟨mem_powerset.mpr fun p hp' ↦ by
      obtain ⟨x, hx, u, hu, rfl⟩ := mem_prod.mp (hg.1.1 hp')
      exact pair_mem_prod.mpr ⟨hUeq ▸ mem_sUnion.mpr ⟨s, mem_zfRan_iff.mpr ⟨i, hiF⟩, hx⟩, hu⟩,
      hgM⟩
    exact notMem_empty g ((hiff g hgW).mpr hg)
  obtain ⟨ch, hchM, hchFunc, hchMem⟩ :=
    (ZFClass.satisfiesChoice_iff.mp hM.satisfiesChoice) C hCM hneC
  let D : ZFSet.{u} := prod I o.toZFSet
  have hDM : D ∈ M := hrc.prod_mem hIM (hord o)
  have hD0_G : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      ∃ q x, xs 0 = pair q x ∧ ∃ i u, q = pair i u ∧
        ∃ s ∈ xs 1, pair i s ∈ xs 2 ∧
        ∃ e ∈ xs 3, pair s e ∈ xs 4 ∧
        ∃ g ∈ e, pair e g ∈ xs 5 ∧ pair x u ∈ g) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <|
      IsD0.bdEx 5 <| (isD0_pair_mem.relabel ![1, 0, 7]).and <|
      IsD0.bdEx 8 <| (isD0_pair_mem.relabel ![1, 0, 10]).and <|
      IsD0.bdEx 0 <| (isD0_pair_mem.relabel ![1, 0, 12]).and (isD0_pair_mem.relabel ![6, 4, 0])
  let G : ZFSet.{u} := (prod D U).sep (fun p ↦
    ∃ q x, p = pair q x ∧ ∃ i u, q = pair i u ∧
      ∃ s ∈ B, pair i s ∈ F ∧
      ∃ e ∈ C, pair s e ∈ Emap ∧
      ∃ g ∈ e, pair e g ∈ ch ∧ pair x u ∈ g)
  have hGM : G ∈ M := hD0_G.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hDM hUM)
    ![⟨B, hBM⟩, ⟨F, hFM⟩, ⟨C, hCM⟩, ⟨Emap, hEmapM⟩, ⟨ch, hchM⟩]
  obtain ⟨idO, hidOM, hidO, _⟩ := zfId_mem_isZFBijection hM.isInnerModel (hord o)
  obtain ⟨gD, hgDM, hgD⟩ :=
    exists_isZFInjection_prod hM rfl hω ho hIM (hord o) hIinj ⟨idO, hidOM, hidO.isZFInjection⟩
  refine exists_isZFInjection_of_partial_surj hM.isInnerModel hDM hUM hgDM hGM hgD ?_ ?_
  · intro q x₁ x₂ h1 h2
    obtain ⟨_, q1', x1', hEq1, i1, u1, hq1, s1, _, hF1, e1, _, hE1, g1, hg1e, hch1, hx1⟩ :=
      mem_sep.mp h1
    obtain ⟨_, q2', x2', hEq2, i2, u2, hq2, s2, _, hF2, e2, _, hE2, g2, hg2e, hch2, hx2⟩ :=
      mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := pair_injective hEq2
    obtain ⟨rfl, rfl⟩ := pair_injective (hq1.symm.trans hq2)
    have hsEq : s1 = s2 := hFfun i1 s1 s2 hF1 hF2
    subst hsEq
    have hsB : s1 ∈ B := mem_zfRan_iff.mpr ⟨i1, hF1⟩
    have heEq : e1 = e2 := (hEmap_tot s1 hsB).unique hE1 hE2
    subst heEq
    have heC : e1 ∈ C := mem_zfRan_iff.mpr ⟨s1, hE1⟩
    have hgEq : g1 = g2 := (hchFunc.2 e1 heC).unique hch1 hch2
    subst hgEq
    obtain ⟨hprE, s', e', hEqE, hiffE⟩ := mem_sep.mp hE1
    obtain ⟨rfl, rfl⟩ := pair_injective hEqE
    have hg1W : g1 ∈ W := mem_powerset.mp (mem_sep.mp (pair_mem_prod.mp hprE).2).1 hg1e
    have hg1Inj : IsZFInjection s1 o.toZFSet g1 := (hiffE g1 hg1W).mp hg1e
    exact hg1Inj.2 x₁ (pair_mem_prod.mp (hg1Inj.1.1 hx1)).1
      x₂ (pair_mem_prod.mp (hg1Inj.1.1 hx2)).1 u1 hx1 hx2
  · intro x hxU
    obtain ⟨s, hsB, hxs⟩ := mem_sUnion.mp (hUeq ▸ hxU)
    obtain ⟨i, hiF⟩ := mem_zfRan_iff.mp hsB
    obtain ⟨i', hi'I, s', hEqF⟩ := hFdom _ hiF
    obtain ⟨rfl, rfl⟩ := pair_injective hEqF
    obtain ⟨e, heE, _⟩ := hEmap_tot s hsB
    have heC : e ∈ C := mem_zfRan_iff.mpr ⟨s, heE⟩
    obtain ⟨g, hchg, _⟩ := hchFunc.2 e heC
    have hge : g ∈ e := hchMem e heC g hchg
    obtain ⟨hprE, s'', e'', hEqE, hiffE⟩ := mem_sep.mp heE
    obtain ⟨rfl, rfl⟩ := pair_injective hEqE
    have hgW : g ∈ W := mem_powerset.mp (mem_sep.mp (pair_mem_prod.mp hprE).2).1 hge
    have hgInj : IsZFInjection s o.toZFSet g := (hiffE g hgW).mp hge
    obtain ⟨u, hxu, _⟩ := hgInj.1.2 x hxs
    have huo : u ∈ o.toZFSet := (pair_mem_prod.mp (hgInj.1.1 hxu)).2
    exact ⟨pair i u, pair_mem_prod.mpr ⟨hi'I, huo⟩,
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi'I, huo⟩, hxU⟩,
        pair i u, x, rfl, i, u, rfl, s, hsB, hiF, e, heC, heE, g, hge, hchg, hxu⟩⟩

private lemma omega0_mul_lt_of_lt_innerModelOrdSucc {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {α β : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) (hα : M.IsInnerModelCardinal α)
    (hβ : β < M.innerModelOrdSucc α) :
    Ordinal.omega0 * β < M.innerModelOrdSucc α := by
  have htr := hM.isInnerModel.isTransitiveClass
  have hrc := hM.isInnerModel.isRudimentaryClosed
  have hord := hM.isInnerModel.toZFSet_mem
  let P : ZFSet.{u} := prod β.toZFSet Ordinal.omega0.toZFSet
  have hPM : P ∈ M := hrc.prod_mem (hord β) (hord Ordinal.omega0)
  have hD0R : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦
      ∃ p₁ p₂, xs 0 = pair p₁ p₂ ∧ ∃ b₁ n₁, p₁ = pair b₁ n₁ ∧
        ∃ b₂ n₂, p₂ = pair b₂ n₂ ∧ (b₁ ∈ b₂ ∨ (b₁ = b₂ ∧ n₁ ∈ n₂))) :=
    IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 3 <|
      (IsD0.of_mem 2 0).or ((IsD0.of_eq 2 0).and (IsD0.of_mem 3 1))
  let R : ZFSet.{u} := (prod P P).sep (fun q ↦
    ∃ p₁ p₂, q = pair p₁ p₂ ∧ ∃ b₁ n₁, p₁ = pair b₁ n₁ ∧
      ∃ b₂ n₂, p₂ = pair b₂ n₂ ∧ (b₁ ∈ b₂ ∨ (b₁ = b₂ ∧ n₁ ∈ n₂)))
  have hRM : R ∈ M := hD0R.sep_mem_of_comprehension htr hM.isInnerModel.satisfiesComprehension
    (hrc.prod_mem hPM hPM) Fin.elim0
  let gExt : ZFSet.{u} := (prod (Ordinal.omega0 * β).toZFSet P).sep (fun p ↦
    ∃ γ : Ordinal.{u}, γ < Ordinal.omega0 * β ∧
      p = pair γ.toZFSet (pair (γ / Ordinal.omega0).toZFSet (γ % Ordinal.omega0).toZFSet))
  have hgExtIso : IsZFOrdRelIso gExt (Ordinal.omega0 * β).toZFSet P R := by
    have hdiv_lt : ∀ γ : Ordinal.{u}, γ < Ordinal.omega0 * β → γ / Ordinal.omega0 < β :=
      fun γ hγ ↦ (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hγ
    have hmod_lt : ∀ γ : Ordinal.{u}, γ % Ordinal.omega0 < Ordinal.omega0 :=
      fun γ ↦ Ordinal.mod_lt γ Ordinal.omega0_ne_zero
    have hRmem : ∀ b₁ b₂ n₁ n₂ : Ordinal.{u}, b₁ < β → b₂ < β →
        n₁ < Ordinal.omega0 → n₂ < Ordinal.omega0 →
        (pair (pair b₁.toZFSet n₁.toZFSet) (pair b₂.toZFSet n₂.toZFSet) ∈ R ↔
          b₁ < b₂ ∨ (b₁ = b₂ ∧ n₁ < n₂)) := by
      intro b₁ b₂ n₁ n₂ hb1 hb2 hn1 hn2
      simp only [R, P, mem_sep, pair_mem_prod]
      constructor
      · rintro ⟨_, p₁, p₂, hEq, x₁, y₁, h1, x₂, y₂, h2, hord'⟩
        obtain ⟨e1, e2⟩ := pair_injective hEq
        obtain ⟨ex1, ey1⟩ := pair_injective (e1.trans h1)
        obtain ⟨ex2, ey2⟩ := pair_injective (e2.trans h2)
        rw [← ex1, ← ey1, ← ex2, ← ey2] at hord'
        simpa only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] using hord'
      · intro hord'
        refine ⟨⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb1,
              Ordinal.toZFSet_mem_toZFSet_iff.mpr hn1⟩,
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb2,
              Ordinal.toZFSet_mem_toZFSet_iff.mpr hn2⟩⟩,
          _, _, rfl, _, _, rfl, _, _, rfl, ?_⟩
        simpa only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] using hord'
    refine ⟨isOrdinal_toZFSet _, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun u hu ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      refine ⟨pair (γ / Ordinal.omega0).toZFSet (γ % Ordinal.omega0).toZFSet,
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu, pair_mem_prod.mpr
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hdiv_lt γ hγ),
             Ordinal.toZFSet_mem_toZFSet_iff.mpr (hmod_lt γ)⟩⟩,
          γ, hγ, rfl⟩, fun v hv ↦ ?_⟩
      obtain ⟨_, γ', _, hEq⟩ := mem_sep.mp hv
      obtain ⟨h1, h2⟩ := pair_injective hEq
      rw [h2, Ordinal.toZFSet_injective h1]
    · intro v hv
      obtain ⟨bZ, hbZ, nZ, hnZ, rfl⟩ := mem_prod.mp hv
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbZ
      obtain ⟨n, hn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hnZ
      let γ : Ordinal.{u} := Ordinal.omega0 * b + n
      have hγlt1 : γ < Ordinal.omega0 * (b + 1) := by
        rw [mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr hn
      have hγlt : γ < Ordinal.omega0 * β :=
        hγlt1.trans_le (mul_le_mul_right (Order.add_one_le_of_lt hb) Ordinal.omega0)
      have hdiv : γ / Ordinal.omega0 = b := by
        refine le_antisymm ?_ ?_
        · exact Order.le_of_lt_add_one
            ((Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hγlt1)
        · by_contra hlt
          have h1 : γ < Ordinal.omega0 * (γ / Ordinal.omega0 + 1) := by
            simpa [Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div γ Ordinal.omega0_ne_zero
          have h2 : Ordinal.omega0 * (γ / Ordinal.omega0 + 1) ≤ γ :=
            (mul_le_mul_right (Order.add_one_le_of_lt (lt_of_not_ge hlt)) Ordinal.omega0).trans
              le_self_add
          exact (h1.trans_le h2).false
      have hmod : γ % Ordinal.omega0 = n := by
        rw [Ordinal.mod_def, hdiv, Ordinal.add_sub_cancel]
      refine ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγlt, mem_sep.mpr
        ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hγlt, hv⟩,
          γ, hγlt, by rw [hdiv, hmod]⟩⟩
    · intro u₁ _ u₂ _ v₁ _ v₂ _ h1 h2
      obtain ⟨_, γ₁, hγ₁, hEq1⟩ := mem_sep.mp h1
      obtain ⟨_, γ₂, hγ₂, hEq2⟩ := mem_sep.mp h2
      obtain ⟨hu1Eq, hv1Eq⟩ := pair_injective hEq1
      obtain ⟨hu2Eq, hv2Eq⟩ := pair_injective hEq2
      rw [hu1Eq, hu2Eq, hv1Eq, hv2Eq, Ordinal.toZFSet_mem_toZFSet_iff,
        hRmem _ _ _ _ (hdiv_lt γ₁ hγ₁) (hdiv_lt γ₂ hγ₂) (hmod_lt γ₁) (hmod_lt γ₂)]
      constructor
      · intro hlt
        rcases lt_trichotomy (γ₁ / Ordinal.omega0) (γ₂ / Ordinal.omega0) with h | h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          have h1e := (Ordinal.div_add_mod γ₁ Ordinal.omega0).symm
          have h2e := (Ordinal.div_add_mod γ₂ Ordinal.omega0).symm
          rw [h1e, h2e, h] at hlt
          exact (add_lt_add_iff_left _).mp hlt
        · exfalso
          have h1lt : γ₂ < Ordinal.omega0 * (γ₂ / Ordinal.omega0 + 1) := by
            rw [mul_add, mul_one]
            calc γ₂ = Ordinal.omega0 * (γ₂ / Ordinal.omega0) + γ₂ % Ordinal.omega0 :=
                  (Ordinal.div_add_mod γ₂ Ordinal.omega0).symm
              _ < Ordinal.omega0 * (γ₂ / Ordinal.omega0) + Ordinal.omega0 :=
                  (add_lt_add_iff_left _).mpr (hmod_lt γ₂)
          have h2le : Ordinal.omega0 * (γ₂ / Ordinal.omega0 + 1) ≤ γ₁ := by
            calc Ordinal.omega0 * (γ₂ / Ordinal.omega0 + 1)
                ≤ Ordinal.omega0 * (γ₁ / Ordinal.omega0) :=
                  mul_le_mul_right (Order.add_one_le_of_lt h) Ordinal.omega0
              _ ≤ Ordinal.omega0 * (γ₁ / Ordinal.omega0) + γ₁ % Ordinal.omega0 := le_self_add
              _ = γ₁ := Ordinal.div_add_mod γ₁ Ordinal.omega0
          exact hlt.not_ge (h1lt.le.trans h2le)
      · rintro (h | ⟨hEq, hlt⟩)
        · calc γ₁ = Ordinal.omega0 * (γ₁ / Ordinal.omega0) + γ₁ % Ordinal.omega0 :=
                (Ordinal.div_add_mod γ₁ Ordinal.omega0).symm
            _ < Ordinal.omega0 * (γ₁ / Ordinal.omega0) + Ordinal.omega0 :=
                (add_lt_add_iff_left _).mpr (hmod_lt γ₁)
            _ = Ordinal.omega0 * (γ₁ / Ordinal.omega0 + 1) := by rw [mul_add, mul_one]
            _ ≤ Ordinal.omega0 * (γ₂ / Ordinal.omega0) :=
                mul_le_mul_right (Order.add_one_le_of_lt h) Ordinal.omega0
            _ ≤ Ordinal.omega0 * (γ₂ / Ordinal.omega0) + γ₂ % Ordinal.omega0 := le_self_add
            _ = γ₂ := Ordinal.div_add_mod γ₂ Ordinal.omega0
        · rw [← Ordinal.div_add_mod γ₁ Ordinal.omega0, ← Ordinal.div_add_mod γ₂ Ordinal.omega0, hEq]
          exact (add_lt_add_iff_left _).mpr hlt
  have hwo : IsWellOrder P (fun p₁ p₂ : P ↦ pair p₁.val p₂.val ∈ R) := by
    have hex : ∀ p : P, ∃ u, u ∈ (Ordinal.omega0 * β).toZFSet ∧ pair u p.val ∈ gExt := fun p ↦
      hgExtIso.2.2.1 p.val p.property
    let φ : P → Ordinal.{u} := fun p ↦ (Classical.choose (hex p)).rank
    have hRφ : ∀ p₁ p₂ : P, pair p₁.val p₂.val ∈ R ↔ φ p₁ < φ p₂ := fun p₁ p₂ ↦ by
      obtain ⟨hu1, hp1⟩ := Classical.choose_spec (hex p₁)
      obtain ⟨hu2, hp2⟩ := Classical.choose_spec (hex p₂)
      rw [← hgExtIso.2.2.2 _ hu1 _ hu2 p₁.val p₁.property p₂.val p₂.property hp1 hp2,
        ← Ordinal.toZFSet_mem_toZFSet_iff,
        ((isOrdinal_toZFSet _).mem hu1).toZFSet_rank_eq,
        ((isOrdinal_toZFSet _).mem hu2).toZFSet_rank_eq]
    refine @IsWellOrder.mk _ _ ⟨fun p₁ p₂ h1 h2 ↦ Subtype.ext ?_⟩
      (Subrelation.wf (r := InvImage (· < ·) φ) (fun h ↦ (hRφ _ _).mp h)
        (InvImage.wf φ wellFounded_lt))
    have hEq : φ p₁ = φ p₂ := le_antisymm
      (not_lt.mp fun h ↦ h2 ((hRφ p₂ p₁).mpr h)) (not_lt.mp fun h ↦ h1 ((hRφ p₁ p₂).mpr h))
    obtain ⟨hu1, hp1⟩ := Classical.choose_spec (hex p₁)
    obtain ⟨hu2, hp2⟩ := Classical.choose_spec (hex p₂)
    have huEq : Classical.choose (hex p₁) = Classical.choose (hex p₂) := by
      change (Classical.choose (hex p₁)).rank = (Classical.choose (hex p₂)).rank at hEq
      rw [← ((isOrdinal_toZFSet _).mem hu1).toZFSet_rank_eq,
        ← ((isOrdinal_toZFSet _).mem hu2).toZFSet_rank_eq, hEq]
    exact (hgExtIso.2.1.2 _ hu2).unique (huEq ▸ hp1) hp2
  obtain ⟨ξ, e, heM, he⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso hM hPM hRM hwo
  have hξEq : ξ = Ordinal.omega0 * β := Ordinal.toZFSet_injective (he.unique hgExtIso).1
  subst hξEq
  obtain ⟨fβ, hfβM, hfβ⟩ := exists_isZFInjection_of_lt_innerModelOrdSucc hM hβ
  obtain ⟨idω, hidωM, hidω, _⟩ := zfId_mem_isZFBijection hM.isInnerModel (hord Ordinal.omega0)
  have hωα : IsZFInjection Ordinal.omega0.toZFSet α.toZFSet idω :=
    isZFInjection_widen_codomain (fun x hx ↦ by
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hω)) hidω.isZFInjection
  obtain ⟨gP, hgPM, hgP⟩ :=
    exists_isZFInjection_prod hM rfl hω hα (hord β) (hord Ordinal.omega0)
      ⟨fβ, hfβM, hfβ⟩ ⟨idω, hidωM, hωα⟩
  obtain ⟨hComp, hhCompM, hhComp, _⟩ := zfComp_mem_isZFInjection hM.isInnerModel
    (hord (Ordinal.omega0 * β)) hPM (hord α) heM hgPM he.isZFBijection.isZFInjection hgP
  by_contra hnot
  have hle : M.innerModelOrdSucc α ≤ Ordinal.omega0 * β := le_of_not_gt hnot
  have hsub : (M.innerModelOrdSucc α).toZFSet ⊆ (Ordinal.omega0 * β).toZFSet := fun x hx ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hle)
  obtain ⟨hRes, hhResM, hhRes⟩ :=
    zfRestrict_mem_isZFInjection hM.isInnerModel (hord (M.innerModelOrdSucc α))
      (hord α) hhCompM hsub hhComp
  exact not_exists_isZFInjection_of_isInnerModelCardinal hM
    (ZFClass.isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord α)
    (ZFClass.lt_innerModelOrdSucc_of_forall_ord hord α) ⟨hRes, hhResM, hhRes⟩

theorem omega0_mul_innerModelOrdSucc_eq {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) (hα : M.IsInnerModelCardinal α) :
    Ordinal.omega0 * M.innerModelOrdSucc α = M.innerModelOrdSucc α := by
  let κ := M.innerModelOrdSucc α
  have hord := hM.isInnerModel.toZFSet_mem
  have hκω : Ordinal.omega0 ≤ κ :=
    hω.trans (ZFClass.lt_innerModelOrdSucc_of_forall_ord hord α).le
  have hκC : M.IsInnerModelCardinal κ :=
    ZFClass.isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord α
  have hlim : IsSuccLimit κ :=
    PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal hM hκω hκC
  have haddNat : ∀ (n : ℕ) {γ : Ordinal.{u}}, γ < κ → γ + (n : Ordinal.{u}) < κ := by
    intro n
    induction n with
    | zero => intro γ hγ; simpa using hγ
    | succ n ih =>
      intro γ hγ
      have h1 : γ + ((n + 1 : ℕ) : Ordinal.{u}) = (γ + (n : Ordinal.{u})) + 1 := by
        push_cast; rw [add_assoc]
      rw [h1]
      exact hlim.succ_lt (ih hγ)
  refine le_antisymm ?_ (Ordinal.le_mul_right κ Ordinal.omega0_pos)
  have hqge : κ ≤ κ / Ordinal.omega0 := by
    by_contra hlt
    have hmul : Ordinal.omega0 * (κ / Ordinal.omega0) < κ :=
      omega0_mul_lt_of_lt_innerModelOrdSucc hM hω hα (lt_of_not_ge hlt)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt κ Ordinal.omega0_ne_zero)
    have hltκ := haddNat n hmul
    rw [← hn, Ordinal.div_add_mod] at hltκ
    exact lt_irrefl κ hltκ
  calc Ordinal.omega0 * κ ≤ Ordinal.omega0 * (κ / Ordinal.omega0) :=
        mul_le_mul_right hqge Ordinal.omega0
    _ ≤ Ordinal.omega0 * (κ / Ordinal.omega0) + κ % Ordinal.omega0 := le_self_add
    _ = κ := Ordinal.div_add_mod κ Ordinal.omega0


end ZFSet

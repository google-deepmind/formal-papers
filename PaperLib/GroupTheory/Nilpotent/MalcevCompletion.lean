module

public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import PaperLib.GroupTheory.Nilpotent.MalcevBasis
public import PaperLib.GroupTheory.Nilpotent.MalcevRat
public import PaperLib.GroupTheory.Torsion.ReducedUlm

/-!
# Mal'cev Completions of Torsion-Free Locally Nilpotent Groups

This module constructs the Mal'cev rational completion (divisible hull) `Group.MalcevCompletion G`
of any torsion-free locally nilpotent group `G : Type u` as the directed colimit of the rational
Mal'cev coordinate completions `Group.MalcevRat` (from
`PaperLib.GroupTheory.Nilpotent.MalcevRat`) over all finitely generated subgroups of `G`. It
establishes that `Group.MalcevCompletion G` is torsion-free, divisible, and locally nilpotent,
embeds `G` via `Group.toMalcevCompletion G` with full isolator `⊤`, and satisfies the universal
property and uniqueness up to isomorphism.

## Main declarations

- `Group.MalcevCompletion`, `Group.instGroupMalcevCompletion`,
  `Group.instIsLocallyNilpotentMalcevCompletion`, `Group.instIsDivisibleMalcevCompletion`,
  `Group.instIsMulTorsionFreeMalcevCompletion`, `Group.toMalcevCompletion`,
  `Group.toMalcevCompletion_injective`, `Group.isolator_range_toMalcevCompletion_eq_top`
- `Group.MalcevCompletion.powℚ`, `Group.MalcevCompletion.map`, `Group.toMalcevCompletionEquiv`,
  `Group.MalcevCompletion.lift`, `Group.MalcevCompletion.lift_unique`,
  `Group.MalcevCompletion.liftMulEquiv`
- `Group.not_isDivisible_multiplicative_int`, `Group.malcevCompletionMultiplicativeIntEquiv`,
  `Group.malcevCompletion_multiplicative_int_witness`,
  `Group.malcevCompletion_heisenberg_int_witness`

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots II. Closures*, arXiv:2306.06114 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Subgroup

universe u v

namespace Group

/-! ### 1. Mal'cev Completion of Arbitrary Torsion-Free Locally Nilpotent Groups -/

section DirectedColimit

private abbrev FGSub (G : Type u) [Group G] := {H : Subgroup G // Group.FG H}

private noncomputable def fgBasisLen {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (H : FGSub G) : ℕ :=
  have : Group.FG H.val := H.property
  have : Group.IsNilpotent H.val := Group.IsLocallyNilpotent.isNilpotent_of_fg
  have : IsMulTorsionFree H.val := H.val.subtype_injective.isMulTorsionFree H.val.subtype
  (Group.exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree H.val).choose

private noncomputable def fgBasis {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (H : FGSub G) : Fin (fgBasisLen H) → H.val :=
  have : Group.FG H.val := H.property
  have : Group.IsNilpotent H.val := Group.IsLocallyNilpotent.isNilpotent_of_fg
  have : IsMulTorsionFree H.val := H.val.subtype_injective.isMulTorsionFree H.val.subtype
  (Group.exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree H.val).choose_spec.choose

private lemma fgIsMalcevBasis {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (H : FGSub G) : IsMalcevBasis (fgBasis H) :=
  have : Group.FG H.val := H.property
  have : Group.IsNilpotent H.val := Group.IsLocallyNilpotent.isNilpotent_of_fg
  have : IsMulTorsionFree H.val := H.val.subtype_injective.isMulTorsionFree H.val.subtype
  (Group.exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree H.val).choose_spec.choose_spec

private abbrev Piece {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) : Type := MalcevRat (fgIsMalcevBasis H)

private noncomputable def botFG (G : Type u) [Group G] : FGSub G :=
  ⟨⊥, (Group.fg_iff_subgroup_fg (⊥ : Subgroup G)).mpr inferInstance⟩

private noncomputable def supFG {G : Type u} [Group G] (H₁ H₂ : FGSub G) : FGSub G :=
  ⟨H₁.val ⊔ H₂.val, (Group.fg_iff_subgroup_fg _).mpr
    (Subgroup.FG.sup ((Group.fg_iff_subgroup_fg H₁.val).mp H₁.property)
      ((Group.fg_iff_subgroup_fg H₂.val).mp H₂.property))⟩

private lemma le_supFG_left {G : Type u} [Group G] (H₁ H₂ : FGSub G) :
    H₁.val ≤ (supFG H₁ H₂).val := le_sup_left

private lemma le_supFG_right {G : Type u} [Group G] (H₁ H₂ : FGSub G) :
    H₂.val ≤ (supFG H₁ H₂).val := le_sup_right

private noncomputable def singletonFG {G : Type u} [Group G] (g : G) : FGSub G :=
  ⟨Subgroup.closure {g}, (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨{g}, rfl, Set.finite_singleton g⟩)⟩

private noncomputable def transMap {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] {H₁ H₂ : FGSub G} (h : H₁.val ≤ H₂.val) : Piece H₁ →* Piece H₂ :=
  MalcevRat.liftHom (fgIsMalcevBasis H₁) (fgIsMalcevBasis H₂) (Subgroup.inclusion h)

private lemma transMap_refl {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (H : FGSub G) : transMap (le_refl H.val) = MonoidHom.id (Piece H) := by
  change MalcevRat.liftHom _ _ (MonoidHom.id H.val) = _; exact MalcevRat.liftHom_id _

private lemma transMap_comp {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] {H₁ H₂ H₃ : FGSub G} (h₁₂ : H₁.val ≤ H₂.val) (h₂₃ : H₂.val ≤ H₃.val) :
    (transMap h₂₃).comp (transMap h₁₂) = transMap (h₁₂.trans h₂₃) := by
  change (MalcevRat.liftHom _ _ _).comp (MalcevRat.liftHom _ _ _) = _
  rw [MalcevRat.liftHom_comp]; rfl

private lemma transMap_comp_apply {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] {H₁ H₂ H₃ : FGSub G} (h₁₂ : H₁.val ≤ H₂.val) (h₂₃ : H₂.val ≤ H₃.val)
    (x : Piece H₁) : transMap h₂₃ (transMap h₁₂ x) = transMap (h₁₂.trans h₂₃) x :=
  congrArg (fun φ : Piece H₁ →* Piece H₃ ↦ φ x) (transMap_comp h₁₂ h₂₃)

private lemma transMap_injective {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] {H₁ H₂ : FGSub G} (h : H₁.val ≤ H₂.val) :
    Function.Injective (transMap h) :=
  MalcevRat.liftHom_injective _ _ (Subgroup.inclusion_injective h)

private def malcevRel {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (p₁ p₂ : Σ H : FGSub G, Piece H) : Prop :=
  ∃ (H₃ : FGSub G) (h₁ : p₁.1.val ≤ H₃.val) (h₂ : p₂.1.val ≤ H₃.val),
    transMap h₁ p₁.2 = transMap h₂ p₂.2

private lemma malcevRel_equivalence (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : Equivalence (malcevRel (G := G)) where
  refl p := ⟨p.1, le_refl _, le_refl _, rfl⟩
  symm := fun ⟨H₃, h₁, h₂, heq⟩ ↦ ⟨H₃, h₂, h₁, heq.symm⟩
  trans := by
    rintro ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨H₃, x₃⟩ ⟨A, h₁A, h₂A, hA⟩ ⟨B, h₂B, h₃B, hB⟩
    let C := supFG A B
    have hAC : A.val ≤ C.val := le_supFG_left A B
    have hBC : B.val ≤ C.val := le_supFG_right A B
    refine ⟨C, h₁A.trans hAC, h₃B.trans hBC, ?_⟩
    rw [← transMap_comp_apply h₁A hAC x₁, ← transMap_comp_apply h₃B hBC x₃, hA,
      transMap_comp_apply h₂A hAC x₂, ← transMap_comp_apply h₂B hBC x₂, hB]

private def malcevSetoid (G : Type u) [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G] :
    Setoid (Σ H : FGSub G, Piece H) where
  r := malcevRel
  iseqv := malcevRel_equivalence G

/-- The **Mal'cev completion** of a torsion-free locally nilpotent group `G`, constructed as
the directed colimit of the rational completions `MalcevRat` of its finitely generated
subgroups. -/
def MalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G] :
    Type u := Quotient (malcevSetoid G)

private def mkMC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) (x : Piece H) : MalcevCompletion G := Quotient.mk (malcevSetoid G) ⟨H, x⟩

private lemma mkMC_transMap {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    {H₁ H₂ : FGSub G} (h : H₁.val ≤ H₂.val) (x : Piece H₁) :
    mkMC H₂ (transMap h x) = mkMC H₁ x :=
  Quotient.sound ⟨H₂, le_refl _, h, by rw [transMap_refl]; rfl⟩

private lemma mkMC_eq_iff {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    {H : FGSub G} {x y : Piece H} : mkMC H x = mkMC H y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨H₃, h₁, _, heq⟩ := Quotient.exact h; exact transMap_injective h₁ heq

private lemma exists_mkMC_two {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (a b : MalcevCompletion G) :
    ∃ (H : FGSub G) (x y : Piece H), a = mkMC H x ∧ b = mkMC H y :=
  Quotient.inductionOn₂ a b fun ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ↦
    ⟨supFG H₁ H₂, transMap (le_supFG_left H₁ H₂) x₁, transMap (le_supFG_right H₁ H₂) x₂,
      (mkMC_transMap (le_supFG_left H₁ H₂) x₁).symm,
      (mkMC_transMap (le_supFG_right H₁ H₂) x₂).symm⟩

private lemma exists_mkMC_three {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (a b c : MalcevCompletion G) :
    ∃ (H : FGSub G) (x y z : Piece H), a = mkMC H x ∧ b = mkMC H y ∧ c = mkMC H z := by
  obtain ⟨H₁₂, x₁, y₁, rfl, rfl⟩ := exists_mkMC_two a b
  refine Quotient.inductionOn c fun ⟨H₃, z₁⟩ ↦ ?_
  let H := supFG H₁₂ H₃
  exact ⟨H, transMap (le_supFG_left H₁₂ H₃) x₁, transMap (le_supFG_left H₁₂ H₃) y₁,
    transMap (le_supFG_right H₁₂ H₃) z₁, (mkMC_transMap (le_supFG_left H₁₂ H₃) x₁).symm,
    (mkMC_transMap (le_supFG_left H₁₂ H₃) y₁).symm,
    (mkMC_transMap (le_supFG_right H₁₂ H₃) z₁).symm⟩

private noncomputable def mulMC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G] :
    MalcevCompletion G → MalcevCompletion G → MalcevCompletion G :=
  Quotient.lift₂
    (fun ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ↦
      mkMC (supFG H₁ H₂)
        (transMap (le_supFG_left H₁ H₂) x₁ * transMap (le_supFG_right H₁ H₂) x₂))
    (by
      rintro ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨H₁', x₁'⟩ ⟨H₂', x₂'⟩ ⟨A, h₁A, h₁'A, hA⟩ ⟨B, h₂B, h₂'B, hB⟩
      apply Quotient.sound
      let C := supFG A B
      have hAC : A.val ≤ C.val := le_supFG_left A B
      have hBC : B.val ≤ C.val := le_supFG_right A B
      have hL : (supFG H₁ H₂).val ≤ C.val := sup_le (h₁A.trans hAC) (h₂B.trans hBC)
      have hR : (supFG H₁' H₂').val ≤ C.val := sup_le (h₁'A.trans hAC) (h₂'B.trans hBC)
      refine ⟨C, hL, hR, ?_⟩
      change transMap hL (transMap (le_supFG_left H₁ H₂) x₁ *
          transMap (le_supFG_right H₁ H₂) x₂) =
        transMap hR (transMap (le_supFG_left H₁' H₂') x₁' *
          transMap (le_supFG_right H₁' H₂') x₂')
      rw [map_mul, map_mul, transMap_comp_apply, transMap_comp_apply, transMap_comp_apply,
        transMap_comp_apply, ← transMap_comp_apply h₁A hAC x₁,
        ← transMap_comp_apply h₂B hBC x₂, ← transMap_comp_apply h₁'A hAC x₁',
        ← transMap_comp_apply h₂'B hBC x₂', hA, hB])

private noncomputable def invMC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G] :
    MalcevCompletion G → MalcevCompletion G :=
  Quotient.lift (fun ⟨H, x⟩ ↦ mkMC H x⁻¹)
    (by
      rintro ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨A, h₁A, h₂A, hA⟩
      apply Quotient.sound; refine ⟨A, h₁A, h₂A, ?_⟩
      change transMap h₁A x₁⁻¹ = transMap h₂A x₂⁻¹; rw [map_inv, map_inv, hA])

private lemma mkMC_one_aux {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) : mkMC H 1 = mkMC (botFG G) 1 :=
  Quotient.sound ⟨H, le_refl _, bot_le, by dsimp; rw [transMap_refl, map_one, map_one]⟩

private lemma mkMC_mul_aux {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) (x y : Piece H) : mulMC (mkMC H x) (mkMC H y) = mkMC H (x * y) := by
  change mkMC (supFG H H)
    (transMap (le_supFG_left H H) x * transMap (le_supFG_right H H) y) = mkMC H (x * y)
  have hle : H.val ≤ (supFG H H).val := le_supFG_left H H
  rw [← map_mul (transMap hle) x y]; exact mkMC_transMap hle (x * y)

private lemma mkMC_inv_aux {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) (x : Piece H) : invMC (mkMC H x) = mkMC H x⁻¹ := rfl

private lemma mul_assoc_MC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (a b c : MalcevCompletion G) : mulMC (mulMC a b) c = mulMC a (mulMC b c) := by
  obtain ⟨H, x, y, z, rfl, rfl, rfl⟩ := exists_mkMC_three a b c
  simp only [mkMC_mul_aux, mul_assoc]

private lemma one_mul_MC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (a : MalcevCompletion G) : mulMC (mkMC (botFG G) 1) a = a := by
  refine Quotient.inductionOn a fun ⟨H, x⟩ ↦ ?_
  change mulMC (mkMC (botFG G) 1) (mkMC H x) = mkMC H x
  rw [← mkMC_one_aux H, mkMC_mul_aux, one_mul]

private lemma mul_one_MC {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (a : MalcevCompletion G) : mulMC a (mkMC (botFG G) 1) = a := by
  refine Quotient.inductionOn a fun ⟨H, x⟩ ↦ ?_
  change mulMC (mkMC H x) (mkMC (botFG G) 1) = mkMC H x
  rw [← mkMC_one_aux H, mkMC_mul_aux, mul_one]

private lemma inv_mul_cancel_MC {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (a : MalcevCompletion G) :
    mulMC (invMC a) a = mkMC (botFG G) 1 := by
  refine Quotient.inductionOn a fun ⟨H, x⟩ ↦ ?_
  change mulMC (invMC (mkMC H x)) (mkMC H x) = mkMC (botFG G) 1
  rw [mkMC_inv_aux, mkMC_mul_aux, inv_mul_cancel, mkMC_one_aux]

/-- Group structure on `MalcevCompletion G`. -/
@[no_expose]
noncomputable instance instGroupMalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : Group (MalcevCompletion G) where
  mul := mulMC
  one := mkMC (botFG G) 1
  inv := invMC
  mul_assoc := mul_assoc_MC
  one_mul := one_mul_MC
  mul_one := mul_one_MC
  inv_mul_cancel := inv_mul_cancel_MC

private noncomputable def emb {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) : Piece H →* MalcevCompletion G where
  toFun := mkMC H
  map_one' := by exact mkMC_one_aux H
  map_mul' := fun x y ↦ by exact (mkMC_mul_aux H x y).symm

private lemma emb_injective {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    (H : FGSub G) : Function.Injective (emb H) := fun _ _ ↦ mkMC_eq_iff.mp

private lemma emb_transMap {G : Type u} [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    {H₁ H₂ : FGSub G} (h : H₁.val ≤ H₂.val) (x : Piece H₁) : emb H₂ (transMap h x) = emb H₁ x :=
  mkMC_transMap h x

/-- `MalcevCompletion G` is locally nilpotent (`Group.IsLocallyNilpotent`). -/
instance instIsLocallyNilpotentMalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : IsLocallyNilpotent (MalcevCompletion G) := by
  refine isLocallyNilpotent_of_directed_iSup_eq_top (H := fun H : FGSub G ↦ (emb H).range) ?_ ?_ ?_
  · intro H₁ H₂; refine ⟨supFG H₁ H₂, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨transMap (le_supFG_left H₁ H₂) x, emb_transMap _ x⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨transMap (le_supFG_right H₁ H₂) x, emb_transMap _ x⟩
  · rw [eq_top_iff]; intro q _
    refine Quotient.inductionOn q fun ⟨H, x⟩ ↦ Subgroup.mem_iSup_of_mem H ⟨x, rfl⟩
  · intro H
    have hinj : Function.Injective (emb H).rangeRestrict :=
      fun _ _ h ↦ emb_injective H (Subtype.ext_iff.mp h)
    have hsurj : Function.Surjective (emb H).rangeRestrict :=
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    exact (_root_.MulEquiv.isLocallyNilpotent_iff
      (MulEquiv.ofBijective (emb H).rangeRestrict ⟨hinj, hsurj⟩).symm).mpr
      IsLocallyNilpotent.of_isNilpotent

/-- `MalcevCompletion G` is divisible (`Group.IsDivisible`). -/
instance instIsDivisibleMalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : IsDivisible (MalcevCompletion G) where
  exists_pow_eq q n hn := by
    refine Quotient.inductionOn q fun ⟨H, x⟩ ↦ ?_
    obtain ⟨y, hy⟩ := (instIsDivisibleMalcevRat (fgIsMalcevBasis H)).exists_pow_eq x n hn
    exact ⟨emb H y, by change (emb H y) ^ n = emb H x; rw [← map_pow, hy]⟩

/-- `MalcevCompletion G` is torsion-free (`IsMulTorsionFree`). -/
instance instIsMulTorsionFreeMalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : IsMulTorsionFree (MalcevCompletion G) := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one]
  intro n hn q hqn
  induction q using Quotient.inductionOn with
  | _ p =>
    obtain ⟨H, x⟩ := p
    have hpow : (emb H x) ^ n = 1 := hqn
    rw [← map_pow, ← (emb H).map_one] at hpow
    have hx1 : x ^ n = 1 := emb_injective H hpow
    have hx : x = 1 :=
      (Group.isMulTorsionFree_iff_pow_eq_one.mp
        (instIsMulTorsionFreeMalcevRat (fgIsMalcevBasis H))) n hn x hx1
    change emb H x = 1; rw [hx, map_one]

/-- Canonical embedding `G →* MalcevCompletion G`. -/
noncomputable def toMalcevCompletion (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : G →* MalcevCompletion G where
  toFun g := emb (singletonFG g)
    (MalcevRat.incl (fgIsMalcevBasis (singletonFG g)) ⟨g, Subgroup.subset_closure rfl⟩)
  map_one' := by
    have h1 : MalcevRat.incl (fgIsMalcevBasis (singletonFG (1 : G)))
        ⟨1, Subgroup.subset_closure rfl⟩ = 1 := map_one _
    change emb _ _ = 1; rw [h1, map_one]
  map_mul' g₁ g₂ := by
    let H₁ := singletonFG g₁
    let H₂ := singletonFG g₂
    let H₁₂ := singletonFG (g₁ * g₂)
    let H := supFG (supFG H₁ H₂) H₁₂
    have h1 : H₁.val ≤ H.val := (le_supFG_left H₁ H₂).trans (le_supFG_left (supFG H₁ H₂) H₁₂)
    have h2 : H₂.val ≤ H.val := (le_supFG_right H₁ H₂).trans (le_supFG_left (supFG H₁ H₂) H₁₂)
    have h12 : H₁₂.val ≤ H.val := le_supFG_right (supFG H₁ H₂) H₁₂
    have heq : ∀ {x : G} {Hx : FGSub G} (hx : x ∈ Hx.val) (hxH : Hx.val ≤ H.val),
        emb Hx (MalcevRat.incl (fgIsMalcevBasis Hx) ⟨x, hx⟩) =
          emb H (MalcevRat.incl (fgIsMalcevBasis H) ⟨x, hxH hx⟩) := fun hx hxH ↦ by
      rw [← emb_transMap hxH]; congr 1
      change MalcevRat.liftHom _ _ (Subgroup.inclusion hxH) (MalcevRat.incl _ _) = _
      rw [MalcevRat.liftHom_incl]; rfl
    change emb H₁₂ _ = emb H₁ _ * emb H₂ _
    rw [heq (Subgroup.subset_closure rfl) h12, heq (Subgroup.subset_closure rfl) h1,
      heq (Subgroup.subset_closure rfl) h2, ← map_mul, ← map_mul]
    rfl

private lemma toMalcevCompletion_eq_emb {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] {H : FGSub G} {g : G} (hg : g ∈ H.val) :
    toMalcevCompletion G g = emb H (MalcevRat.incl (fgIsMalcevBasis H) ⟨g, hg⟩) := by
  have hle : (singletonFG g).val ≤ H.val :=
    (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hg)
  change emb (singletonFG g) _ = _; rw [← emb_transMap hle]; congr 1
  change MalcevRat.liftHom _ _ (Subgroup.inclusion hle) (MalcevRat.incl _ _) = _
  rw [MalcevRat.liftHom_incl]; rfl

/-- The canonical homomorphism `Group.toMalcevCompletion G : G →* MalcevCompletion G` is
injective. -/
theorem toMalcevCompletion_injective (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : Function.Injective (toMalcevCompletion G) := by
  intro g₁ g₂ h
  let H := supFG (singletonFG g₁) (singletonFG g₂)
  have hg₁ : g₁ ∈ H.val :=
    le_supFG_left (singletonFG g₁) (singletonFG g₂) (Subgroup.subset_closure rfl)
  have hg₂ : g₂ ∈ H.val :=
    le_supFG_right (singletonFG g₁) (singletonFG g₂) (Subgroup.subset_closure rfl)
  rw [toMalcevCompletion_eq_emb hg₁, toMalcevCompletion_eq_emb hg₂] at h
  exact congrArg Subtype.val (MalcevRat.incl_injective _ (emb_injective H h))

/-- The image of `Group.toMalcevCompletion G` has isolator equal to `⊤` in
`MalcevCompletion G`. -/
theorem isolator_range_toMalcevCompletion_eq_top (G : Type u) [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] : (toMalcevCompletion G).range.isolator = ⊤ := by
  rw [eq_top_iff]; intro q _
  refine Quotient.inductionOn q fun ⟨H, x⟩ ↦ ?_
  have hx_iso : x ∈ (MalcevRat.incl (fgIsMalcevBasis H)).range.isolator :=
    MalcevRat.isolator_range_incl_eq_top (fgIsMalcevBasis H) ▸ Subgroup.mem_top x
  obtain ⟨n, hn, y, hy⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx_iso
  change emb H x ∈ (toMalcevCompletion G).range.isolator
  rw [Subgroup.mem_isolator_iff_exists_pow_mem]
  refine ⟨n, hn, y.val, ?_⟩
  rw [toMalcevCompletion_eq_emb y.property, ← map_pow, hy]

end DirectedColimit

section UniversalProperty

/-- Rational powering `x ^ q` on `MalcevCompletion G` induced from `MalcevRat.powℚ`. -/
noncomputable def MalcevCompletion.powℚ {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (q : ℚ) : MalcevCompletion G :=
  Quotient.lift (fun ⟨H, u⟩ ↦ emb H (MalcevRat.powℚ u q))
    (by
      rintro ⟨H₁, u₁⟩ ⟨H₂, u₂⟩ ⟨A, h₁A, h₂A, hA⟩
      dsimp only; rw [← emb_transMap h₁A, ← emb_transMap h₂A]
      change emb A (transMap h₁A (MalcevRat.powℚ u₁ q)) =
        emb A (transMap h₂A (MalcevRat.powℚ u₂ q))
      rw [transMap, MalcevRat.liftHom_powℚ, transMap, MalcevRat.liftHom_powℚ]
      have hA' : transMap h₁A u₁ = transMap h₂A u₂ := hA
      simp only [transMap] at hA'
      rw [hA']) x

private lemma MalcevCompletion.powℚ_emb {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (H : FGSub G) (u : Piece H) (q : ℚ) :
    MalcevCompletion.powℚ (emb H u) q = emb H (MalcevRat.powℚ u q) := rfl

/-- `MalcevCompletion.powℚ x 0 = 1`. -/
@[simp]
theorem MalcevCompletion.powℚ_zero {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) : MalcevCompletion.powℚ x 0 = 1 := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change MalcevCompletion.powℚ (emb H u) 0 = 1
  rw [MalcevCompletion.powℚ_emb, MalcevRat.powℚ_zero, map_one]

/-- `MalcevCompletion.powℚ x 1 = x`. -/
@[simp]
theorem MalcevCompletion.powℚ_one {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) : MalcevCompletion.powℚ x 1 = x := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change MalcevCompletion.powℚ (emb H u) 1 = emb H u
  rw [MalcevCompletion.powℚ_emb, MalcevRat.powℚ_one]

/-- `MalcevCompletion.powℚ 1 q = 1`. -/
@[simp]
theorem MalcevCompletion.one_powℚ {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (q : ℚ) : MalcevCompletion.powℚ (1 : MalcevCompletion G) q = 1 := by
  have h1 : (1 : MalcevCompletion G) = emb (botFG G) 1 := (emb (botFG G)).map_one.symm
  rw [h1, MalcevCompletion.powℚ_emb, MalcevRat.one_powℚ, map_one]

/-- `MalcevCompletion.powℚ x (-q) = (MalcevCompletion.powℚ x q)⁻¹`. -/
theorem MalcevCompletion.powℚ_neg {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (q : ℚ) :
    MalcevCompletion.powℚ x (-q) = (MalcevCompletion.powℚ x q)⁻¹ := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change MalcevCompletion.powℚ (emb H u) (-q) = (MalcevCompletion.powℚ (emb H u) q)⁻¹
  rw [MalcevCompletion.powℚ_emb, MalcevCompletion.powℚ_emb, MalcevRat.powℚ_neg, map_inv]

/-- `MalcevCompletion.powℚ x (p + q) = MalcevCompletion.powℚ x p * MalcevCompletion.powℚ x q`. -/
theorem MalcevCompletion.powℚ_add {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (p q : ℚ) :
    MalcevCompletion.powℚ x (p + q) =
      MalcevCompletion.powℚ x p * MalcevCompletion.powℚ x q := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change MalcevCompletion.powℚ (emb H u) (p + q) =
    MalcevCompletion.powℚ (emb H u) p * MalcevCompletion.powℚ (emb H u) q
  rw [MalcevCompletion.powℚ_emb, MalcevCompletion.powℚ_emb, MalcevCompletion.powℚ_emb,
    MalcevRat.powℚ_add, map_mul]

/-- `MalcevCompletion.powℚ (MalcevCompletion.powℚ x p) q = MalcevCompletion.powℚ x (p * q)`. -/
theorem MalcevCompletion.powℚ_mul {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (p q : ℚ) :
    MalcevCompletion.powℚ (MalcevCompletion.powℚ x p) q = MalcevCompletion.powℚ x (p * q) := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change MalcevCompletion.powℚ (MalcevCompletion.powℚ (emb H u) p) q =
    MalcevCompletion.powℚ (emb H u) (p * q)
  rw [MalcevCompletion.powℚ_emb, MalcevCompletion.powℚ_emb, MalcevCompletion.powℚ_emb,
    MalcevRat.powℚ_mul]

/-- Natural number powers on `MalcevCompletion G` coincide with `MalcevCompletion.powℚ`. -/
theorem MalcevCompletion.npow_eq_powℚ {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (n : ℕ) :
    x ^ n = MalcevCompletion.powℚ x (n : ℚ) := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change (emb H u) ^ n = MalcevCompletion.powℚ (emb H u) (n : ℚ)
  rw [MalcevCompletion.powℚ_emb, ← map_pow, MalcevRat.npow_eq_powℚ]

/-- Integer powers on `MalcevCompletion G` coincide with `MalcevCompletion.powℚ`. -/
theorem MalcevCompletion.zpow_eq_powℚ {G : Type u} [Group G] [IsLocallyNilpotent G]
    [IsMulTorsionFree G] (x : MalcevCompletion G) (k : ℤ) :
    x ^ k = MalcevCompletion.powℚ x (k : ℚ) := by
  refine Quotient.inductionOn x fun ⟨H, u⟩ ↦ ?_
  change (emb H u) ^ k = MalcevCompletion.powℚ (emb H u) (k : ℚ)
  rw [MalcevCompletion.powℚ_emb, ← map_zpow, MalcevRat.zpow_eq_powℚ]

/-- Homomorphism uniqueness: any two homomorphisms `MalcevCompletion G →* D` into a
torsion-free locally nilpotent group `D` that agree on `Group.toMalcevCompletion G` are equal. -/
theorem MalcevCompletion.hom_ext_of_comp_toMalcevCompletion {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D]
    {φ₁ φ₂ : MalcevCompletion G →* D}
    (h : φ₁.comp (toMalcevCompletion G) = φ₂.comp (toMalcevCompletion G)) : φ₁ = φ₂ := by
  let E : Subgroup (MalcevCompletion G) := MonoidHom.eqLocus φ₁ φ₂
  have hle : (toMalcevCompletion G).range ≤ E := by
    rintro _ ⟨g, rfl⟩; exact congrArg (fun ψ : G →* D ↦ ψ g) h
  have hsat : E.toSubmonoid.PowSaturated := by
    rw [Submonoid.powSaturated_iff_npow]; intro n x hxn
    by_cases hn : n = 0
    · exact Or.inl hn
    · right; change φ₁ (x ^ n) = φ₂ (x ^ n) at hxn; rw [map_pow, map_pow] at hxn
      exact Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree
        (Nat.pos_of_ne_zero hn) hxn
  have htop : ⊤ ≤ E := by
    rw [← isolator_range_toMalcevCompletion_eq_top G]; exact Subgroup.isolator_le hle hsat
  exact MonoidHom.ext fun x ↦ htop (Subgroup.mem_top x)

private noncomputable def mapFG {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (H : FGSub G₁) : FGSub G₂ :=
  ⟨H.val.map f,
    have : Group.FG H.val := H.property
    IsMulFG.of_surjective (f.subgroupMap H.val) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private noncomputable def subgroupMapHom {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (H : FGSub G₁) : H.val →* (mapFG f H).val :=
  (f.subgroupMap H.val).comp (MulEquiv.subgroupCongr rfl).toMonoidHom

private lemma emb_liftHom_transMap {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [IsLocallyNilpotent G₁] [IsMulTorsionFree G₁]
    [Group G₂] [IsLocallyNilpotent G₂] [IsMulTorsionFree G₂]
    (f : G₁ →* G₂) {H H' : FGSub G₁} (h : H.val ≤ H'.val) (u : Piece H) :
    emb (mapFG f H') (MalcevRat.liftHom (fgIsMalcevBasis H')
      (fgIsMalcevBasis (mapFG f H')) (subgroupMapHom f H') (transMap h u)) =
    emb (mapFG f H) (MalcevRat.liftHom (fgIsMalcevBasis H)
      (fgIsMalcevBasis (mapFG f H)) (subgroupMapHom f H) u) := by
  have hhom : ((emb (mapFG f H')).comp
      ((MalcevRat.liftHom (fgIsMalcevBasis H') (fgIsMalcevBasis (mapFG f H'))
        (subgroupMapHom f H')).comp (transMap h))) =
      (emb (mapFG f H)).comp (MalcevRat.liftHom (fgIsMalcevBasis H)
        (fgIsMalcevBasis (mapFG f H)) (subgroupMapHom f H)) := by
    refine MalcevRat.eq_of_comp_incl_eq (fgIsMalcevBasis H)
      (fun hn ↦ Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hn) ?_
    ext ⟨g, hg⟩
    simp only [MonoidHom.comp_apply, transMap, MalcevRat.liftHom_incl]
    exact (toMalcevCompletion_eq_emb (H := mapFG f H') ⟨g, h hg, rfl⟩).symm.trans
      (toMalcevCompletion_eq_emb (H := mapFG f H) ⟨g, hg, rfl⟩)
  exact congrArg (fun ψ : Piece H →* MalcevCompletion G₂ ↦ ψ u) hhom

/-- Functoriality of `Group.MalcevCompletion`: any homomorphism `f : G₁ →* G₂` induces a
canonical homomorphism `MalcevCompletion G₁ →* MalcevCompletion G₂`. -/
noncomputable def MalcevCompletion.map {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [IsLocallyNilpotent G₁] [IsMulTorsionFree G₁]
    [Group G₂] [IsLocallyNilpotent G₂] [IsMulTorsionFree G₂]
    (f : G₁ →* G₂) : MalcevCompletion G₁ →* MalcevCompletion G₂ where
  toFun := Quotient.lift
    (fun ⟨H, x⟩ ↦ emb (mapFG f H)
      (MalcevRat.liftHom (fgIsMalcevBasis H) (fgIsMalcevBasis (mapFG f H))
        (subgroupMapHom f H) x))
    (by
      rintro ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨H₃, h₁, h₂, heq⟩
      dsimp only
      rw [← emb_liftHom_transMap f h₁ x₁, ← emb_liftHom_transMap f h₂ x₂, heq])
  map_one' := by change emb (mapFG f (botFG G₁)) _ = 1; rw [map_one, map_one]
  map_mul' a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := exists_mkMC_two a b
    change emb (mapFG f (supFG H H)) (MalcevRat.liftHom _ _ (subgroupMapHom f (supFG H H))
      (transMap (le_supFG_left H H) x * transMap (le_supFG_right H H) y)) =
      emb (mapFG f H) _ * emb (mapFG f H) _
    rw [map_mul, map_mul, emb_liftHom_transMap f (le_supFG_left H H) x,
      emb_liftHom_transMap f (le_supFG_right H H) y]

/-- Evaluation of `MalcevCompletion.map f` on `toMalcevCompletion G₁ g`. -/
@[simp]
theorem MalcevCompletion.map_toMalcevCompletion {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [IsLocallyNilpotent G₁] [IsMulTorsionFree G₁]
    [Group G₂] [IsLocallyNilpotent G₂] [IsMulTorsionFree G₂]
    (f : G₁ →* G₂) (g : G₁) :
    MalcevCompletion.map f (toMalcevCompletion G₁ g) = toMalcevCompletion G₂ (f g) := by
  change MalcevCompletion.map f (emb (singletonFG g) (MalcevRat.incl _ _)) = _
  have heval : MalcevCompletion.map f (emb (singletonFG g)
      (MalcevRat.incl (fgIsMalcevBasis (singletonFG g)) ⟨g, Subgroup.subset_closure rfl⟩)) =
      emb (mapFG f (singletonFG g)) (MalcevRat.liftHom (fgIsMalcevBasis (singletonFG g))
        (fgIsMalcevBasis (mapFG f (singletonFG g))) (subgroupMapHom f (singletonFG g))
        (MalcevRat.incl (fgIsMalcevBasis (singletonFG g)) ⟨g, Subgroup.subset_closure rfl⟩)) :=
    rfl
  rw [heval, MalcevRat.liftHom_incl]
  exact (toMalcevCompletion_eq_emb (H := mapFG f (singletonFG g))
    ⟨g, Subgroup.subset_closure rfl, rfl⟩).symm

/-- Composition identity `(MalcevCompletion.map f).comp (toMalcevCompletion G₁) = ...`. -/
theorem MalcevCompletion.map_comp_toMalcevCompletion {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [IsLocallyNilpotent G₁] [IsMulTorsionFree G₁]
    [Group G₂] [IsLocallyNilpotent G₂] [IsMulTorsionFree G₂]
    (f : G₁ →* G₂) :
    (MalcevCompletion.map f).comp (toMalcevCompletion G₁) =
      (toMalcevCompletion G₂).comp f :=
  MonoidHom.ext (MalcevCompletion.map_toMalcevCompletion f)

/-- When `D` is already divisible, torsion-free, and locally nilpotent,
`Group.toMalcevCompletion D` is a group isomorphism `D ≃* MalcevCompletion D`. -/
noncomputable def toMalcevCompletionEquiv (D : Type u) [Group D] [IsLocallyNilpotent D]
    [IsMulTorsionFree D] [IsDivisible D] : D ≃* MalcevCompletion D :=
  MulEquiv.ofBijective (toMalcevCompletion D)
    ⟨toMalcevCompletion_injective D, fun q ↦ by
      have hq : q ∈ (toMalcevCompletion D).range.isolator :=
        isolator_range_toMalcevCompletion_eq_top D ▸ Subgroup.mem_top q
      obtain ⟨n, hn, d, hd⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hq
      obtain ⟨d', hd'⟩ := ‹IsDivisible D›.exists_pow_eq d n hn
      refine ⟨d', Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hn ?_⟩
      change (toMalcevCompletion D d') ^ n = q ^ n; rw [← map_pow, hd', hd]⟩

/-- Universal extension of a homomorphism `f : G →* D` into a divisible, torsion-free, locally
nilpotent group `D` to a homomorphism `MalcevCompletion G →* D`. -/
noncomputable def MalcevCompletion.lift {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    (f : G →* D) : MalcevCompletion G →* D :=
  (toMalcevCompletionEquiv D).symm.toMonoidHom.comp (MalcevCompletion.map f)

/-- Evaluation of `MalcevCompletion.lift f` on `toMalcevCompletion G g`. -/
@[simp]
theorem MalcevCompletion.lift_toMalcevCompletion {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    (f : G →* D) (g : G) :
    MalcevCompletion.lift f (toMalcevCompletion G g) = f g := by
  simp only [MalcevCompletion.lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MalcevCompletion.map_toMalcevCompletion]
  exact (toMalcevCompletionEquiv D).symm_apply_apply (f g)

/-- Composition identity `(MalcevCompletion.lift f).comp (toMalcevCompletion G) = f`. -/
theorem MalcevCompletion.lift_comp_toMalcevCompletion {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    (f : G →* D) :
    (MalcevCompletion.lift f).comp (toMalcevCompletion G) = f :=
  MonoidHom.ext (MalcevCompletion.lift_toMalcevCompletion f)

/-- Uniqueness of the universal extension `MalcevCompletion.lift f`. -/
theorem MalcevCompletion.lift_unique {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    (f : G →* D) {φ : MalcevCompletion G →* D}
    (h : φ.comp (toMalcevCompletion G) = f) :
    φ = MalcevCompletion.lift f :=
  MalcevCompletion.hom_ext_of_comp_toMalcevCompletion
    (h.trans (MalcevCompletion.lift_comp_toMalcevCompletion f).symm)

/-- Injectivity of `f : G →* D` implies injectivity of `MalcevCompletion.lift f`. -/
theorem MalcevCompletion.lift_injective {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    {f : G →* D} (hf : Function.Injective f) :
    Function.Injective (MalcevCompletion.lift f) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
  have hq_iso : q ∈ (toMalcevCompletion G).range.isolator :=
    isolator_range_toMalcevCompletion_eq_top G ▸ Subgroup.mem_top q
  obtain ⟨n, hn, g, hg⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hq_iso
  have hfg : f g = 1 := by
    rw [← MalcevCompletion.lift_toMalcevCompletion f g, hg, map_pow, MonoidHom.mem_ker.mp hq,
      one_pow]
  have hg1 : g = 1 := hf (hfg.trans (map_one f).symm)
  have hqn1 : q ^ n = 1 := by rw [← hg, hg1, map_one]
  exact Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hn
    (hqn1.trans (one_pow n).symm)

/-- Uniqueness of the Mal'cev completion up to isomorphism: if `D` is divisible, torsion-free,
and locally nilpotent and `f : G →* D` is injective with `f.range.isolator = ⊤`, then
`MalcevCompletion.lift f` is a group isomorphism `MalcevCompletion G ≃* D`. -/
noncomputable def MalcevCompletion.liftMulEquiv {G : Type u} {D : Type v}
    [Group G] [IsLocallyNilpotent G] [IsMulTorsionFree G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] [IsDivisible D]
    (f : G →* D) (hf : Function.Injective f) (hiso : f.range.isolator = ⊤) :
    MalcevCompletion G ≃* D :=
  MulEquiv.ofBijective (MalcevCompletion.lift f)
    ⟨MalcevCompletion.lift_injective hf, fun d ↦ by
      have hd : d ∈ f.range.isolator := hiso ▸ Subgroup.mem_top d
      obtain ⟨n, hn, g, hg⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hd
      obtain ⟨q, hq⟩ := (instIsDivisibleMalcevCompletion G).exists_pow_eq
        (toMalcevCompletion G g) n hn
      refine ⟨q, Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hn ?_⟩
      change (MalcevCompletion.lift f q) ^ n = d ^ n
      rw [← map_pow, hq, MalcevCompletion.lift_toMalcevCompletion, hg]⟩

end UniversalProperty

/-! ### 2. Concrete Non-Degenerate and Negative Witnesses -/

section Witnesses

/-- Negative divisibility witness: `Multiplicative ℤ` is not divisible. -/
theorem not_isDivisible_multiplicative_int : ¬ IsDivisible (Multiplicative ℤ) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_pow_eq (Multiplicative.ofAdd 1) 2 Nat.two_pos
  have h2 : (2 : ℤ) * Multiplicative.toAdd y = 1 := by
    simpa using congrArg Multiplicative.toAdd hy
  omega

private instance instIsMulTorsionFreeMultiplicativeInt :
    IsMulTorsionFree (Multiplicative ℤ) := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one]
  intro n hn x hxn
  have h0 : (n : ℤ) * Multiplicative.toAdd x = 0 := by
    simpa using congrArg Multiplicative.toAdd hxn
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr hn.ne'))

private instance instIsMulTorsionFreeMultiplicativeRat :
    IsMulTorsionFree (Multiplicative ℚ) := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one]
  intro n hn x hxn
  have h0 : (n : ℚ) * Multiplicative.toAdd x = 0 := by
    simpa using congrArg Multiplicative.toAdd hxn
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))

private instance instIsDivisibleMultiplicativeRat :
    IsDivisible (Multiplicative ℚ) where
  exists_pow_eq x n hn := by
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd x / (n : ℚ)), ?_⟩
    apply Multiplicative.toAdd.injective
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [mul_div_cancel₀ _ hn0]

/-- Explicit identification `MalcevCompletion (Multiplicative ℤ) ≃* Multiplicative ℚ`. -/
noncomputable def malcevCompletionMultiplicativeIntEquiv :
    MalcevCompletion (Multiplicative ℤ) ≃* Multiplicative ℚ :=
  let ι : Multiplicative ℤ →* Multiplicative ℚ :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ℚ)
      map_one' := rfl
      map_mul' := fun x y ↦ by apply Multiplicative.toAdd.injective; simp }
  have hι : Function.Injective ι := fun x y h ↦
    Multiplicative.toAdd.injective
      (Int.cast_injective (congrArg (fun z : Multiplicative ℚ ↦ Multiplicative.toAdd z) h))
  have hiso : ι.range.isolator = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [Subgroup.mem_isolator_iff_exists_pow_mem]
    let q : ℚ := Multiplicative.toAdd x
    refine ⟨q.den, q.pos, Multiplicative.ofAdd q.num, ?_⟩
    apply Multiplicative.toAdd.injective
    dsimp only [ι]
    simp only [toAdd_pow, nsmul_eq_mul]
    change (q.num : ℚ) = (q.den : ℚ) * q
    rw [mul_comm, Rat.mul_den_eq_num]
  MalcevCompletion.liftMulEquiv ι hι hiso

/-- Non-degenerate commutative witness: `MalcevCompletion (Multiplicative ℤ)` is nontrivial,
divisible, torsion-free, and embeds `Multiplicative ℤ` (which is not divisible) with full
isolator. -/
theorem malcevCompletion_multiplicative_int_witness :
    Nontrivial (MalcevCompletion (Multiplicative ℤ)) ∧
      IsDivisible (MalcevCompletion (Multiplicative ℤ)) ∧
      IsMulTorsionFree (MalcevCompletion (Multiplicative ℤ)) ∧
      Function.Injective (toMalcevCompletion (Multiplicative ℤ)) ∧
      (toMalcevCompletion (Multiplicative ℤ)).range.isolator = ⊤ ∧
      ¬ IsDivisible (Multiplicative ℤ) := by
  refine ⟨?_, inferInstance, inferInstance, toMalcevCompletion_injective _,
    isolator_range_toMalcevCompletion_eq_top _, not_isDivisible_multiplicative_int⟩
  exact ⟨1, toMalcevCompletion (Multiplicative ℤ) (Multiplicative.ofAdd 1), fun h ↦ by
    have h' : toMalcevCompletion (Multiplicative ℤ) 1 =
        toMalcevCompletion (Multiplicative ℤ) (Multiplicative.ofAdd 1) := (map_one _).trans h
    have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 := toMalcevCompletion_injective _ h'
    have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
    omega⟩

/-- Non-degenerate non-abelian witness via `MalcevCompletion`: `TauCeti.HeisenbergGroup ℤ`
(which is not divisible) embeds into `MalcevCompletion (TauCeti.HeisenbergGroup ℤ)`, which
is nontrivial, non-commutative, locally nilpotent, divisible, and torsion-free, with full
isolator. -/
theorem malcevCompletion_heisenberg_int_witness :
    let _ : IsLocallyNilpotent (TauCeti.HeisenbergGroup ℤ) :=
      @IsLocallyNilpotent.of_isNilpotent _ _ TauCeti.HeisenbergGroup.isMalcevBasis_int.isNilpotent
    let _ : IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) :=
      TauCeti.HeisenbergGroup.isMalcevBasis_int.isMulTorsionFree
    Nontrivial (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      IsLocallyNilpotent (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      IsDivisible (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      IsMulTorsionFree (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      ¬ IsMulCommutative (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      Function.Injective (toMalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      (toMalcevCompletion (TauCeti.HeisenbergGroup ℤ)).range.isolator = ⊤ ∧
      ¬ IsDivisible (TauCeti.HeisenbergGroup ℤ) := by
  intro _ _
  refine ⟨?_, inferInstance, inferInstance, inferInstance, ?_,
    toMalcevCompletion_injective _, isolator_range_toMalcevCompletion_eq_top _,
    not_isDivisible_heisenberg_int⟩
  · exact ⟨1, toMalcevCompletion (TauCeti.HeisenbergGroup ℤ) ⟨1, 0, 0⟩, fun h ↦ by
      have h' : toMalcevCompletion (TauCeti.HeisenbergGroup ℤ) 1 =
          toMalcevCompletion (TauCeti.HeisenbergGroup ℤ) ⟨1, 0, 0⟩ := (map_one _).trans h
      have h1 : (1 : TauCeti.HeisenbergGroup ℤ) = ⟨1, 0, 0⟩ := toMalcevCompletion_injective _ h'
      have h01 : (0 : ℤ) = 1 := congrArg TauCeti.HeisenbergGroup.x h1
      omega⟩
  · intro hcomm
    have hxy := hcomm.is_comm.comm
      (toMalcevCompletion (TauCeti.HeisenbergGroup ℤ) ⟨1, 0, 0⟩)
      (toMalcevCompletion (TauCeti.HeisenbergGroup ℤ) ⟨0, 1, 0⟩)
    rw [← map_mul, ← map_mul] at hxy
    have hz := congrArg TauCeti.HeisenbergGroup.z (toMalcevCompletion_injective _ hxy)
    simp [TauCeti.HeisenbergGroup.mul_z] at hz

end Witnesses

end Group

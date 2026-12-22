module

public import PaperLib.RingTheory.GradedResolution.TensorResolution

/-!
# Disjoint-Variable Künneth and Variable-Extension Laws for Graded Betti Numbers

Over a field `k` and finite variable types `V`, `V₁`, `V₂`, this module proves the
disjoint-variable Künneth theorem for graded Betti series, graded Betti numbers, regularity, and
projective dimension of sums of homogeneous ideals in disjoint variable sets via tensor products of
minimal graded free resolutions. As consequences, it establishes invariance under flat polynomial
extension (`Sum.inl`, `Option.some`, `Subtype.val : {u : V // u ≠ v} → V`), fresh variable-power
adjunction laws for `I_ext ⊔ (y^a)`, and concrete `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

* `TauCeti.polyBettiSeries_quotientIdealObj_disjointSum`,
  `TauCeti.polyBetti_quotientIdealObj_disjointSum`, `TauCeti.polyReg_quotientIdealObj_disjointSum`,
  `TauCeti.polyPd_quotientIdealObj_disjointSum`, `TauCeti.polyReg_ofIdealObj_disjointSum`,
  `TauCeti.polyPd_ofIdealObj_disjointSum`: disjoint-variable Künneth laws for `I₁_ext ⊔ I₂_ext`.
* `TauCeti.polyBettiSeries_quotientIdealObj_rename_inl`,
  `TauCeti.polyBetti_quotientIdealObj_rename_inl`, `TauCeti.polyReg_quotientIdealObj_rename_inl`,
  `TauCeti.polyPd_quotientIdealObj_rename_inl`, `TauCeti.polyBetti_ofIdealObj_rename_inl`,
  `TauCeti.polyReg_ofIdealObj_rename_inl`, `TauCeti.polyPd_ofIdealObj_rename_inl`, and `Option.some`
  and `Subtype.val` counterparts: flat polynomial extension invariance.
* `TauCeti.isHomogeneous_span_X_pow`, `TauCeti.isHomogeneous_span_X`,
  `TauCeti.polyReg_quotientIdealObj_rename_inl_sup_X_pow`,
  `TauCeti.polyPd_quotientIdealObj_rename_inl_sup_X_pow`,
  `TauCeti.polyReg_quotientIdealObj_rename_some_sup_X_pow`,
  `TauCeti.polyPd_quotientIdealObj_rename_some_sup_X_pow`,
  `TauCeti.polyReg_quotientIdealObj_rename_some_sup_X`,
  `TauCeti.polyPd_quotientIdealObj_rename_some_sup_X`,
  `TauCeti.polyReg_quotientIdealObj_rename_subtype_val_sup_X_pow`,
  `TauCeti.polyPd_quotientIdealObj_rename_subtype_val_sup_X_pow`,
  `TauCeti.polyReg_quotientIdealObj_rename_subtype_val_sup_X`,
  `TauCeti.polyPd_quotientIdealObj_rename_subtype_val_sup_X`: fresh variable-power adjunction laws.
* `TauCeti.witness_disjointSum_finTwo_rat`, `TauCeti.witness_flatExt_pd_sharp_finTwo_rat`:
  concrete `[Nontrivial]` witnesses on `MvPolynomial (Fin 2) ℚ`.
-/

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Disjoint-variable Künneth theorem for homogeneous ideals -/

section DisjointSumKunneth

universe u

variable {V₁ V₂ k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra
attribute [local instance] tensorModuleOfSum tensorModuleOfSum_isScalarTower

private theorem polyPd_eq_add_of_polyBettiSeries_eq_mul [Finite V₁] [Finite V₂]
    {M₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)} [Module.Finite (MvPolynomial V₁ k) M₁]
    {M₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)} [Module.Finite (MvPolynomial V₂ k) M₂]
    {M : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k)}
    [Module.Finite (MvPolynomial (V₁ ⊕ V₂) k) M]
    (hmul : polyBettiSeries M = polyBettiSeries M₁ * polyBettiSeries M₂) :
    polyPd M = polyPd M₁ + polyPd M₂ := by
  have hbot : ∀ {V : Type u} [Finite V] (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) N], polyPd N = ⊥ ↔ polyBettiSeries N = 0 := fun N ↦
    (polyPd_eq_bot_iff N).trans <|
      (polyReg_eq_bot_iff N).symm.trans (by rw [polyReg_def, Bigraded.regularity_eq_bot_iff])
  have hex : ∀ {V : Type u} [Finite V] (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) N] {d : ℕ},
      polyPd N = (d : WithBot ℕ) → ∃ j : ℤ, polyBetti N d j ≠ 0 := by
    intro V _ N _ d hd; by_contra hall; push Not at hall
    cases d with
    | zero =>
        have hreg : polyReg N = ⊥ := by
          rw [← le_bot_iff, polyReg_le_withBot_iff]; intro i j _
          cases i with
          | zero => exact hall j
          | succ m => exact (polyPd_le_iff N 0).mp hd.le (m + 1) (Nat.succ_pos m) j
        exact WithBot.coe_ne_bot (hd.symm.trans ((polyPd_eq_bot_iff N).mpr
          ((polyReg_eq_bot_iff N).mp hreg)))
    | succ m =>
        have hle : polyPd N ≤ (m : WithBot ℕ) := (polyPd_le_iff N m).mpr fun i hi j ↦ by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
          · exact hall j
          · exact (polyPd_le_iff N (m + 1)).mp hd.le i hgt j
        rw [hd] at hle; exact Nat.not_succ_le_self m (WithBot.coe_le_coe.mp hle)
  cases h1 : polyPd M₁ with
  | bot => rw [WithBot.bot_add, hbot, hmul, (hbot M₁).mp h1, zero_mul]
  | coe d₁ =>
      cases h2 : polyPd M₂ with
      | bot => rw [WithBot.add_bot, hbot, hmul, (hbot M₂).mp h2, mul_zero]
      | coe d₂ =>
          rw [← WithBot.coe_add]
          refine le_antisymm ((polyPd_le_iff M (d₁ + d₂)).mpr fun i hi j ↦ ?_) ?_
          · have hcoeff : (polyBettiSeries M).coeff ((i : ℤ), j) = 0 := by
              rw [hmul, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
              refine Finset.sum_eq_zero fun a₁ ha₁ ↦ ?_; rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
              have hne1 : (polyBettiSeries M₁).coeff a₁ ≠ 0 := Finsupp.mem_support_iff.mp ha₁
              have hne2 : (polyBettiSeries M₂).coeff a₂ ≠ 0 := Finsupp.mem_support_iff.mp ha₂
              rw [coeff_polyBettiSeries] at hne1 hne2
              split_ifs at hne1 with ha1'
              · split_ifs at hne2 with ha2'
                · have hle1 : a₁.1.toNat ≤ d₁ := by
                    by_contra hgt
                    exact hne1 ((polyPd_le_iff M₁ d₁).mp h1.le _ (Nat.lt_of_not_ge hgt) a₁.2)
                  have hle2 : a₂.1.toNat ≤ d₂ := by
                    by_contra hgt
                    exact hne2 ((polyPd_le_iff M₂ d₂).mp h2.le _ (Nat.lt_of_not_ge hgt) a₂.2)
                  have hfst := congrArg Prod.fst heq; simp only [Prod.fst_add] at hfst; omega
                · exact hne2 rfl
              · exact hne1 rfl
            simpa only [coeff_polyBettiSeries_natCast] using hcoeff
          · obtain ⟨j₁, hj₁⟩ := hex M₁ h1; obtain ⟨j₂, hj₂⟩ := hex M₂ h2
            refine le_polyPd_of_polyBetti_ne_zero (i := d₁ + d₂) (j := j₁ + j₂) ?_
            rw [← coeff_polyBettiSeries_natCast, hmul, AddMonoidAlgebra.coeff_mul]
            have hm1 : ((d₁ : ℤ), j₁) ∈ (polyBettiSeries M₁).coeff.support := by
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff]; simpa using hj₁
            have hm2 : ((d₂ : ℤ), j₂) ∈ (polyBettiSeries M₂).coeff.support := by
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff]; simpa using hj₂
            have hpos : 0 < (polyBettiSeries M₁).coeff ((d₁ : ℤ), j₁) *
                (polyBettiSeries M₂).coeff ((d₂ : ℤ), j₂) := by
              simpa [coeff_polyBettiSeries_natCast] using
                Nat.mul_pos (Nat.pos_of_ne_zero hj₁) (Nat.pos_of_ne_zero hj₂)
            have hle : (polyBettiSeries M₁).coeff ((d₁ : ℤ), j₁) *
                (polyBettiSeries M₂).coeff ((d₂ : ℤ), j₂) ≤
                (polyBettiSeries M₁).coeff.sum fun a₁ b₁ ↦
                  (polyBettiSeries M₂).coeff.sum fun a₂ b₂ ↦
                    if a₁ + a₂ = (((d₁ + d₂ : ℕ) : ℤ), j₁ + j₂) then b₁ * b₂ else 0 := by
              rw [Finsupp.sum]
              refine le_trans ?_ (Finset.single_le_sum (f := fun a₁ ↦
                (polyBettiSeries M₂).coeff.sum fun a₂ b₂ ↦
                  if a₁ + a₂ = (((d₁ + d₂ : ℕ) : ℤ), j₁ + j₂) then
                    (polyBettiSeries M₁).coeff a₁ * b₂ else 0) (fun _ _ ↦ Nat.zero_le _) hm1)
              rw [Finsupp.sum]
              refine le_trans ?_ (Finset.single_le_sum (f := fun a₂ ↦
                if ((d₁ : ℤ), j₁) + a₂ = (((d₁ + d₂ : ℕ) : ℤ), j₁ + j₂) then
                  (polyBettiSeries M₁).coeff ((d₁ : ℤ), j₁) *
                    (polyBettiSeries M₂).coeff a₂ else 0) (fun _ _ ↦ Nat.zero_le _) hm2)
              have hpair : ((d₁ : ℤ), j₁) + ((d₂ : ℤ), j₂) = (((d₁ + d₂ : ℕ) : ℤ), j₁ + j₂) := by
                ext <;> simp
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpair h)]
            exact Nat.ne_of_gt (lt_of_lt_of_le hpos hle)

/-- **Disjoint-variable Künneth theorem (bigraded Betti series)**: the bigraded Betti series of
`MvPolynomial (V₁ ⊕ V₂) k ⧸ (I₁_ext ⊔ I₂_ext)` is the convolution product of those of `S₁ ⧸ I₁`
and `S₂ ⧸ I₂`. -/
public theorem polyBettiSeries_quotientIdealObj_disjointSum [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    polyBettiSeries (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyBettiSeries (quotientIdealObj V₁ k I₁ hI₁) *
        polyBettiSeries (quotientIdealObj V₂ k I₂ hI₂) := by
  let e := tensorQuotientIdealIso I₁ hI₁ I₂ hI₂
  have : Module.Finite (MvPolynomial (V₁ ⊕ V₂) k)
      (tensorGradedObj (quotientIdealObj V₁ k I₁ hI₁) (quotientIdealObj V₂ k I₂ hI₂)) :=
    Module.Finite.equiv (LinearEquiv.ofLinearMap e.inv.hom e.hom.hom
      (congrArg GradedModuleCat.Hom.hom e.hom_inv_id)
      (congrArg GradedModuleCat.Hom.hom e.inv_hom_id))
  rw [← polyBettiSeries_of_iso e, polyBettiSeries_tensorGradedObj]

/-- **Disjoint-variable Künneth theorem (graded Betti numbers)**: `polyBetti` of `S ⧸ (I₁ + I₂)`
in bidegree `(n, j)` is the convolution coefficient of the Betti series of `S₁ ⧸ I₁` and
`S₂ ⧸ I₂`. -/
public theorem polyBetti_quotientIdealObj_disjointSum [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (n : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) n j =
      (polyBettiSeries (quotientIdealObj V₁ k I₁ hI₁) *
        polyBettiSeries (quotientIdealObj V₂ k I₂ hI₂)).coeff ((n : ℤ), j) := by
  rw [← polyBettiSeries_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂, coeff_polyBettiSeries_natCast]

/-- **Disjoint-variable Künneth theorem (regularity)**:
`polyReg (S / (I₁ + I₂)) = polyReg (S₁ / I₁) + polyReg (S₂ / I₂)`. -/
public theorem polyReg_quotientIdealObj_disjointSum [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    polyReg (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyReg (quotientIdealObj V₁ k I₁ hI₁) + polyReg (quotientIdealObj V₂ k I₂ hI₂) := by
  rw [polyReg_def, polyReg_def, polyReg_def,
    polyBettiSeries_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂, Bigraded.regularity_mul]

/-- **Disjoint-variable Künneth theorem (projective dimension)**:
`polyPd (S / (I₁ + I₂)) = polyPd (S₁ / I₁) + polyPd (S₂ / I₂)`. -/
public theorem polyPd_quotientIdealObj_disjointSum [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    polyPd (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyPd (quotientIdealObj V₁ k I₁ hI₁) + polyPd (quotientIdealObj V₂ k I₂ hI₂) :=
  polyPd_eq_add_of_polyBettiSeries_eq_mul
    (polyBettiSeries_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂)

private theorem disjointSum_ne_bot_of_ne_bot {I₁ : Ideal (MvPolynomial V₁ k)}
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₁ : I₁ ≠ ⊥) :
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ ≠ ⊥ := fun hbot ↦
  hI₁ <| (Submodule.eq_bot_iff _).mpr fun f hf ↦
    MvPolynomial.rename_injective Sum.inl Sum.inl_injective <| by
      simpa using (Submodule.eq_bot_iff _).mp hbot _
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

private theorem disjointSum_ne_top_of_ne_top [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hI₂top : I₂ ≠ ⊤) :
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ ≠ ⊤ := fun htop ↦ by
  have : Nontrivial (MvPolynomial V₁ k ⧸ I₁) := Ideal.Quotient.nontrivial_iff.mpr hI₁top
  have : Nontrivial (MvPolynomial V₂ k ⧸ I₂) := Ideal.Quotient.nontrivial_iff.mpr hI₂top
  have h1 : polyReg (quotientIdealObj V₁ k I₁ hI₁) ≠ ⊥ := fun h ↦
    not_subsingleton (MvPolynomial V₁ k ⧸ I₁) ((polyReg_eq_bot_iff _).mp h)
  have h2 : polyReg (quotientIdealObj V₂ k I₂ hI₂) ≠ ⊥ := fun h ↦
    not_subsingleton (MvPolynomial V₂ k ⧸ I₂) ((polyReg_eq_bot_iff _).mp h)
  have hsum := polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂
  have hsub : Subsingleton (MvPolynomial (V₁ ⊕ V₂) k ⧸
      (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)) := by
    rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
  have hbot : polyReg (quotientIdealObj (V₁ ⊕ V₂) k _
      ((isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂))) = ⊥ :=
    (polyReg_eq_bot_iff _).mpr hsub
  rw [hbot] at hsum
  cases hr₁ : polyReg (quotientIdealObj V₁ k I₁ hI₁) with
  | bot => exact h1 hr₁
  | coe a₁ =>
      cases hr₂ : polyReg (quotientIdealObj V₂ k I₂ hI₂) with
      | bot => exact h2 hr₂
      | coe a₂ => rw [hr₁, hr₂, ← WithBot.coe_add] at hsum; exact WithBot.bot_ne_coe hsum

/-- **Disjoint-variable Künneth theorem (regularity of ideals)**: for nonzero proper homogeneous
ideals `I₁`, `I₂`, `polyReg (I₁_ext ⊔ I₂_ext) + 1 = polyReg I₁ + polyReg I₂`. -/
public theorem polyReg_ofIdealObj_disjointSum [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤) :
    polyReg (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) + 1 =
      polyReg (ofIdealObj V₁ k I₁ hI₁) + polyReg (ofIdealObj V₂ k I₂ hI₂) := by
  have hJbot := disjointSum_ne_bot_of_ne_bot (I₂ := I₂) hI₁bot
  have hJtop := disjointSum_ne_top_of_ne_top hI₁ hI₁top hI₂ hI₂top
  rw [← polyReg_quotientIdealObj_add_one
        ((isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂))
        hJbot hJtop,
    ← polyReg_quotientIdealObj_add_one hI₁ hI₁bot hI₁top,
    ← polyReg_quotientIdealObj_add_one hI₂ hI₂bot hI₂top,
    polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂]
  abel

private theorem subsingleton_ofIdealObj_iff {V : Type u} (J : Ideal (MvPolynomial V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) :
    Subsingleton (ofIdealObj V k J hJ) ↔ J = ⊥ :=
  ⟨fun _ ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : J) 0),
   fun h ↦ by
      subst h; exact ⟨fun x y ↦ Subtype.ext (by
        rw [(Submodule.mem_bot (R := MvPolynomial V k)).mp x.property,
          (Submodule.mem_bot (R := MvPolynomial V k)).mp y.property])⟩⟩

/-- **Disjoint-variable Künneth theorem (projective dimension of ideals)**: for nonzero proper
homogeneous ideals `I₁`, `I₂`, `polyPd (I₁_ext ⊔ I₂_ext) = polyPd I₁ + polyPd I₂ + 1`. -/
public theorem polyPd_ofIdealObj_disjointSum [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤) :
    polyPd (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup
          (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyPd (ofIdealObj V₁ k I₁ hI₁) + polyPd (ofIdealObj V₂ k I₂ hI₂) + 1 := by
  have hJbot := disjointSum_ne_bot_of_ne_bot (I₂ := I₂) hI₁bot
  have hJtop := disjointSum_ne_top_of_ne_top hI₁ hI₁top hI₂ hI₂top
  have h := polyPd_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂
  rw [← polyPd_ofIdealObj_add_one
        ((isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂))
        hJbot hJtop,
    ← polyPd_ofIdealObj_add_one hI₁ hI₁bot hI₁top,
    ← polyPd_ofIdealObj_add_one hI₂ hI₂bot hI₂top] at h
  have hne : ∀ {V : Type u} [Finite V] {J : Ideal (MvPolynomial V k)}
      (hJ : J.IsHomogeneous (mvPolynomialGrade V k)),
      J ≠ ⊥ → polyPd (ofIdealObj V k J hJ) ≠ ⊥ := fun hJ hJb hp ↦
    hJb ((subsingleton_ofIdealObj_iff _ hJ).mp ((polyPd_eq_bot_iff _).mp hp))
  cases hpJ : polyPd (ofIdealObj (V₁ ⊕ V₂) k _
      ((isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂))) with
  | bot => exact absurd hpJ (hne _ hJbot)
  | coe a =>
      cases hp₁ : polyPd (ofIdealObj V₁ k I₁ hI₁) with
      | bot => exact absurd hp₁ (hne _ hI₁bot)
      | coe b₁ =>
          cases hp₂ : polyPd (ofIdealObj V₂ k I₂ hI₂) with
          | bot => exact absurd hp₂ (hne _ hI₂bot)
          | coe b₂ =>
              rw [hpJ, hp₁, hp₂] at h
              have heq : a + 1 = b₁ + 1 + (b₂ + 1) := by
                simpa only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] using h
              simpa only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] using
                (show a = b₁ + b₂ + 1 by omega)

/-! ### 2. Flat polynomial extension laws (`Sum.inl`) -/

private theorem polyBettiSeries_regular {V : Type u} [Finite V] :
    polyBettiSeries (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) = 1 := by
  ext ⟨i, j⟩
  rw [coeff_polyBettiSeries, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, show (0 : ℤ × ℤ) = (0, 0) from rfl]
  cases i with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        polyBetti_regular, Prod.mk.injEq]
      by_cases h : n = 0 ∧ j = 0 <;> simp [h]
  | negSucc n =>
      have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
      simp [hneg]

private theorem isHomogeneous_bot {V : Type u} :
    (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k) := fun _ _ hx ↦ by
  rw [Submodule.mem_bot] at hx; subst hx; simp

private noncomputable def quotientBotIsoRegular {V : Type u} :
    quotientIdealObj V k ⊥ isHomogeneous_bot ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k) := by
  let e := RingEquiv.quotientBot (MvPolynomial V k)
  refine GradedModuleCat.isoMk
    { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
      right_inv := e.apply_symm_apply, map_add' := e.map_add,
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
        exact map_mul e (Ideal.Quotient.mk ⊥ r) (Ideal.Quotient.mk ⊥ a) } fun p x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
  change Ideal.Quotient.mk ⊥ a ∈ (quotientIdealObj V k ⊥ isHomogeneous_bot).grading.piece p ↔
    a ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p
  rw [mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
  exact ⟨fun ⟨b, hb, hmk⟩ ↦ (sub_eq_zero.mp (Ideal.Quotient.eq.mp hmk)) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- Flat polynomial extension along `Sum.inl` preserves `polyBettiSeries` of `quotientIdealObj`. -/
public theorem polyBettiSeries_quotientIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k)) :
    polyBettiSeries (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) =
      polyBettiSeries (quotientIdealObj V₁ k I hI) := by
  have hJ : Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom (⊥ : Ideal (MvPolynomial V₂ k)) =
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I := by simp
  have h1 := polyBettiSeries_quotientIdealObj_disjointSum I hI (⊥ : Ideal (MvPolynomial V₂ k))
    isHomogeneous_bot
  rw [polyBettiSeries_of_iso quotientBotIsoRegular, polyBettiSeries_regular, mul_one] at h1
  exact (polyBettiSeries_of_iso (eqToIso (by congr 1; exact hJ.symm))).trans h1

/-- Flat polynomial extension along `Sum.inl` preserves `polyBetti` of `quotientIdealObj`. -/
public theorem polyBetti_quotientIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) i j =
      polyBetti (quotientIdealObj V₁ k I hI) i j := by
  rw [← coeff_polyBettiSeries_natCast, polyBettiSeries_quotientIdealObj_rename_inl I hI,
    coeff_polyBettiSeries_natCast]

/-- Flat polynomial extension along `Sum.inl` preserves `polyReg` of `quotientIdealObj`. -/
public theorem polyReg_quotientIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k)) :
    polyReg (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) =
      polyReg (quotientIdealObj V₁ k I hI) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_quotientIdealObj_rename_inl I hI]

/-- Flat polynomial extension along `Sum.inl` preserves `polyPd` of `quotientIdealObj`. -/
public theorem polyPd_quotientIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k)) :
    polyPd (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) =
      polyPd (quotientIdealObj V₁ k I hI) := by
  have h1 := polyPd_quotientIdealObj_disjointSum I hI (⊥ : Ideal (MvPolynomial V₂ k))
    isHomogeneous_bot
  rw [polyPd_of_iso quotientBotIsoRegular, polyPd_regular, add_zero] at h1
  have hJ : Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom (⊥ : Ideal (MvPolynomial V₂ k)) =
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I := by simp
  exact (polyPd_of_iso (eqToIso (by congr 1; exact hJ.symm))).trans h1

private theorem isHomogeneous_top {V : Type u} :
    (⊤ : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k) :=
  fun _ _ _ ↦ Submodule.mem_top

private noncomputable def ofIdealTopIsoRegular {V : Type u} :
    ofIdealObj V k ⊤ isHomogeneous_top ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k) :=
  GradedModuleCat.isoMk
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, Submodule.mem_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } fun p x ↦ by
    change x ∈ (ofIdealObj V k ⊤ isHomogeneous_top).grading.piece p ↔
      x.val ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p
    rw [GradedModuleCat.mem_ofIdeal_piece_iff, InternalGrading.ofDecomposition_piece]

/-- Flat polynomial extension along `Sum.inl` preserves `polyBetti` of `ofIdealObj`. -/
public theorem polyBetti_ofIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k))
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) i j =
      polyBetti (ofIdealObj V₁ k I hI) i j := by
  by_cases hItop : I = ⊤
  · subst hItop
    let f : MvPolynomial V₁ k →+* MvPolynomial (V₁ ⊕ V₂) k :=
      (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
    have hmapTop : Ideal.map f ⊤ = ⊤ := Ideal.map_top f
    have heq : ofIdealObj (V₁ ⊕ V₂) k (Ideal.map f ⊤)
        (isHomogeneous_map_rename Sum.inl hI) =
        ofIdealObj (V₁ ⊕ V₂) k ⊤ isHomogeneous_top := by congr 1
    rw [polyBetti_of_iso (eqToIso heq ≪≫ ofIdealTopIsoRegular),
      polyBetti_of_iso (ofIdealTopIsoRegular (V := V₁)), polyBetti_regular, polyBetti_regular]
  · have hItop' : Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom I ≠ ⊤ := by
      simpa using disjointSum_ne_top_of_ne_top hI hItop (I₂ := ⊥) isHomogeneous_bot bot_ne_top
    rw [polyBetti_ofIdealObj_eq_succ_quotient (isHomogeneous_map_rename Sum.inl hI) hItop',
      polyBetti_ofIdealObj_eq_succ_quotient hI hItop,
      polyBetti_quotientIdealObj_rename_inl I hI]

/-- Flat polynomial extension along `Sum.inl` preserves `polyReg` of `ofIdealObj`. -/
public theorem polyReg_ofIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k)) :
    polyReg (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) =
      polyReg (ofIdealObj V₁ k I hI) := by
  rw [polyReg_def, polyReg_def]; congr 1; ext ⟨m, j⟩
  simp only [coeff_polyBettiSeries, polyBetti_ofIdealObj_rename_inl I hI]

/-- Flat polynomial extension along `Sum.inl` preserves `polyPd` of `ofIdealObj`. -/
public theorem polyPd_ofIdealObj_rename_inl [Finite V₁] [Finite V₂]
    (I : Ideal (MvPolynomial V₁ k)) (hI : I.IsHomogeneous (mvPolynomialGrade V₁ k)) :
    polyPd (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I)
        (isHomogeneous_map_rename Sum.inl hI)) =
      polyPd (ofIdealObj V₁ k I hI) := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot =>
      rw [le_bot_iff, le_bot_iff, polyPd_eq_bot_iff, polyPd_eq_bot_iff,
        subsingleton_ofIdealObj_iff, subsingleton_ofIdealObj_iff]
      exact ⟨fun h ↦ by_contra fun hne ↦ by
          have := disjointSum_ne_bot_of_ne_bot (I₂ := (⊥ : Ideal (MvPolynomial V₂ k))) hne
          rw [Ideal.map_bot, sup_bot_eq] at this; exact this h,
        fun h ↦ by simp [h]⟩
  | coe n =>
      exact (polyPd_le_iff _ n).trans <|
        (forall₂_congr fun i _ ↦ forall_congr' fun j ↦ by
          rw [polyBetti_ofIdealObj_rename_inl I hI]).trans (polyPd_le_iff _ n).symm

end DisjointSumKunneth

/-! ### 3. Single-variable extension (`Option.some`, `Subtype.val`) and variable-power adjunction -/

section OptionAndVarPower

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private theorem polyBetti_quot_of_renameEquiv_eq {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj V₂ k I₂ hI₂) i j =
      polyBetti (quotientIdealObj V₁ k I₁ hI₁) i j :=
  (polyBetti_of_iso (eqToIso (by congr 1; exact hmap.symm)) i j).trans
    (polyBetti_quotientIdealObj_renameEquiv e I₁ hI₁ i j)

private theorem polyReg_quot_of_renameEquiv_eq {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    (e : V₁ ≃ V₂) {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) :
    polyReg (quotientIdealObj V₂ k I₂ hI₂) = polyReg (quotientIdealObj V₁ k I₁ hI₁) :=
  (polyReg_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    (polyReg_quotientIdealObj_renameEquiv e I₁ hI₁)

private theorem polyPd_quot_of_renameEquiv_eq {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    (e : V₁ ≃ V₂) {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) :
    polyPd (quotientIdealObj V₂ k I₂ hI₂) = polyPd (quotientIdealObj V₁ k I₁ hI₁) :=
  (polyPd_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    (polyPd_quotientIdealObj_renameEquiv e I₁ hI₁)

private theorem polyBetti_ideal_of_renameEquiv_eq {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj V₂ k I₂ hI₂) i j = polyBetti (ofIdealObj V₁ k I₁ hI₁) i j :=
  (polyBetti_of_iso (eqToIso (by congr 1; exact hmap.symm)) i j).trans
    (polyBetti_ofIdealObj_renameEquiv e I₁ hI₁ i j)

private theorem polyReg_ideal_of_renameEquiv_eq {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    (e : V₁ ≃ V₂) {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) :
    polyReg (ofIdealObj V₂ k I₂ hI₂) = polyReg (ofIdealObj V₁ k I₁ hI₁) :=
  (polyReg_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    (polyReg_ofIdealObj_renameEquiv e I₁ hI₁)

private theorem polyPd_ideal_of_renameEquiv_eq {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    (e : V₁ ≃ V₂) {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hmap : Ideal.map (MvPolynomial.rename e).toRingHom I₁ = I₂) :
    polyPd (ofIdealObj V₂ k I₂ hI₂) = polyPd (ofIdealObj V₁ k I₁ hI₁) :=
  (polyPd_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    (polyPd_ofIdealObj_renameEquiv e I₁ hI₁)

private theorem map_rename_optionEquiv_symm_inl (I : Ideal (MvPolynomial V k)) :
    Ideal.map (MvPolynomial.rename (Equiv.optionEquivSumPUnit V).symm).toRingHom
        (Ideal.map (MvPolynomial.rename (Sum.inl : V → V ⊕ PUnit.{u + 1})).toRingHom I) =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom I := by
  rw [Ideal.map_map]; congr 1
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun i ↦ by simp)

/-- Adjoining a fresh variable via `Option.some` preserves `polyBetti` of `quotientIdealObj`. -/
public theorem polyBetti_quotientIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) i j =
      polyBetti (quotientIdealObj V k I hI) i j :=
  (polyBetti_quot_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I) i j).trans
    (polyBetti_quotientIdealObj_rename_inl I hI i j)

/-- Adjoining a fresh variable via `Option.some` preserves `polyReg` of `quotientIdealObj`. -/
public theorem polyReg_quotientIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) =
      polyReg (quotientIdealObj V k I hI) :=
  (polyReg_quot_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I)).trans
    (polyReg_quotientIdealObj_rename_inl I hI)

/-- Adjoining a fresh variable via `Option.some` preserves `polyPd` of `quotientIdealObj`. -/
public theorem polyPd_quotientIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) =
      polyPd (quotientIdealObj V k I hI) :=
  (polyPd_quot_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I)).trans
    (polyPd_quotientIdealObj_rename_inl I hI)

/-- Adjoining a fresh variable via `Option.some` preserves `polyBetti` of `ofIdealObj`. -/
public theorem polyBetti_ofIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) i j =
      polyBetti (ofIdealObj V k I hI) i j :=
  (polyBetti_ideal_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I) i j).trans
    (polyBetti_ofIdealObj_rename_inl I hI i j)

/-- Adjoining a fresh variable via `Option.some` preserves `polyReg` of `ofIdealObj`. -/
public theorem polyReg_ofIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) =
      polyReg (ofIdealObj V k I hI) :=
  (polyReg_ideal_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I)).trans
    (polyReg_ofIdealObj_rename_inl I hI)

/-- Adjoining a fresh variable via `Option.some` preserves `polyPd` of `ofIdealObj`. -/
public theorem polyPd_ofIdealObj_rename_some [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (ofIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I)
        (isHomogeneous_map_rename Option.some hI)) =
      polyPd (ofIdealObj V k I hI) :=
  (polyPd_ideal_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    (isHomogeneous_map_rename Sum.inl hI) _ (map_rename_optionEquiv_symm_inl I)).trans
    (polyPd_ofIdealObj_rename_inl I hI)

/-- Homogeneity of a principal variable-power ideal `(X v ^ a)` in `MvPolynomial V k`. -/
public theorem isHomogeneous_span_X_pow (v : V) (a : ℕ) :
    (Ideal.span {(MvPolynomial.X v : MvPolynomial V k) ^ a}).IsHomogeneous
      (mvPolynomialGrade V k) :=
  Ideal.homogeneous_span _ _ (by
    rintro _ rfl; refine ⟨(a : ℤ), ?_⟩
    simpa [nsmul_eq_mul, mul_one] using
      SetLike.pow_mem_graded a (X_mem_mvPolynomialGrade_one V k v))

/-- Homogeneity of a principal variable ideal `(X v)` in `MvPolynomial V k`. -/
public theorem isHomogeneous_span_X (v : V) :
    (Ideal.span {(MvPolynomial.X v : MvPolynomial V k)}).IsHomogeneous (mvPolynomialGrade V k) := by
  simpa only [pow_one] using isHomogeneous_span_X_pow (k := k) v 1

private theorem punit_X_pow_facts {a : ℕ} (ha : 1 ≤ a) :
    let f : MvPolynomial PUnit.{u + 1} k := MvPolynomial.X PUnit.unit ^ a
    f ∈ mvPolynomialGrade PUnit.{u + 1} k (a : ℤ) ∧
      f ≠ 0 ∧ Ideal.span {f} ≠ ⊥ ∧ Ideal.span {f} ≠ ⊤ := by
  intro f
  have hf_mem : f ∈ mvPolynomialGrade PUnit.{u + 1} k (a : ℤ) := by
    simpa [f, nsmul_eq_mul, mul_one] using
      SetLike.pow_mem_graded a (X_mem_mvPolynomialGrade_one PUnit.{u + 1} k PUnit.unit)
  have hf0 : f ≠ 0 := pow_ne_zero a (MvPolynomial.X_ne_zero PUnit.unit)
  refine ⟨hf_mem, hf0, fun h ↦ hf0 ((Submodule.eq_bot_iff _).mp h _
    (Ideal.mem_span_singleton_self _)), fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp
    (h ▸ Submodule.mem_top : (1 : MvPolynomial PUnit.{u + 1} k) ∈ Ideal.span {f})
  have h1 := congrArg MvPolynomial.constantCoeff hg
  rw [map_mul, show MvPolynomial.constantCoeff f = 0 by
    simp [f, map_pow, zero_pow (by omega : a ≠ 0)], mul_zero, map_one] at h1
  exact zero_ne_one h1

private theorem polyReg_quotientIdealObj_punit_X_pow {a : ℕ} (ha : 1 ≤ a) :
    polyReg (quotientIdealObj PUnit.{u + 1} k
        (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) ^ a})
        (isHomogeneous_span_X_pow PUnit.unit a)) =
      (((a - 1 : ℕ) : ℤ) : WithBot ℤ) := by
  obtain ⟨hf_mem, hf0, hIbot, hItop⟩ := punit_X_pow_facts (k := k) ha
  have hadd := polyReg_quotientIdealObj_add_one (isHomogeneous_span_X_pow PUnit.unit a) hIbot hItop
  rw [polyReg_ofIdealObj_span_singleton hf_mem hf0 (isHomogeneous_span_X_pow PUnit.unit a)] at hadd
  cases hq : polyReg (quotientIdealObj PUnit.{u + 1} k _ (isHomogeneous_span_X_pow PUnit.unit a))
    with
  | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe r =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
      exact WithBot.coe_eq_coe.mpr (by omega)

private theorem polyPd_quotientIdealObj_punit_X_pow {a : ℕ} (ha : 1 ≤ a) :
    polyPd (quotientIdealObj PUnit.{u + 1} k
        (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) ^ a})
        (isHomogeneous_span_X_pow PUnit.unit a)) = 1 := by
  obtain ⟨hf_mem, hf0, hIbot, hItop⟩ := punit_X_pow_facts (k := k) ha
  rw [← polyPd_ofIdealObj_add_one (isHomogeneous_span_X_pow PUnit.unit a) hIbot hItop,
    polyPd_ofIdealObj_span_singleton hf_mem hf0 (isHomogeneous_span_X_pow PUnit.unit a), zero_add]

private theorem map_rename_inr_punit_X_pow (a : ℕ) :
    Ideal.map (MvPolynomial.rename (Sum.inr : PUnit.{u + 1} → V ⊕ PUnit.{u + 1})).toRingHom
        (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) ^ a}) =
      Ideal.span {(MvPolynomial.X (Sum.inr PUnit.unit) :
        MvPolynomial (V ⊕ PUnit.{u + 1}) k) ^ a} := by
  rw [Ideal.map_span, Set.image_singleton]; simp [map_pow]

/-- **Fresh variable-power adjunction (regularity, `V ⊕ PUnit`)**: adjoining `(y^a)` (`1 ≤ a`)
increases `polyReg` of the quotient by `a - 1`. -/
public theorem polyReg_quotientIdealObj_rename_inl_sup_X_pow [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {a : ℕ} (ha : 1 ≤ a) :
    polyReg (quotientIdealObj (V ⊕ PUnit.{u + 1}) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X (Sum.inr PUnit.unit) :
            MvPolynomial (V ⊕ PUnit.{u + 1}) k) ^ a})
        ((isHomogeneous_map_rename Sum.inl hI).sup
          (isHomogeneous_span_X_pow (Sum.inr PUnit.unit) a))) =
      polyReg (quotientIdealObj V k I hI) + (((a - 1 : ℕ) : ℤ) : WithBot ℤ) := by
  have h1 := polyReg_quotientIdealObj_disjointSum I hI
    (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) ^ a})
    (isHomogeneous_span_X_pow PUnit.unit a)
  rw [polyReg_quotientIdealObj_punit_X_pow ha] at h1
  exact (polyReg_of_iso (eqToIso (by
    congr 1; exact congrArg (_ ⊔ ·) (map_rename_inr_punit_X_pow a).symm))).trans h1

/-- **Fresh variable-power adjunction (projective dimension, `V ⊕ PUnit`)**: adjoining `(y^a)`
(`1 ≤ a`) increases `polyPd` of the quotient by `1`. -/
public theorem polyPd_quotientIdealObj_rename_inl_sup_X_pow [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {a : ℕ} (ha : 1 ≤ a) :
    polyPd (quotientIdealObj (V ⊕ PUnit.{u + 1}) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X (Sum.inr PUnit.unit) :
            MvPolynomial (V ⊕ PUnit.{u + 1}) k) ^ a})
        ((isHomogeneous_map_rename Sum.inl hI).sup
          (isHomogeneous_span_X_pow (Sum.inr PUnit.unit) a))) =
      polyPd (quotientIdealObj V k I hI) + 1 := by
  have h1 := polyPd_quotientIdealObj_disjointSum I hI
    (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) ^ a})
    (isHomogeneous_span_X_pow PUnit.unit a)
  rw [polyPd_quotientIdealObj_punit_X_pow ha] at h1
  exact (polyPd_of_iso (eqToIso (by
    congr 1; exact congrArg (_ ⊔ ·) (map_rename_inr_punit_X_pow a).symm))).trans h1

private theorem map_rename_optionEquiv_symm_sup (I : Ideal (MvPolynomial V k)) (a : ℕ) :
    Ideal.map (MvPolynomial.rename (Equiv.optionEquivSumPUnit V).symm).toRingHom
        (Ideal.map (MvPolynomial.rename (Sum.inl : V → V ⊕ PUnit.{u + 1})).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X (Sum.inr PUnit.unit) :
            MvPolynomial (V ⊕ PUnit.{u + 1}) k) ^ a}) =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom I ⊔
        Ideal.span {(MvPolynomial.X none : MvPolynomial (Option V) k) ^ a} := by
  rw [Ideal.map_sup, map_rename_optionEquiv_symm_inl, Ideal.map_span, Set.image_singleton]
  simp [map_pow]

/-- **Fresh variable-power adjunction (regularity, `Option V`)**: for `1 ≤ a`,
`polyReg (S[y] / (I S[y] + (y^a))) = polyReg (S / I) + (a - 1)`. -/
public theorem polyReg_quotientIdealObj_rename_some_sup_X_pow [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {a : ℕ} (ha : 1 ≤ a) :
    polyReg (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X none : MvPolynomial (Option V) k) ^ a})
        ((isHomogeneous_map_rename Option.some hI).sup (isHomogeneous_span_X_pow none a))) =
      polyReg (quotientIdealObj V k I hI) + (((a - 1 : ℕ) : ℤ) : WithBot ℤ) :=
  (polyReg_quot_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    ((isHomogeneous_map_rename Sum.inl hI).sup (isHomogeneous_span_X_pow (Sum.inr PUnit.unit) a)) _
    (map_rename_optionEquiv_symm_sup I a)).trans
    (polyReg_quotientIdealObj_rename_inl_sup_X_pow I hI ha)

/-- **Fresh variable-power adjunction (projective dimension, `Option V`)**: for `1 ≤ a`,
`polyPd (S[y] / (I S[y] + (y^a))) = polyPd (S / I) + 1`. -/
public theorem polyPd_quotientIdealObj_rename_some_sup_X_pow [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {a : ℕ} (ha : 1 ≤ a) :
    polyPd (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X none : MvPolynomial (Option V) k) ^ a})
        ((isHomogeneous_map_rename Option.some hI).sup (isHomogeneous_span_X_pow none a))) =
      polyPd (quotientIdealObj V k I hI) + 1 :=
  (polyPd_quot_of_renameEquiv_eq (Equiv.optionEquivSumPUnit V).symm
    ((isHomogeneous_map_rename Sum.inl hI).sup (isHomogeneous_span_X_pow (Sum.inr PUnit.unit) a)) _
    (map_rename_optionEquiv_symm_sup I a)).trans
    (polyPd_quotientIdealObj_rename_inl_sup_X_pow I hI ha)

/-- **Fresh linear variable adjunction (regularity, `Option V`)**:
`polyReg (S[y] / (I S[y] + (y))) = polyReg (S / I)`. -/
public theorem polyReg_quotientIdealObj_rename_some_sup_X [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X none : MvPolynomial (Option V) k)})
        ((isHomogeneous_map_rename Option.some hI).sup (isHomogeneous_span_X none))) =
      polyReg (quotientIdealObj V k I hI) := by
  simpa only [pow_one, Nat.sub_self, Nat.cast_zero, WithBot.coe_zero, add_zero] using
    polyReg_quotientIdealObj_rename_some_sup_X_pow I hI (a := 1) le_rfl

/-- **Fresh linear variable adjunction (projective dimension, `Option V`)**:
`polyPd (S[y] / (I S[y] + (y))) = polyPd (S / I) + 1`. -/
public theorem polyPd_quotientIdealObj_rename_some_sup_X [Finite V]
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I ⊔
          Ideal.span {(MvPolynomial.X none : MvPolynomial (Option V) k)})
        ((isHomogeneous_map_rename Option.some hI).sup (isHomogeneous_span_X none))) =
      polyPd (quotientIdealObj V k I hI) + 1 := by
  simpa only [pow_one] using polyPd_quotientIdealObj_rename_some_sup_X_pow I hI (a := 1) le_rfl

private noncomputable def optionSubtypeNeEquiv (v : V) : Option {u : V // u ≠ v} ≃ V := by
  classical
  exact
    { toFun := Option.elim' v Subtype.val
      invFun := fun u ↦ if h : u = v then none else some ⟨u, h⟩
      left_inv := fun x ↦ by cases x with | none => simp | some u => simp [u.property]
      right_inv := fun u ↦ by by_cases h : u = v <;> simp [h] }

private theorem map_rename_optionSubtypeNeEquiv (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k)) :
    Ideal.map (MvPolynomial.rename (optionSubtypeNeEquiv v)).toRingHom
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I') =
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' := by
  rw [Ideal.map_map]; congr 1
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun i ↦ by simp [optionSubtypeNeEquiv])

private theorem map_rename_optionSubtypeNeEquiv_sup (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k)) (a : ℕ) :
    Ideal.map (MvPolynomial.rename (optionSubtypeNeEquiv v)).toRingHom
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X none : MvPolynomial (Option {u : V // u ≠ v}) k) ^ a}) =
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
        Ideal.span {(MvPolynomial.X v : MvPolynomial V k) ^ a} := by
  rw [Ideal.map_sup, map_rename_optionSubtypeNeEquiv, Ideal.map_span, Set.image_singleton]
  simp [map_pow, optionSubtypeNeEquiv]

/-- **Single-ring flat extension (regularity)**: extending `I'` from `{u : V // u ≠ v}` to `V`
preserves `polyReg` of the quotient. -/
public theorem polyReg_quotientIdealObj_rename_subtype_val [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) :
    polyReg (quotientIdealObj V k (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (isHomogeneous_map_rename Subtype.val hI')) =
      polyReg (quotientIdealObj {u : V // u ≠ v} k I' hI') :=
  (polyReg_quot_of_renameEquiv_eq (optionSubtypeNeEquiv v)
    (isHomogeneous_map_rename Option.some hI') _ (map_rename_optionSubtypeNeEquiv v I')).trans
    (polyReg_quotientIdealObj_rename_some I' hI')

/-- **Single-ring flat extension (projective dimension)**: extending `I'` from `{u : V // u ≠ v}`
to `V` preserves `polyPd` of the quotient. -/
public theorem polyPd_quotientIdealObj_rename_subtype_val [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) :
    polyPd (quotientIdealObj V k (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (isHomogeneous_map_rename Subtype.val hI')) =
      polyPd (quotientIdealObj {u : V // u ≠ v} k I' hI') :=
  (polyPd_quot_of_renameEquiv_eq (optionSubtypeNeEquiv v)
    (isHomogeneous_map_rename Option.some hI') _ (map_rename_optionSubtypeNeEquiv v I')).trans
    (polyPd_quotientIdealObj_rename_some I' hI')

/-- **Single-ring variable-power adjunction (regularity)**: for `1 ≤ a`,
`polyReg (S / (I'_ext + (X v ^ a))) = polyReg (S' / I') + (a - 1)`. -/
public theorem polyReg_quotientIdealObj_rename_subtype_val_sup_X_pow [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) {a : ℕ} (ha : 1 ≤ a) :
    polyReg (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X v : MvPolynomial V k) ^ a})
        ((isHomogeneous_map_rename Subtype.val hI').sup (isHomogeneous_span_X_pow v a))) =
      polyReg (quotientIdealObj {u : V // u ≠ v} k I' hI') + (((a - 1 : ℕ) : ℤ) : WithBot ℤ) :=
  (polyReg_quot_of_renameEquiv_eq (optionSubtypeNeEquiv v)
    ((isHomogeneous_map_rename Option.some hI').sup (isHomogeneous_span_X_pow none a)) _
    (map_rename_optionSubtypeNeEquiv_sup v I' a)).trans
    (polyReg_quotientIdealObj_rename_some_sup_X_pow I' hI' ha)

/-- **Single-ring variable-power adjunction (projective dimension)**: for `1 ≤ a`,
`polyPd (S / (I'_ext + (X v ^ a))) = polyPd (S' / I') + 1`. -/
public theorem polyPd_quotientIdealObj_rename_subtype_val_sup_X_pow [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) {a : ℕ} (ha : 1 ≤ a) :
    polyPd (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X v : MvPolynomial V k) ^ a})
        ((isHomogeneous_map_rename Subtype.val hI').sup (isHomogeneous_span_X_pow v a))) =
      polyPd (quotientIdealObj {u : V // u ≠ v} k I' hI') + 1 :=
  (polyPd_quot_of_renameEquiv_eq (optionSubtypeNeEquiv v)
    ((isHomogeneous_map_rename Option.some hI').sup (isHomogeneous_span_X_pow none a)) _
    (map_rename_optionSubtypeNeEquiv_sup v I' a)).trans
    (polyPd_quotientIdealObj_rename_some_sup_X_pow I' hI' ha)

/-- **Single-ring linear variable adjunction (regularity)**:
`polyReg (S / (I'_ext + (X v))) = polyReg (S' / I')`. -/
public theorem polyReg_quotientIdealObj_rename_subtype_val_sup_X [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) :
    polyReg (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X v : MvPolynomial V k)})
        ((isHomogeneous_map_rename Subtype.val hI').sup (isHomogeneous_span_X v))) =
      polyReg (quotientIdealObj {u : V // u ≠ v} k I' hI') := by
  simpa only [pow_one, Nat.sub_self, Nat.cast_zero, WithBot.coe_zero, add_zero] using
    polyReg_quotientIdealObj_rename_subtype_val_sup_X_pow v I' hI' (a := 1) le_rfl

/-- **Single-ring linear variable adjunction (projective dimension)**:
`polyPd (S / (I'_ext + (X v))) = polyPd (S' / I') + 1`. -/
public theorem polyPd_quotientIdealObj_rename_subtype_val_sup_X [Finite V] (v : V)
    (I' : Ideal (MvPolynomial {u : V // u ≠ v} k))
    (hI' : I'.IsHomogeneous (mvPolynomialGrade {u : V // u ≠ v} k)) :
    polyPd (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X v : MvPolynomial V k)})
        ((isHomogeneous_map_rename Subtype.val hI').sup (isHomogeneous_span_X v))) =
      polyPd (quotientIdealObj {u : V // u ≠ v} k I' hI') + 1 := by
  simpa only [pow_one] using
    polyPd_quotientIdealObj_rename_subtype_val_sup_X_pow v I' hI' (a := 1) le_rfl

end OptionAndVarPower

/-! ### 4. Concrete `[Nontrivial]` witnesses on `MvPolynomial (Fin 2) ℚ` -/

section ConcreteWitnesses

attribute [local instance] mvPolynomialGradedAlgebra

private theorem finTwo_neOne_X_pow_invariants {a : ℕ} (ha : 1 ≤ a) :
    let u0 : {u : Fin 2 // u ≠ (1 : Fin 2)} := ⟨0, by decide⟩
    let I' : Ideal (MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      Ideal.span {(MvPolynomial.X u0 : MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) ^ a}
    have hI' : I'.IsHomogeneous (mvPolynomialGrade {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      isHomogeneous_span_X_pow u0 a
    polyReg (quotientIdealObj {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ I' hI') =
        (((a - 1 : ℕ) : ℤ) : WithBot ℤ) ∧
      polyPd (quotientIdealObj {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ I' hI') = 1 := by
  intro u0 I' hI'
  let e : PUnit.{1} ≃ {u : Fin 2 // u ≠ (1 : Fin 2)} :=
    { toFun := fun _ ↦ u0, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        fin_cases x
        · rfl
        · exact absurd rfl hx) }
  have hmap : Ideal.map (MvPolynomial.rename e).toRingHom
      (Ideal.span {(MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{1} ℚ) ^ a}) = I' := by
    rw [Ideal.map_span, Set.image_singleton]; simp [I', e, map_pow]
  exact ⟨(polyReg_quot_of_renameEquiv_eq e (isHomogeneous_span_X_pow PUnit.unit a) hI' hmap).trans
      (polyReg_quotientIdealObj_punit_X_pow ha),
    (polyPd_quot_of_renameEquiv_eq e (isHomogeneous_span_X_pow PUnit.unit a) hI' hmap).trans
      (polyPd_quotientIdealObj_punit_X_pow ha)⟩

/-- Concrete `[Nontrivial]` witness over `ℚ` verifying the disjoint-variable Künneth regularity and
projective dimension formulas for `(X 0 ^ 2, X 1 ^ 3)` in `MvPolynomial (Fin 2) ℚ`. -/
public theorem witness_disjointSum_finTwo_rat :
    let u0 : {u : Fin 2 // u ≠ (1 : Fin 2)} := ⟨0, by decide⟩
    let I' : Ideal (MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      Ideal.span {(MvPolynomial.X u0 : MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) ^ 2}
    have hI' : I'.IsHomogeneous (mvPolynomialGrade {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      isHomogeneous_span_X_pow u0 2
    polyReg (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3})
        ((isHomogeneous_map_rename Subtype.val hI').sup
          (isHomogeneous_span_X_pow (1 : Fin 2) 3))) = 3 ∧
      polyPd (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3})
        ((isHomogeneous_map_rename Subtype.val hI').sup
          (isHomogeneous_span_X_pow (1 : Fin 2) 3))) = 2 := by
  intro u0 I' hI'
  obtain ⟨hreg', hpd'⟩ := finTwo_neOne_X_pow_invariants (by decide : 1 ≤ 2)
  refine ⟨?_, ?_⟩
  · rw [polyReg_quotientIdealObj_rename_subtype_val_sup_X_pow (1 : Fin 2) I' hI'
      (by decide : 1 ≤ 3), hreg']; rfl
  · rw [polyPd_quotientIdealObj_rename_subtype_val_sup_X_pow (1 : Fin 2) I' hI'
      (by decide : 1 ≤ 3), hpd']; rfl

/-- Concrete `[Nontrivial]` sharpness witness over `ℚ`: on `MvPolynomial (Fin 2) ℚ`, flat extension
of `(X 0)` keeps `polyPd = 1 ≠ 2` while adjoining `(X 1)` strictly increases `polyPd` to `2`
(leaving `polyReg = 0` unchanged). -/
public theorem witness_flatExt_pd_sharp_finTwo_rat :
    let u0 : {u : Fin 2 // u ≠ (1 : Fin 2)} := ⟨0, by decide⟩
    let I' : Ideal (MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      Ideal.span {(MvPolynomial.X u0 : MvPolynomial {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ)}
    have hI' : I'.IsHomogeneous (mvPolynomialGrade {u : Fin 2 // u ≠ (1 : Fin 2)} ℚ) :=
      isHomogeneous_span_X u0
    polyPd (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (isHomogeneous_map_rename Subtype.val hI')) = 1 ∧
      polyPd (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (isHomogeneous_map_rename Subtype.val hI')) ≠ 2 ∧
      polyPd (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)})
        ((isHomogeneous_map_rename Subtype.val hI').sup (isHomogeneous_span_X (1 : Fin 2)))) = 2 ∧
      polyReg (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (isHomogeneous_map_rename Subtype.val hI')) = 0 ∧
      polyReg (quotientIdealObj (Fin 2) ℚ
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' ⊔
          Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)})
        ((isHomogeneous_map_rename Subtype.val hI').sup
          (isHomogeneous_span_X (1 : Fin 2)))) = 0 := by
  intro u0 I' hI'
  obtain ⟨hreg', hpd'⟩ := finTwo_neOne_X_pow_invariants (a := 1) le_rfl
  simp only [pow_one, Nat.sub_self, Nat.cast_zero, WithBot.coe_zero] at hreg' hpd'
  have hpd_ext : polyPd (quotientIdealObj (Fin 2) ℚ
      (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
      (isHomogeneous_map_rename Subtype.val hI')) = 1 := by
    rw [polyPd_quotientIdealObj_rename_subtype_val (1 : Fin 2) I' hI', hpd']
  refine ⟨hpd_ext, ?_, ?_, ?_, ?_⟩
  · rw [hpd_ext]; decide
  · rw [polyPd_quotientIdealObj_rename_subtype_val_sup_X (1 : Fin 2) I' hI', hpd']; rfl
  · rw [polyReg_quotientIdealObj_rename_subtype_val (1 : Fin 2) I' hI', hreg']
  · rw [polyReg_quotientIdealObj_rename_subtype_val_sup_X (1 : Fin 2) I' hI', hreg']

end ConcreteWitnesses

end TauCeti

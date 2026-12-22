module

public import PaperLib.RepresentationTheory.GrothendieckGroup.CartanFactorization
public import PaperLib.RepresentationTheory.GrothendieckGroup.FrobeniusReciprocity
public import PaperLib.RepresentationTheory.Modular.RegularTrace

import PaperLib.RepresentationTheory.Character.Filtration
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Artin
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Induction.Artin.Modular

/-!
# Cyclic-Lift Brauer Characters and Projective Characters

Over a $p$-modular system $(K, R, F)$ consisting of an $\mathfrak{m}_R$-adically complete discrete
valuation ring $R$ with fraction field $K$ and residue field $F \simeq R / \mathfrak{m}_R$ of prime
characteristic $p$, this module develops $K$-valued Brauer characters on the $p$-regular locus $G^0$
and projective characters on $G$ via Brauer's cyclic projective lift without Schur splitting or
auxiliary complex embeddings.

## Main declarations

- `MonoidAlgebra.pRegularSet`, `MonoidAlgebra.pRegularFinset`, `MonoidAlgebra.pRegularPairing`
- `TauCeti.groupAlgebraCharacterK0`, `TauCeti.brauerCharacterK0`, `TauCeti.brauerCharacter`,
  `TauCeti.projectiveModuleCharacterK0`, `TauCeti.projectiveModuleCharacter`
- `TauCeti.character_eq_sum_decompositionMatrix_mul_brauerCharacter`,
  `TauCeti.character_fdRep_eq_sum_brauerCharacter`,
  `TauCeti.brauerCharacter_tensor_fdRep`, `TauCeti.brauerCharacter_dual_fdRep`,
  `TauCeti.projectiveModuleCharacterK0_apply_of_not_isPRegularElem`,
  `TauCeti.projectiveModuleCharacter_apply_of_not_isPRegularElem`,
  `TauCeti.sum_projectiveModuleCharacter_mul_inv_eq_pRegularPairing`,
  `TauCeti.dyadic_cyclicTwo_projectiveModuleCharacter_witness`
-/

public section

open CategoryTheory CategoryTheory.Limits Function MonoidalCategory _root_.MonoidAlgebra
open scoped MonoidAlgebra TensorProduct Matrix ModuleCat.Algebra

/-! ### 1. The $p$-regular locus $G^0$ and the $p$-regular bilinear pairing -/

namespace MonoidAlgebra
section PRegularElem
variable {p : ℕ} {G : Type*} [Group G]
@[grind =] theorem isPRegularElem_one_iff : IsPRegularElem p (1 : G) ↔ p ≠ 1 := by
  rw [isPRegularElem_iff, orderOf_one, Nat.dvd_one]
  exact ⟨by rintro (rfl | ⟨-, hp1⟩); exacts [Nat.zero_ne_one, hp1],
    fun hp1 ↦ Or.inr ⟨IsOfFinOrder.one, hp1⟩⟩

/-- For prime $p$, the identity element $1 \in G$ is $p$-regular. -/
theorem isPRegularElem_one [Fact p.Prime] : IsPRegularElem p (1 : G) :=
  isPRegularElem_one_iff.mpr (Fact.out : p.Prime).ne_one

@[grind =] theorem isPRegularElem_inv_iff {g : G} :
    IsPRegularElem p g⁻¹ ↔ IsPRegularElem p g := by
  rw [isPRegularElem_iff, isPRegularElem_iff, isOfFinOrder_inv_iff, orderOf_inv]

/-- Natural-number powers preserve $p$-regularity. -/
theorem IsPRegularElem.pow {g : G} (hg : IsPRegularElem p g) (n : ℕ) :
    IsPRegularElem p (g ^ n) := by
  rw [isPRegularElem_iff] at hg ⊢; rcases hg with rfl | ⟨hfin, hndvd⟩
  · exact Or.inl rfl
  · have hdvd : orderOf (g ^ n) ∣ orderOf g :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    obtain ⟨m, hm, hg1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact Or.inr ⟨isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hg1, one_pow]⟩, fun h ↦ hndvd (dvd_trans h hdvd)⟩

/-- Integer powers preserve $p$-regularity. -/
theorem IsPRegularElem.zpow {g : G} (hg : IsPRegularElem p g) (m : ℤ) :
    IsPRegularElem p (g ^ m) := by
  cases m with
  | ofNat n => simpa using hg.pow n
  | negSucc n => simpa using isPRegularElem_inv_iff.mpr (hg.pow (n + 1))

@[grind =] theorem isPRegularElem_conj_iff (x g : G) :
    IsPRegularElem p (x * g * x⁻¹) ↔ IsPRegularElem p g :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj x⁻¹, fun h ↦ h.conj x⟩

/-- Conjugate elements have identical $p$-regularity. -/
theorem isPRegularElem_of_isConj_iff {g h : G} (hgh : IsConj g h) :
    IsPRegularElem p g ↔ IsPRegularElem p h := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hgh.symm; exact isPRegularElem_conj_iff u h

@[grind =] theorem isPRegularElem_subtype_iff {H : Subgroup G} {x : H} :
    IsPRegularElem p x ↔ IsPRegularElem p (x : G) := by
  rw [isPRegularElem_iff, isPRegularElem_iff, Subgroup.orderOf_coe]
  simp only [isOfFinOrder_iff_pow_eq_one, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one]

/-- For prime $p$ and $p$-regular $g \in G$, $\langle g \rangle$ is finite. -/
theorem IsPRegularElem.finite_zpowers [Fact p.Prime] {g : G} (hg : IsPRegularElem p g) :
    Finite (Subgroup.zpowers g) :=
  Nat.finite_of_card_ne_zero <| Nat.card_zpowers g ▸
    (orderOf_pos_iff.mpr ((isPRegularElem_of_prime_iff Fact.out g).mp hg).1).ne'

/-- For prime $p$ and $p$-regular $g \in G$, $p \nmid |\langle g \rangle|$. -/
theorem IsPRegularElem.not_dvd_natCard_zpowers [Fact p.Prime] {g : G} (hg : IsPRegularElem p g) :
    ¬ p ∣ Nat.card (Subgroup.zpowers g) :=
  Nat.card_zpowers g ▸ ((isPRegularElem_of_prime_iff Fact.out g).mp hg).2

@[simp] theorem orderOf_quotient_mk_gt_one_iff [Finite G] (H : Subgroup G) [H.Normal] (g : G) :
    1 < orderOf (g : G ⧸ H) ↔ g ∉ H := by
  have hpos : 0 < orderOf (g : G ⧸ H) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  rw [Nat.lt_iff_le_and_ne, Nat.succ_le_iff]
  simp only [hpos, true_and, ne_eq, eq_comm (a := 1), orderOf_eq_one_iff, QuotientGroup.eq_one_iff]

/-- If $G \⧸ H$ is a $p$-group, every element outside $H$ is $p$-singular. -/
theorem not_isPRegularElem_of_notMem_of_isPGroup_quotient [Fact p.Prime] {H : Subgroup G}
    [H.Normal] (hQ : IsPGroup p (G ⧸ H)) {g : G} (hg : g ∉ H) : ¬ IsPRegularElem p g := by
  intro hreg; obtain ⟨-, hndvd⟩ := (isPRegularElem_of_prime_iff Fact.out g).mp hreg
  have hne : orderOf (g : G ⧸ H) ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff, QuotientGroup.eq_one_iff]
  obtain ⟨k, hk⟩ := hQ (g : G ⧸ H)
  obtain ⟨i, -, hord⟩ := (Nat.dvd_prime_pow Fact.out).mp (orderOf_dvd_of_pow_eq_one hk)
  have hi : i ≠ 0 := by rintro rfl; exact hne (hord.trans (pow_zero p))
  exact hndvd (dvd_trans (hord ▸ dvd_pow_self p hi) (orderOf_map_dvd (QuotientGroup.mk' H) g))
end PRegularElem

section PRegularLocus
variable (p : ℕ) (G : Type*) [Group G]
/-- The $p$-regular locus $G^0 = \{g \in G \mid \mathrm{IsPRegularElem}\,p\,g\}$. -/
@[expose] def pRegularSet : Set G := {g | IsPRegularElem p g}

/-- Defining set equality for `MonoidAlgebra.pRegularSet`. -/
theorem pRegularSet_def : pRegularSet p G = {g | IsPRegularElem p g} := (rfl)
variable {p G}
@[simp, grind =] theorem mem_pRegularSet {g : G} : g ∈ pRegularSet p G ↔ IsPRegularElem p g :=
  (Iff.rfl)

/-- Identity element $1 \in G^0$ when $p$ is prime. -/
instance instOnePRegularSet [Fact p.Prime] : One (pRegularSet p G) :=
  ⟨⟨1, isPRegularElem_one⟩⟩

@[simp] theorem val_one_pRegularSet [Fact p.Prime] :
    ((1 : pRegularSet p G) : G) = 1 := (rfl)

/-- Group inversion on $G^0$. -/
instance instInvPRegularSet : Inv (pRegularSet p G) :=
  ⟨fun g ↦ ⟨g.val⁻¹, isPRegularElem_inv_iff.mpr g.property⟩⟩

@[simp, grind =] theorem val_inv_pRegularSet (g : pRegularSet p G) :
    ((g⁻¹ : pRegularSet p G) : G) = g.val⁻¹ := (rfl)

/-- Inversion on $G^0$ is involutive. -/
instance instInvolutiveInvPRegularSet : InvolutiveInv (pRegularSet p G) :=
  ⟨fun g ↦ Subtype.ext (inv_inv g.val)⟩

/-- If $G \⧸ H$ is a $p$-group, the $p$-regular locus $G^0$ is contained in $H$. -/
theorem pRegularSet_subset_of_isPGroup_quotient [Fact p.Prime] {H : Subgroup G} [H.Normal]
    (hQ : IsPGroup p (G ⧸ H)) : pRegularSet p G ⊆ (H : Set G) := fun _ hg ↦
  by_contra fun hnot ↦ not_isPRegularElem_of_notMem_of_isPGroup_quotient hQ hnot hg

variable (p G) in
/-- The finite set $G^0$ of $p$-regular elements of `[Fintype G]`. -/
noncomputable def pRegularFinset [Fintype G] : Finset G := by
  classical exact Finset.univ.filter (IsPRegularElem p)

/-- Explicit filter formula for `MonoidAlgebra.pRegularFinset`. -/
theorem pRegularFinset_def [Fintype G] [DecidablePred (IsPRegularElem p (G := G))] :
    pRegularFinset p G = Finset.univ.filter (IsPRegularElem p) := by rw [pRegularFinset]; congr!

@[simp, grind =] theorem mem_pRegularFinset [Fintype G] {g : G} :
    g ∈ pRegularFinset p G ↔ IsPRegularElem p g := by classical simp [pRegularFinset]

@[simp] theorem coe_pRegularFinset [Fintype G] :
    (pRegularFinset p G : Set G) = pRegularSet p G := by ext g; simp
end PRegularLocus

section PRegularPairing
variable (p : ℕ) (K G : Type*) [Semifield K] [Group G] [Fintype G]
/-- Bilinear pairing $(f_1, f_2)_{G^0} = |G|^{-1} \sum_{g \in G^0} f_1(g) f_2(g^{-1})$. -/
noncomputable def pRegularPairing : LinearMap.BilinForm K (pRegularSet p G → K) :=
  LinearMap.mk₂ K
    (fun f₁ f₂ ↦ (Nat.card G : K)⁻¹ * ∑ g ∈ (pRegularFinset p G).attach,
      f₁ ⟨g.val, mem_pRegularFinset.mp g.property⟩ * f₂
          (⟨g.val, mem_pRegularFinset.mp g.property⟩)⁻¹)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])
variable {p K G}
/-- Defining formula for `MonoidAlgebra.pRegularPairing`. -/
theorem pRegularPairing_apply (f₁ f₂ : pRegularSet p G → K) :
    pRegularPairing p K G f₁ f₂ = (Nat.card G : K)⁻¹ * ∑ g ∈ (pRegularFinset p G).attach,
      f₁ ⟨g.val, mem_pRegularFinset.mp g.property⟩ * f₂
          (⟨g.val, mem_pRegularFinset.mp g.property⟩)⁻¹ := (rfl)

@[simp] theorem pRegularPairing_comp_subtype (h₁ h₂ : G → K) :
    pRegularPairing p K G (h₁ ∘ Subtype.val) (h₂ ∘ Subtype.val) =
      (Nat.card G : K)⁻¹ * ∑ g ∈ pRegularFinset p G, h₁ g * h₂ g⁻¹ :=
  congrArg _ (Finset.sum_attach (pRegularFinset p G) fun g ↦ h₁ g * h₂ g⁻¹)

/-- `MonoidAlgebra.pRegularPairing` is symmetric. -/
theorem pRegularPairing_symm (f₁ f₂ : pRegularSet p G → K) :
    pRegularPairing p K G f₁ f₂ = pRegularPairing p K G f₂ f₁ := by
  rw [pRegularPairing_apply, pRegularPairing_apply]; congr 1
  let e : {g // g ∈ pRegularFinset p G} ≃ {g // g ∈ pRegularFinset p G} :=
    (Equiv.inv G).subtypeEquiv fun _ ↦ by simp
  refine Finset.sum_bij (fun g _ ↦ e g) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b _ ↦ ⟨e.symm b, Finset.mem_attach _ _, e.apply_symm_apply b⟩) fun g _ ↦ ?_
  have hinv : (⟨(e g).val, mem_pRegularFinset.mp (e g).property⟩ : pRegularSet p G)⁻¹ =
      ⟨g.val, mem_pRegularFinset.mp g.property⟩ := Subtype.ext (inv_inv g.val)
  rw [hinv, mul_comm]; rfl

/-- Pointwise multiplication by $u$ with $u(g)\,u(g^{-1}) = 1$ preserves `pRegularPairing`. -/
theorem pRegularPairing_mul_of_mul_inv_eq_one {u : pRegularSet p G → K}
    (hu : ∀ g : pRegularSet p G, u g * u g⁻¹ = 1) (f₁ f₂ : pRegularSet p G → K) :
    pRegularPairing p K G (u * f₁) (u * f₂) = pRegularPairing p K G f₁ f₂ := by
  rw [pRegularPairing_apply, pRegularPairing_apply]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let g' : pRegularSet p G := ⟨g.val, mem_pRegularFinset.mp g.property⟩
  change (u g' * f₁ g') * (u g'⁻¹ * f₂ g'⁻¹) = f₁ g' * f₂ g'⁻¹
  rw [show (u g' * f₁ g') * (u g'⁻¹ * f₂ g'⁻¹) = (u g' * u g'⁻¹) * (f₁ g' * f₂ g'⁻¹) by ac_rfl,
    hu g', one_mul]
end PRegularPairing
end MonoidAlgebra

/-! ### 2. Exact Grothendieck character ring map, Brauer characters, and projective characters -/

namespace TauCeti
universe u

@[elab_as_elim]
private lemma fdRepK0_ind {k G : Type u} [Field k] [Monoid G] [Finite G]
    {motive : ExactK0 (finiteModulesExactStructure k[G]) → Prop}
    (x : ExactK0 (finiteModulesExactStructure k[G])) (h0 : motive 0)
    (hadd : ∀ a b, motive a → motive b → motive (a + b)) (hneg : ∀ a, motive a → motive (-a))
    (hof : ∀ V : FDRep k G, motive (fdRepK0RingEquiv k G (ExactK0.of V))) : motive x := by
  obtain ⟨y, rfl⟩ := (fdRepK0RingEquiv k G).surjective x
  induction y using ExactK0.induction_on with
  | zero => simpa using h0
  | add _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb
  | neg _ ha => rw [map_neg]; exact hneg _ ha
  | of V => exact hof V

section GroupAlgebraCharacterK0
variable (K G : Type u) [Field K] [Monoid G] [Finite G]
/-- Ring homomorphism $\mathrm{ch}_G : G_0(K[G]) \to \mathrm{Fun}(G, K)$ descending ordinary
character evaluation from `FDRep K G` to the exact Grothendieck ring of $K[G]$. -/
noncomputable def groupAlgebraCharacterK0 :
    ExactK0 (finiteModulesExactStructure K[G]) →+* (G → K) :=
  let fAdd := liftFDRepK0 (k := K) (G := G) (FDRep.character : FDRep K G → G → K)
    (fun _ hS ↦ FDRep.char_eq_add_of_shortExact hS)
  { __ := fAdd
    map_one' := by
      have h1 : (1 : ExactK0 (finiteModulesExactStructure K[G])) =
          fdRepK0RingEquiv K G (ExactK0.of (FDRep.of (_root_.Representation.trivial K G K))) := by
        rw [fdRepK0RingEquiv_of]; exact exactK0_one_eq_of_trivial
      rw [h1, fdRepK0RingEquiv_of]; change fAdd _ = 1; rw [liftFDRepK0_of]
      funext g; exact FDRep.character_of_trivial g
    map_mul' := fun x y ↦
      (AddMonoidHom.map_mul_iff fAdd).mpr (fdRepK0RingEquiv_hom_ext₂ fun V W ↦ by
        simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.mul_apply]
        rw [← map_mul, ExactK0.of_mul_of, fdRepK0RingEquiv_of, fdRepK0RingEquiv_of,
          fdRepK0RingEquiv_of]
        change fAdd _ = fAdd _ * fAdd _
        rw [liftFDRepK0_of, liftFDRepK0_of, liftFDRepK0_of, FDRep.char_tensor]) x y }
variable {K G}
/-- Evaluating `TauCeti.groupAlgebraCharacterK0` on `fdRepK0RingEquiv K G [V]` recovers
`V.character`. -/
theorem groupAlgebraCharacterK0_fdRepK0RingEquiv_of (V : FDRep K G) :
    groupAlgebraCharacterK0 K G (fdRepK0RingEquiv K G (ExactK0.of V)) = V.character := by
  rw [fdRepK0RingEquiv_of]; exact liftFDRepK0_of _ _ V

@[simp, grind =] theorem groupAlgebraCharacterK0_of_asModule (V : FDRep K G)
    [Module.Finite K[G] (_root_.Representation.asModule V.ρ)] :
    groupAlgebraCharacterK0 K G
      (ExactK0.of (FGModuleCat.of K[G] (_root_.Representation.asModule V.ρ))) = V.character := by
  rw [← fdRepK0RingEquiv_of, groupAlgebraCharacterK0_fdRepK0RingEquiv_of]

@[simp] theorem groupAlgebraCharacterK0_apply_one (x : ExactK0 (finiteModulesExactStructure K[G])) :
    groupAlgebraCharacterK0 K G x 1 = (finrankK0 K K[G] x : K) :=
  fdRepK0_ind x (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ ha ↦ by simp [map_neg, ha]) fun V ↦ by
      rw [groupAlgebraCharacterK0_fdRepK0RingEquiv_of, finrankK0_fdRepK0RingEquiv_of,
        FDRep.char_one, Int.cast_natCast]

@[simp] theorem groupAlgebraCharacterK0_resK0 {H : Type u} [Monoid H] [Finite H] (φ : H →* G)
    (x : ExactK0 (finiteModulesExactStructure K[G])) :
    groupAlgebraCharacterK0 K H (resK0 K φ x) = groupAlgebraCharacterK0 K G x ∘ φ :=
  fdRepK0_ind x (by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]; rfl)
    (fun _ ha ↦ by simp only [map_neg, ha]; rfl) fun V ↦ by
      rw [resK0_fdRepK0RingEquiv_of, groupAlgebraCharacterK0_fdRepK0RingEquiv_of,
        groupAlgebraCharacterK0_fdRepK0RingEquiv_of]; exact funext (V.character_actionRes φ)
end GroupAlgebraCharacterK0

section GroupAlgebraCharacterK0Group
variable {K G : Type u} [Field K] [Group G] [Finite G]
@[simp] theorem groupAlgebraCharacterK0_indK0 (S : Subgroup G)
    (y : ExactK0 (finiteModulesExactStructure K[S])) :
    groupAlgebraCharacterK0 K G (indK0 K S y) = S.indClassFun (groupAlgebraCharacterK0 K S y) := by
  rw [← S.indClassFunAddHom_apply]
  exact fdRepK0_ind y (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ ha ↦ by simp [map_neg, ha]) fun V ↦ by
      rw [indK0_fdRepK0RingEquiv_of, groupAlgebraCharacterK0_fdRepK0RingEquiv_of,
        groupAlgebraCharacterK0_fdRepK0RingEquiv_of, S.indClassFunAddHom_apply,
        Subgroup.indClassFun_ofFDRep_character]

@[simp] theorem groupAlgebraCharacterK0_groupAlgebraDualK0
    (x : ExactK0 (finiteModulesExactStructure K[G])) (g : G) :
    groupAlgebraCharacterK0 K G (groupAlgebraDualK0 K G x) g = groupAlgebraCharacterK0 K G x g⁻¹ :=
  fdRepK0_ind x (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ ha ↦ by simp [map_neg, ha]) fun V ↦ by
      rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, groupAlgebraCharacterK0_fdRepK0RingEquiv_of,
        groupAlgebraCharacterK0_fdRepK0RingEquiv_of]; exact V.char_dual g
end GroupAlgebraCharacterK0Group

section BrauerCharacters
private lemma isUnit_natCard_of_not_dvd {p : ℕ} {R F : Type*} [CommRing R] [IsLocalRing R]
    [Field F] [Algebra R F] [CharP F p] {H : Type*}
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    (hH : ¬ p ∣ Nat.card H) : IsUnit (Nat.card H : R) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← hπ_ker, RingHom.mem_ker, map_natCast]
  exact (CharP.cast_eq_zero_iff F p (Nat.card H)).not.mpr hH

private lemma projective_of_isUnit_natCard {R H V : Type u} [CommRing R] [Group H] [Finite H]
    [AddCommGroup V] [Module R V] [Module R[H] V] [IsScalarTower R R[H] V] [Module.Projective R V]
    (hu : IsUnit (Nat.card H : R)) : Module.Projective R[H] V := by
  let _ := Fintype.ofFinite H; let q : (V →₀ R[H]) →ₗ[R[H]] V := Finsupp.linearCombination R[H] id
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (q.restrictScalars R) LinearMap.id
    (Finsupp.linearCombination_id_surjective R[H] V)
  refine Module.Projective.of_split (s.equivariantProjection H) q (LinearMap.ext fun v ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.equivariantProjection_apply,
    q.map_smul_of_tower, map_sum]
  have hterm : ∀ g : H, q (s.conjugate g v) = v := fun g ↦ by
    have hqs : q (s (single g (1 : R) • v)) = single g (1 : R) • v :=
      DFunLike.congr_fun hs (single g (1 : R) • v)
    rw [LinearMap.conjugate_apply, map_smul, hqs, ← mul_smul, single_mul_single,
      mul_one, inv_mul_cancel, ← one_def, one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    Fintype.card_eq_nat_card, Ring.inverse_mul_cancel _ hu, one_smul]

private noncomputable def balancedExtensionEquivBaseChangeAsModule {R H : Type u} [CommRing R]
    [Group H] (S : Type u) [CommRing S] [Algebra R S] (P : Type u) [AddCommGroup P] [Module R P]
    [Module R[H] P] [IsScalarTower R R[H] P] :
    BalancedExtension (mapRingHom H (algebraMap R S)) P ≃ₗ[S[H]]
      (_root_.Representation.baseChange S
        (_root_.Representation.ofModule' (k := R) (G := H) P)).asModule := by
  let πS := mapRingHom H (algebraMap R S)
  let ρ := _root_.Representation.ofModule' (k := R) (G := H) P
  let ρS := _root_.Representation.baseChange S ρ
  let fwd : BalancedExtension πS P →ₗ[S[H]] ρS.asModule :=
    BalancedExtension.lift (Q := ρS.asModule)
      { toFun := fun p ↦ ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p)
        map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun a p ↦ by
          induction a using MonoidAlgebra.induction_linear with
          | zero => rw [zero_smul, TensorProduct.tmul_zero, map_zero, map_zero, zero_smul]
          | add _ _ hx hy =>
            rw [add_smul, TensorProduct.tmul_add, map_add, hx, hy, map_add, add_smul]
          | single g r =>
            rw [← mul_one r, ← smul_single', smul_assoc,
              show (1 : S) ⊗ₜ[R] (r • (single g (1 : R) • p)) =
                  algebraMap R S r • ρS g ((1 : S) ⊗ₜ[R] p) by
                rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
                  ← TensorProduct.smul_tmul']; simp [ρS, ρ],
              ρS.asModuleEquiv_symm_map_smul, ρS.asModuleEquiv_symm_map_rho,
              show πS (r • single g 1) = algebraMap S S[H] (algebraMap R S r) * of S H g by
                ext; simp [πS, Algebra.smul_def], mul_smul] }
  let B := BalancedExtension πS P; let _ : Module S B := Module.restrictScalars S S[H] B
  have : IsScalarTower S S[H] B := IsScalarTower.restrictScalars S S[H] B
  let _ : Module R B := Module.compHom B (algebraMap R S)
  have : IsScalarTower R S B := IsScalarTower.of_compHom R S B
  let f₀ : P →ₗ[R] B :=
    { toFun := BalancedExtension.tmul πS 1, map_add' := BalancedExtension.tmul_add _
      map_smul' := fun r p ↦ by
        rw [← algebraMap_smul R[H] r p, RingHom.id_apply, BalancedExtension.tmul_smul, one_mul]
        change BalancedExtension.tmul πS _ p = algebraMap S S[H] (algebraMap R S r) • _
        rw [BalancedExtension.smul_tmul, mul_one]; congr 1; ext; simp [πS] }
  let bwdS : (S ⊗[R] P) →ₗ[S] B :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S _ f₀)
  have hbwdS (s : S) (p : P) :
      bwdS (s ⊗ₜ[R] p) = BalancedExtension.tmul πS (algebraMap S S[H] s) p :=
    (BalancedExtension.smul_tmul (f := πS) (algebraMap S S[H] s) 1 p).trans (by rw [mul_one])
  have hfp (p : P) :
      fwd (BalancedExtension.tmul πS 1 p) = ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p) :=
    (BalancedExtension.lift_tmul (Q := ρS.asModule) _ 1 p).trans (one_smul _ _)
  let bwd : ρS.asModule →ₗ[S[H]] B :=
    { toFun := fun w ↦ bwdS (ρS.asModuleEquiv w), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a w ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [RingHom.id_apply, zero_smul, map_zero, map_zero, zero_smul]
        | add _ _ hx hy =>
          simp only [RingHom.id_apply] at hx hy ⊢; rw [add_smul, map_add, map_add, hx, hy, add_smul]
        | single g s =>
          rw [RingHom.id_apply, ← mul_one s, ← smul_single', smul_assoc,
            ρS.asModuleEquiv.map_smul, bwdS.map_smul, _root_.Representation.asModuleEquiv_map_smul,
            show ρS.asAlgebraHom (single g 1) = ρS g by rw [← of_apply]; simp]
          have hkey (z : S ⊗[R] P) : bwdS (ρS g z) = single g (1 : S) • bwdS z := by
            induction z using TensorProduct.inductionOn with
            | tmul s' p =>
              rw [show ρS g (s' ⊗ₜ[R] p) = s' ⊗ₜ[R] (single g (1 : R) • p) by simp [ρS, ρ],
                hbwdS, hbwdS, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul,
                show πS (single g 1) = single g (1 : S) by simp [πS],
                ← of_apply, Algebra.commutes, of_apply]
            | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
          rw [hkey (ρS.asModuleEquiv w)]
          exact (IsScalarTower.smul_assoc s (single g (1 : S)) _).symm }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun w ↦ ?_)
    (BalancedExtension.hom_ext fun p ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [← ρS.asModuleEquiv.symm_apply_apply w]; generalize ρS.asModuleEquiv w = z
    induction z using TensorProduct.inductionOn with
    | tmul s p =>
      change fwd (bwdS (ρS.asModuleEquiv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] p)))) = _
      rw [ρS.asModuleEquiv.apply_symm_apply, hbwdS, BalancedExtension.tmul_eq_smul_one_tmul,
        map_smul, hfp, ← ρS.asModuleEquiv_symm_map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change bwdS (ρS.asModuleEquiv (fwd (BalancedExtension.tmul πS 1 p))) = _
    rw [hfp, ρS.asModuleEquiv.apply_symm_apply, hbwdS, map_one]

private lemma resK0_conj_comp {k H G : Type u} [Field k] [Group H] [Finite H] [Group G] [Finite G]
    (u : G) (φ : H →* G) (x : ExactK0 (finiteModulesExactStructure k[G])) :
    resK0 k ((MulAut.conj u).toMonoidHom.comp φ) x = resK0 k φ x :=
  fdRepK0_ind x (by rw [map_zero, map_zero]) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun _ ha ↦ by rw [map_neg, map_neg, ha]) fun V ↦ by
      let VH : FDRep k H := (Action.res (FGModuleCat k) φ).obj V
      let Vc : FDRep k H := (Action.res (FGModuleCat k) ((MulAut.conj u).toMonoidHom.comp φ)).obj V
      let _ : Module.Finite k[H] (_root_.Representation.asModule VH.ρ) :=
        Module.Finite.of_restrictScalars_finite k k[H] _
      let _ : Module.Finite k[H] (_root_.Representation.asModule Vc.ρ) :=
        Module.Finite.of_restrictScalars_finite k k[H] _
      rw [resK0_fdRepK0RingEquiv_of, resK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of,
        fdRepK0RingEquiv_of]
      have hu₁ : (V.ρ u⁻¹).comp (V.ρ u) = LinearMap.id := by
        rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      have hu₂ : (V.ρ u).comp (V.ρ u⁻¹) = LinearMap.id := by
        rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
      let e : _root_.Representation.Equiv Vc.ρ VH.ρ :=
        .mk (LinearEquiv.ofLinearMap (V.ρ u⁻¹) (V.ρ u) hu₁ hu₂) fun h ↦
          LinearMap.ext fun v ↦ by
            let w : V := v; change V.ρ u⁻¹ (V.ρ (u * φ h * u⁻¹) w) = V.ρ (φ h) (V.ρ u⁻¹ w)
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; congr 1; group
      exact ExactK0.of_congr (TauCeti.Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

private noncomputable def dualBaseChangeEquiv {R S H M : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Group H] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (ρ : _root_.Representation R H M) :
    (_root_.Representation.baseChange S ρ.dual).Equiv (_root_.Representation.baseChange S ρ).dual :=
  .mk ((LinearMap.isBaseChange_baseChangeHom R S M R).equiv.trans
      (LinearEquiv.congrRight (TensorProduct.AlgebraTensorModule.rid R S S))) fun g ↦ by
    refine TensorProduct.AlgebraTensorModule.ext fun s φ ↦ LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul s' m =>
      simp [_root_.Representation.dual_apply, Module.Dual.transpose_apply,
        IsBaseChange.equiv_tmul, LinearMap.baseChange_tmul, smul_eq_mul]
    | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma decompositionMapK0_groupAlgebraDualK0 {R K F H : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field F] [Algebra R F]
    [Group H] [Finite H] (hπ_surj : Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    (z : ExactK0 (finiteModulesExactStructure K[H])) :
    decompositionMapK0 (K := K) hπ_surj hπ_ker (groupAlgebraDualK0 K H z) =
      groupAlgebraDualK0 F H (decompositionMapK0 (K := K) hπ_surj hπ_ker z) :=
  fdRepK0_ind z (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ ha ↦ by simp [map_neg, ha]) fun V ↦ by
      let _ : Module R (V : Type u) := Module.compHom (V : Type u) (algebraMap R K)
      have : IsScalarTower R K (V : Type u) := IsScalarTower.of_compHom R K (V : Type u)
      obtain ⟨L, -, hLfin, hLfree, ⟨eLK⟩⟩ := exists_stableLattice_of_finiteDimensional (R := R) V.ρ
      let _ := hLfin; let _ := hLfree; let bL := Module.Free.chooseBasis R L.toSubmodule
      let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex R L.toSubmodule)
      let _ : Module.Finite R (Module.Dual R L.toSubmodule) := .of_basis bL.dualBasis
      have : Module.IsTorsionFree R (Module.Dual R L.toSubmodule) := inferInstance
      let ρL := L.toRepresentation
      rw [groupAlgebraDualK0_fdRepK0RingEquiv_of,
        decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker
          (FDRep.of (_root_.Representation.dual V.ρ)) ρL.dual
          ((dualBaseChangeEquiv (S := K) ρL).trans eLK.dual),
        decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V ρL eLK]
      let WF : FDRep F H := FDRep.of (_root_.Representation.baseChange F ρL)
      let _ : Module.Finite F[H] (_root_.Representation.asModule WF.ρ) :=
        Module.Finite.of_restrictScalars_finite F F[H] _
      let _ : Module.Finite F[H]
          (_root_.Representation.asModule (_root_.Representation.dual WF.ρ)) :=
        Module.Finite.of_restrictScalars_finite F F[H] _
      let _ : Module.Finite F[H] (_root_.Representation.baseChange F ρL.dual).asModule :=
        Module.Finite.of_restrictScalars_finite F F[H] _
      let _ : Module.Finite F[H] (_root_.Representation.baseChange F ρL).dual.asModule :=
        Module.Finite.of_restrictScalars_finite F F[H] _
      change _ = groupAlgebraDualK0 F H
        (ExactK0.of (FGModuleCat.of F[H] (_root_.Representation.asModule WF.ρ)))
      rw [groupAlgebraDualK0_of_asModule WF]
      exact ExactK0.of_congr (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (dualBaseChangeEquiv (S := F) ρL)).toFGModuleCatIso

section PRegularLift
variable {p : ℕ} {R K F H : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [CharP F p] [Group H] [Finite H]
  (hπ_surj : Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R) (hH : ¬ p ∣ Nat.card H)
private noncomputable def pRegularLiftK0 :
    ExactK0 (finiteModulesExactStructure F[H]) →+ ExactK0 (finiteModulesExactStructure K[H]) :=
  have : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F p _).not.mpr hH⟩
  (brauerLiftK0 (K := K) hπ_surj hπ_ker).comp (cartanLinearEquivK0 F H).symm.toAddMonoidHom

private lemma decompositionMapK0_pRegularLiftK0 (y : ExactK0 (finiteModulesExactStructure F[H])) :
    decompositionMapK0 (K := K) hπ_surj hπ_ker (pRegularLiftK0 hπ_surj hπ_ker hH y) = y := by
  have : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F p _).not.mpr hH⟩
  simp [pRegularLiftK0]

private lemma pRegularLiftK0_decompositionMapK0 (z : ExactK0 (finiteModulesExactStructure K[H])) :
    pRegularLiftK0 hπ_surj hπ_ker hH (decompositionMapK0 (K := K) hπ_surj hπ_ker z) = z :=
  fdRepK0_ind z (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun _ ha ↦ by simp [map_neg, ha]) fun V ↦ by
      have : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F p _).not.mpr hH⟩
      let _ : Module R (V : Type u) := Module.compHom (V : Type u) (algebraMap R K)
      have : IsScalarTower R K (V : Type u) := IsScalarTower.of_compHom R K (V : Type u)
      obtain ⟨L, -, hLfin, hLfree, ⟨eLK⟩⟩ := exists_stableLattice_of_finiteDimensional (R := R) V.ρ
      let _ := hLfin; let _ := hLfree; let ρL := L.toRepresentation
      have : Module.Finite R[H] ρL.asModule := Module.Finite.of_restrictScalars_finite R R[H] _
      have : Module.Projective R ρL.asModule := Module.Projective.of_equiv ρL.asModuleEquiv.symm
      have : Module.Projective R[H] ρL.asModule :=
        projective_of_isUnit_natCard (isUnit_natCard_of_not_dvd hπ_ker hH)
      let PL : (finiteProjectiveModules R[H]).FullSubcategory :=
        ⟨ModuleCat.of R[H] ρL.asModule, finiteProjectiveModules_iff.mpr ⟨inferInstance, ‹_›⟩⟩
      let uF := projReductionK0Equiv hπ_surj hπ_ker (ExactK0.of.{u} PL)
      let _ : Module.Finite K[H] (_root_.Representation.asModule V.ρ) :=
        Module.Finite.of_restrictScalars_finite K K[H] _
      have hlift : brauerLiftK0 (K := K) hπ_surj hπ_ker uF =
          fdRepK0RingEquiv K H (ExactK0.of V) := by
        rw [brauerLiftK0_projReductionK0Equiv_of, cartanMap_of, fdRepK0RingEquiv_of]
        let eRep := ((TauCeti.Representation.equivOfAsModuleLinearEquiv
          (TauCeti.Representation.ofModule'AsModuleEquiv ρL.asModule)).baseChange K).trans eLK
        exact ExactK0.of_congr (ObjectProperty.isoMk _
          (eqToIso (RingHom.finiteProjectiveModulesExtendScalars_obj_obj _ PL) ≪≫
            ((balancedExtensionEquivBaseChangeAsModule K ρL.asModule).trans
              (TauCeti.Representation.asModuleLinearEquivOfEquiv eRep)).toModuleIso))
      have hdec := congrArg (decompositionMapK0 (K := K) hπ_surj hπ_ker) hlift
      rw [decompositionMapK0_brauerLiftK0] at hdec
      rw [← hdec, pRegularLiftK0, AddMonoidHom.comp_apply]
      change brauerLiftK0 (K := K) hπ_surj hπ_ker
        ((cartanLinearEquivK0 F H).symm (cartanMap F[H] uF)) = _
      rw [← cartanLinearEquivK0_apply uF, LinearEquiv.symm_apply_apply, hlift]

private noncomputable def pRegularLiftRingEquiv :
    ExactK0 (finiteModulesExactStructure F[H]) ≃+* ExactK0 (finiteModulesExactStructure K[H]) :=
  (RingEquiv.ofBijective (decompositionMapK0 (K := K) (G := H) hπ_surj hπ_ker)
    ⟨HasLeftInverse.injective ⟨pRegularLiftK0 hπ_surj hπ_ker hH,
      pRegularLiftK0_decompositionMapK0 hπ_surj hπ_ker hH⟩,
     HasRightInverse.surjective ⟨pRegularLiftK0 hπ_surj hπ_ker hH,
      decompositionMapK0_pRegularLiftK0 hπ_surj hπ_ker hH⟩⟩).symm

private lemma pRegularLiftRingEquiv_apply (y : ExactK0 (finiteModulesExactStructure F[H])) :
    pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hH y = pRegularLiftK0 hπ_surj hπ_ker hH y :=
  (pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hH).symm.injective <|
    ((pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hH).symm_apply_apply y).trans
      (decompositionMapK0_pRegularLiftK0 hπ_surj hπ_ker hH y).symm

private lemma pRegularLiftRingEquiv_eq_iff (y : ExactK0 (finiteModulesExactStructure F[H]))
    (z : ExactK0 (finiteModulesExactStructure K[H])) :
    pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hH y = z ↔
      decompositionMapK0 (K := K) hπ_surj hπ_ker z = y :=
  ⟨fun h ↦ h ▸ (pRegularLiftRingEquiv_apply (K := K) hπ_surj hπ_ker hH y ▸
      decompositionMapK0_pRegularLiftK0 hπ_surj hπ_ker hH y),
   fun h ↦ h ▸ (pRegularLiftRingEquiv_apply (K := K) hπ_surj hπ_ker hH _).trans
      (pRegularLiftK0_decompositionMapK0 hπ_surj hπ_ker hH z)⟩
end PRegularLift

section BrauerCharAPI
variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
  (hπ_surj : Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- **Brauer character ring homomorphism** $G_0(F[G]) \to \mathrm{Fun}(G^0, K)$. -/
noncomputable def brauerCharacterK0 :
    ExactK0 (finiteModulesExactStructure F[G]) →+* (pRegularSet p G → K) :=
  RingHom.pi fun g ↦
    let H := Subgroup.zpowers g.val; let _ : Finite H := g.property.finite_zpowers
    (Pi.evalRingHom (fun _ : H ↦ K) ⟨g.val, Subgroup.mem_zpowers g.val⟩).comp <|
      (groupAlgebraCharacterK0 K H).comp <|
        (pRegularLiftRingEquiv (K :=
            K) hπ_surj hπ_ker g.property.not_dvd_natCard_zpowers).toRingHom.comp
          (resK0RingHom F H.subtype)

private lemma brauerCharacterK0_eq_pRegularLiftRingEquiv
    (x : ExactK0 (finiteModulesExactStructure F[G])) (g : pRegularSet p G) :
    let H := Subgroup.zpowers g.val; let _ : Finite H := g.property.finite_zpowers
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker x g =
      groupAlgebraCharacterK0 K H
        (pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker g.property.not_dvd_natCard_zpowers
          (resK0 F H.subtype x)) ⟨g.val, Subgroup.mem_zpowers g.val⟩ := by
  simp only [brauerCharacterK0, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, coe_resK0RingHom]

/-- Explicit cyclic-lift formula for `TauCeti.brauerCharacterK0`. -/
theorem brauerCharacterK0_apply (x : ExactK0 (finiteModulesExactStructure F[G]))
    (g : pRegularSet p G) :
    let H := Subgroup.zpowers g.val; let _ : Finite H := g.property.finite_zpowers
    have _ : NeZero (Nat.card H : F) :=
      ⟨(CharP.cast_eq_zero_iff F p _).not.mpr g.property.not_dvd_natCard_zpowers⟩
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker x g =
      groupAlgebraCharacterK0 K H (brauerLiftK0 (K := K) hπ_surj hπ_ker
        ((cartanLinearEquivK0 F H).symm (resK0 F H.subtype x)))
        ⟨g.val, Subgroup.mem_zpowers g.val⟩ := by
  rw [brauerCharacterK0_eq_pRegularLiftRingEquiv, pRegularLiftRingEquiv_apply]; rfl

/-- **Brauer character** $\varphi_M : G^0 \to K$ of a finitely generated left $F[G]$-module $M$. -/
noncomputable def brauerCharacter (M : FGModuleCat.{u} F[G]) : pRegularSet p G → K :=
  brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker (ExactK0.of M)

/-- Defining equation for `TauCeti.brauerCharacter`. -/
theorem brauerCharacter_def (M : FGModuleCat.{u} F[G]) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M =
      brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker (ExactK0.of M) := (rfl)

/-- Evaluating `TauCeti.brauerCharacterK0` at $1 \in G^0$ recovers virtual $F$-dimension. -/
@[simp, grind =] theorem brauerCharacterK0_apply_one
    (x : ExactK0 (finiteModulesExactStructure F[G])) :
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker x 1 = (finrankK0 F F[G] x : K) := by
  let H := Subgroup.zpowers (1 : G); let _ : Finite H :=
      (1 : pRegularSet p G).property.finite_zpowers
  have hH : ¬ p ∣ Nat.card H := (1 : pRegularSet p G).property.not_dvd_natCard_zpowers
  let z := pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hH (resK0 F H.subtype x)
  rw [brauerCharacterK0_eq_pRegularLiftRingEquiv]
  change groupAlgebraCharacterK0 K H z (1 : H) = _
  rw [groupAlgebraCharacterK0_apply_one, ← finrankK0_decompositionMapK0 hπ_surj hπ_ker z,
    (pRegularLiftRingEquiv_eq_iff (K := K) hπ_surj hπ_ker hH _ z).mp rfl, finrankK0_resK0]

/-- For every $M \in \mathrm{mod}\,F[G]$, $\varphi_M(1) = (\dim_F M : K)$. -/
@[simp, grind =] theorem brauerCharacter_apply_one (M : FGModuleCat.{u} F[G]) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M 1 =
      (let _ : Module F M := Module.restrictScalars F F[G] M; (Module.finrank F M : K)) := by
  rw [brauerCharacter_def, brauerCharacterK0_apply_one, finrankK0_of, Int.cast_natCast]

/-- Short-exact additivity $\varphi_{X_2} = \varphi_{X_1} + \varphi_{X_3}$ of Brauer characters. -/
theorem brauerCharacter_eq_add_of_shortExact {S : ShortComplex (FGModuleCat.{u} F[G])}
    (hS : (S.map (ModuleCat.isFG F[G]).ι).ShortExact) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S.X₂ =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S.X₁ +
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S.X₃ := by
  rw [brauerCharacter_def, brauerCharacter_def, brauerCharacter_def,
    ExactK0.of_conflation ((finiteModulesExactStructure_conflation_iff F[G] S).mpr hS), map_add]

/-- Conjugation invariance $\varphi(x g x^{-1}) = \varphi(g)$ of `TauCeti.brauerCharacterK0`. -/
theorem brauerCharacterK0_conj
    (y : ExactK0 (finiteModulesExactStructure F[G])) (x g : G) (hg : IsPRegularElem p g) :
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker y
        ⟨x * g * x⁻¹, (isPRegularElem_conj_iff x g).mpr hg⟩ =
      brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker y ⟨g, hg⟩ := by
  let H := Subgroup.zpowers g; let H' := Subgroup.zpowers (x * g * x⁻¹)
  let _ : Finite H := hg.finite_zpowers
  let _ : Finite H' := ((isPRegularElem_conj_iff x g).mpr hg).finite_zpowers
  let eConj : H ≃* H' := ((MulAut.conj x).subgroupMap H).trans
    (MulEquiv.subgroupCongr (MonoidHom.map_zpowers _ g))
  have hcomp : H'.subtype.comp eConj.toMonoidHom =
      (MulAut.conj x).toMonoidHom.comp H.subtype := by ext; rfl
  let z' := pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker
    ((isPRegularElem_conj_iff x g).mpr hg).not_dvd_natCard_zpowers (resK0 F H'.subtype y)
  have hz : pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker hg.not_dvd_natCard_zpowers
      (resK0 F H.subtype y) = resK0 K eConj.toMonoidHom z' := by
    rw [pRegularLiftRingEquiv_eq_iff, decompositionMapK0_resK0,
      (pRegularLiftRingEquiv_eq_iff (K := K) hπ_surj hπ_ker _ _ z').mp rfl,
      ← AddMonoidHom.comp_apply, ← resK0_comp, hcomp, resK0_conj_comp]
  rw [brauerCharacterK0_eq_pRegularLiftRingEquiv, brauerCharacterK0_eq_pRegularLiftRingEquiv, hz,
    groupAlgebraCharacterK0_resK0]; rfl

/-- Conjugation invariance $\varphi_M(x g x^{-1}) = \varphi_M(g)$ of `TauCeti.brauerCharacter`. -/
theorem brauerCharacter_conj (M : FGModuleCat.{u} F[G]) (x g : G) (hg : IsPRegularElem p g) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M
        ⟨x * g * x⁻¹, (isPRegularElem_conj_iff x g).mpr hg⟩ =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M ⟨g, hg⟩ :=
  brauerCharacterK0_conj hπ_surj hπ_ker (ExactK0.of M) x g hg

/-- **Modular decomposition character identity**: $\varphi_{d(z)}(g) = \mathrm{ch}_G(z)(g)$. -/
@[simp, grind =] theorem brauerCharacterK0_decompositionMapK0
    (z : ExactK0 (finiteModulesExactStructure K[G])) (g : pRegularSet p G) :
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker
        (decompositionMapK0 (K := K) hπ_surj hπ_ker z) g = groupAlgebraCharacterK0 K G z g.val := by
  rw [brauerCharacterK0_eq_pRegularLiftRingEquiv, ← decompositionMapK0_resK0,
    pRegularLiftRingEquiv_apply, pRegularLiftK0_decompositionMapK0,
    groupAlgebraCharacterK0_resK0]; rfl

/-- **Character decomposition on $G^0$**: $\chi_{V_r}(g) = \sum_i d_{r, i}\,\varphi_{S_i}(g)$. -/
theorem character_eq_sum_decompositionMatrix_mul_brauerCharacter {J I : Type*} [Fintype I]
    (V : J → FGModuleCat.{u} K[G]) (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (r : J) (g : pRegularSet p G) :
    (let _ : Module K (V r).obj := Module.restrictScalars K K[G] (V r).obj
    have _ : IsScalarTower K K[G] (V r).obj := IsScalarTower.restrictScalars K K[G] (V r).obj
    have _ : Module.Finite K (V r).obj := .trans K[G] (V r).obj
    (_root_.Representation.ofModule' (k := K) (G := G) (V r).obj).character g.val) =
      ∑ i, (decompositionMatrix V S hπ_surj hπ_ker r i : K) *
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) g := by
  let _ : Module K (V r).obj := Module.restrictScalars K K[G] (V r).obj
  have : IsScalarTower K K[G] (V r).obj := IsScalarTower.restrictScalars K K[G] (V r).obj
  have : Module.Finite K[G] (V r).obj := (V r).property; have : Module.Finite K (V r).obj :=
      .trans K[G] _
  let W : FDRep K G := FDRep.of (_root_.Representation.ofModule' (k := K) (G := G) (V r).obj)
  let _ : Module.Finite K[G] (_root_.Representation.asModule W.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[G] _
  have hW : fdRepK0RingEquiv K G (ExactK0.of W) = ExactK0.of (V r) := by
    rw [fdRepK0RingEquiv_of]
    exact ExactK0.of_congr
      (TauCeti.Representation.ofModule'AsModuleEquiv (V r).obj).toFGModuleCatIso
  have hch : (_root_.Representation.ofModule' (k := K) (G := G) (V r).obj).character g.val =
      groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g.val := by
    rw [← hW, groupAlgebraCharacterK0_fdRepK0RingEquiv_of]; rfl
  rw [hch, ← brauerCharacterK0_decompositionMapK0 (p := p) hπ_surj hπ_ker,
    decompositionMapK0_of_eq_sum V S hSnoniso hSexhaustive hπ_surj hπ_ker r, map_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]; rfl

/-- For any finite-dimensional $K$-representation $V$ of $G$ and exhaustive pairwise nonisomorphic
simple $F[G]$-module family $S$, $\chi_V(g) = \sum_i [d_G([V]) : S_i]\,\varphi_{S_i}(g)$. -/
theorem character_fdRep_eq_sum_brauerCharacter {I : Type*} [Fintype I] [IsArtinianRing F[G]]
    (V : FDRep K G) (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (g : pRegularSet p G) :
    V.character g.val = ∑ i,
      (jordanHolderCoordinate F[G] (S i) (decompositionMapK0 (K := K) hπ_surj hπ_ker
        (fdRepK0RingEquiv K G (ExactK0.of V))) : K) *
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) g := by
  let _ : Module.Finite K[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[G] _
  let Vfam : Unit → FGModuleCat.{u} K[G] :=
    fun _ ↦ FGModuleCat.of K[G] (_root_.Representation.asModule V.ρ)
  conv_lhs =>
    rw [← congrFun (groupAlgebraCharacterK0_fdRepK0RingEquiv_of V) g.val,
      ← brauerCharacterK0_decompositionMapK0 (p := p) hπ_surj hπ_ker, fdRepK0RingEquiv_of,
      decompositionMapK0_of_eq_sum Vfam S hSnoniso hSexhaustive hπ_surj hπ_ker (),
      map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, decompositionMatrix_apply, fdRepK0RingEquiv_of,
      brauerCharacter_def]

/-- Tensor multiplicativity $\varphi_{V \otimes_F W}(g) = \varphi_V(g)\,\varphi_W(g)$ on $G^0$. -/
theorem brauerCharacter_tensor_fdRep (V W : FDRep F G) (g : pRegularSet p G) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (asModuleFG (V ⊗ W : FDRep F G).ρ) g =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (asModuleFG V.ρ) g *
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (asModuleFG W.ρ) g := by
  let _ : Module.Finite F[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  let _ : Module.Finite F[G] (_root_.Representation.asModule W.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  let _ : Module.Finite F[G] (_root_.Representation.asModule (V ⊗ W : FDRep F G).ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  rw [brauerCharacter_def, brauerCharacter_def, brauerCharacter_def, ← of_asModule_mul_of_asModule,
    map_mul, Pi.mul_apply]

/-- Contragredient inversion $\varphi_{y^*}(g) = \varphi_y(g^{-1})$ on $G^0$. -/
@[simp, grind =] theorem brauerCharacterK0_groupAlgebraDualK0
    (y : ExactK0 (finiteModulesExactStructure F[G])) (g : pRegularSet p G) :
    brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker (groupAlgebraDualK0 F G y) g =
      brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker y g⁻¹ := by
  let H := Subgroup.zpowers g.val; let H' := Subgroup.zpowers g.val⁻¹
  let _ : Finite H := g.property.finite_zpowers; let _ : Finite H' := g⁻¹.property.finite_zpowers
  let eInv : H ≃* H' := MulEquiv.subgroupCongr Subgroup.zpowers_inv.symm
  have hsub : H'.subtype.comp eInv.toMonoidHom = H.subtype := by ext; rfl
  let z := pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker g.property.not_dvd_natCard_zpowers
    (resK0 F H.subtype y)
  let z' := pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker g⁻¹.property.not_dvd_natCard_zpowers
    (resK0 F H'.subtype y)
  have hz' : z = resK0 K eInv.toMonoidHom z' := by
    rw [pRegularLiftRingEquiv_eq_iff, decompositionMapK0_resK0,
      (pRegularLiftRingEquiv_eq_iff (K := K) hπ_surj hπ_ker _ _ z').mp rfl,
      ← AddMonoidHom.comp_apply, ← resK0_comp, hsub]
  have hdual : pRegularLiftRingEquiv (K := K) hπ_surj hπ_ker g.property.not_dvd_natCard_zpowers
      (resK0 F H.subtype (groupAlgebraDualK0 F G y)) = groupAlgebraDualK0 K H z := by
    rw [pRegularLiftRingEquiv_eq_iff, decompositionMapK0_groupAlgebraDualK0,
      (pRegularLiftRingEquiv_eq_iff (K := K) hπ_surj hπ_ker _ _ z).mp rfl, resK0_groupAlgebraDualK0]
  rw [brauerCharacterK0_eq_pRegularLiftRingEquiv, brauerCharacterK0_eq_pRegularLiftRingEquiv,
    hdual, groupAlgebraCharacterK0_groupAlgebraDualK0]
  change groupAlgebraCharacterK0 K H z ⟨g.val⁻¹, _⟩ = _
  rw [hz', groupAlgebraCharacterK0_resK0]; rfl

/-- Contragredient inversion $\varphi_{V^*}(g) = \varphi_V(g^{-1})$ on $G^0$ for any
finite-dimensional $F$-representation $V$ of $G$. -/
theorem brauerCharacter_dual_fdRep (V : FDRep F G) (g : pRegularSet p G) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker
        (asModuleFG (_root_.Representation.dual V.ρ)) g =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (asModuleFG V.ρ) g⁻¹ := by
  let _ : Module.Finite F[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  let _ : Module.Finite F[G] (_root_.Representation.asModule (_root_.Representation.dual V.ρ)) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  rw [brauerCharacter_def, brauerCharacter_def, ← groupAlgebraDualK0_of_asModule,
    brauerCharacterK0_groupAlgebraDualK0]
end BrauerCharAPI

section ProjectiveCharacters
private lemma brauerLiftK0_projReductionK0Equiv {R K F G : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K]
    [Algebra R K] [Field F] [Algebra R F] [Group G] [Finite G]
    (hπ_surj : Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure R[G])) :
    brauerLiftK0 (K := K) hπ_surj hπ_ker (projReductionK0Equiv hπ_surj hπ_ker w) =
      cartanMap K[G] ((mapRingHom G (algebraMap R K)).finiteProjectiveModulesK0Extend w) :=
  DFunLike.congr_fun (ExactK0.hom_ext
    (f := (brauerLiftK0 (K := K) hπ_surj hπ_ker).comp
      (projReductionK0Equiv hπ_surj hπ_ker).toAddMonoidHom)
    (g := (cartanMap K[G]).comp (mapRingHom G (algebraMap R K)).finiteProjectiveModulesK0Extend)
    fun P ↦ by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        brauerLiftK0_projReductionK0Equiv_of, AddMonoidHom.comp_apply,
        RingHom.finiteProjectiveModulesK0Extend_of]) w

private lemma brauerLiftK0_projIndK0 {R K F G : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K]
    [Algebra R K] [Field F] [Algebra R F] [Group G] [Finite G]
    (hπ_surj : Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R) (H : Subgroup G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure F[H])) :
    brauerLiftK0 (K := K) hπ_surj hπ_ker (projIndK0 F H u) =
      indK0 K H (brauerLiftK0 (K := K) hπ_surj hπ_ker u) := by
  obtain ⟨w, rfl⟩ := (projReductionK0Equiv (G := H) hπ_surj hπ_ker).surjective u
  have hsq : ∀ (S : Type u) [CommRing S] [Algebra R S],
      (mapDomainRingHom S H.subtype).comp (mapRingHom H (algebraMap R S)) =
        (mapRingHom G (algebraMap R S)).comp (mapDomainRingHom R H.subtype) := fun S _ _ ↦ by
    ext <;> simp
  have hindF : projIndK0 F H (projReductionK0Equiv hπ_surj hπ_ker w) =
      projReductionK0Equiv hπ_surj hπ_ker
        ((mapDomainRingHom R H.subtype).finiteProjectiveModulesK0Extend w) := by
    rw [projIndK0_def, projReductionK0Equiv_apply, projReductionK0Equiv_apply,
      ← AddMonoidHom.comp_apply, ← RingHom.finiteProjectiveModulesK0Extend_comp, hsq F,
      RingHom.finiteProjectiveModulesK0Extend_comp, AddMonoidHom.comp_apply]
  rw [hindF, brauerLiftK0_projReductionK0Equiv, brauerLiftK0_projReductionK0Equiv,
    ← AddMonoidHom.comp_apply (mapRingHom G (algebraMap R K)).finiteProjectiveModulesK0Extend,
    ← RingHom.finiteProjectiveModulesK0Extend_comp, ← hsq K,
    RingHom.finiteProjectiveModulesK0Extend_comp, AddMonoidHom.comp_apply, ← projIndK0_def,
    cartanMap_projIndK0]

section FiniteGroup
variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K]
  [Field F] [Algebra R F] [Group G] [Finite G]
  (hπ_surj : Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
/-- **Projective character homomorphism** $\Phi : K_0(\mathrm{proj}\,F[G]) \to_+ \mathrm{Fun}(G, K)$
sending $[P]$ to the ordinary character of Brauer's lift $e_G([P]) \in G_0(K[G])$. -/
noncomputable def projectiveModuleCharacterK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure F[G]) →+ (G → K) :=
  (groupAlgebraCharacterK0 K G).toAddMonoidHom.comp (brauerLiftK0 (K := K) hπ_surj hπ_ker)

/-- Defining formula for `TauCeti.projectiveModuleCharacterK0`. -/
theorem projectiveModuleCharacterK0_apply
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure F[G])) :
    projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker u =
      groupAlgebraCharacterK0 K G (brauerLiftK0 (K := K) hπ_surj hπ_ker u) := (rfl)

/-- **Projective character** $\Phi_P : G \to K$ of $P \in \mathrm{proj}\,F[G]$. -/
noncomputable def projectiveModuleCharacter
    (P : (finiteProjectiveModules F[G]).FullSubcategory) : G → K :=
  projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} P)

/-- Defining equation for `TauCeti.projectiveModuleCharacter`. -/
theorem projectiveModuleCharacter_def (P : (finiteProjectiveModules F[G]).FullSubcategory) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker P =
      projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} P) := (rfl)

/-- On $G^0$, `projectiveModuleCharacterK0` agrees with `brauerCharacterK0 ∘ cartanMap`. -/
@[simp, grind =] theorem projectiveModuleCharacterK0_apply_pRegular [IsFractionRing R K]
    [Fact p.Prime] [CharP F p]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure F[G])) (g : pRegularSet p G) :
    projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker u g.val =
      brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker (cartanMap F[G] u) g := by
  rw [projectiveModuleCharacterK0_apply,
    ← decompositionMapK0_brauerLiftK0 (K := K) hπ_surj hπ_ker u,
    brauerCharacterK0_decompositionMapK0]

/-- Evaluating $\Phi_P$ at $g \in G^0$ recovers the Brauer character $\varphi_P(g)$. -/
@[simp, grind =] theorem projectiveModuleCharacter_apply_pRegular [IsFractionRing R K]
    [Fact p.Prime] [CharP F p]
    (P : (finiteProjectiveModules F[G]).FullSubcategory) (g : pRegularSet p G) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker P g.val =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (FGModuleCat.of F[G] P.obj) g := by
  rw [projectiveModuleCharacter_def, projectiveModuleCharacterK0_apply_pRegular, cartanMap_of,
    brauerCharacter_def]

/-- Restricting $\Phi_P$ to $G^0$ recovers the Brauer character $\varphi_P$. -/
@[simp] theorem projectiveModuleCharacter_comp_subtype_eq_brauerCharacter [IsFractionRing R K]
    [Fact p.Prime] [CharP F p] (P : (finiteProjectiveModules F[G]).FullSubcategory) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker P ∘ Subtype.val =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (FGModuleCat.of F[G] P.obj) :=
  funext fun g ↦ projectiveModuleCharacter_apply_pRegular hπ_surj hπ_ker P g

/-- **$p$-singular vanishing of projective characters**: for $\mathrm{char}(K) = 0$ and every
$p$-singular $g \in G \setminus G^0$, $\Phi_u(g) = 0$. -/
theorem projectiveModuleCharacterK0_apply_of_not_isPRegularElem
    [Fact p.Prime] [CharP F p] [CharZero K]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure F[G])) {g : G}
    (hg : ¬ IsPRegularElem p g) :
    projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker u g = 0 := by
  obtain ⟨a, ha⟩ := exists_linearCombination_indK0_resK0_eq_sum_artinCoeff (k := F) (G := G) p
  have h1 : ∑ D ∈ a.support, a D • indK0 F D.val 1 =
      Nat.card G • (1 : ExactK0 (finiteModulesExactStructure F[G])) := by
    simpa only [resK0_one, Finsupp.linearCombination_apply, Finsupp.sum] using
      (ha 1).trans (natCard_nsmul_eq_sum_artinCoeff_indK0_resK0 F G 1).symm
  have hact := congrArg (fun x ↦ projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker (x • u) g) h1
  rw [Finset.sum_smul, map_sum, Finset.sum_apply, smul_assoc, one_smul, map_nsmul, Pi.smul_apply,
    nsmul_eq_mul] at hact
  have hzero : ∀ D ∈ a.support,
      projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker ((a D • indK0 F D.val 1) • u) g = 0 := by
    intro D _
    rw [smul_assoc, map_zsmul, Pi.smul_apply, ← projIndK0_smul_resK0, one_smul,
      projectiveModuleCharacterK0_apply, brauerLiftK0_projIndK0, groupAlgebraCharacterK0_indK0]
    suffices h0 : D.val.indClassFun (groupAlgebraCharacterK0 K D.val
        (brauerLiftK0 hπ_surj hπ_ker (projResK0 F D.val u))) g = 0 by rw [h0, smul_zero]
    classical
    rw [Subgroup.indClassFun_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with ht
    · exfalso; refine hg ((isPRegularElem_conj_iff (Quotient.out t)⁻¹ g).mp ?_)
      rw [inv_inv, ← isPRegularElem_subtype_iff (H := D.val) (x := ⟨_, ht⟩),
        isPRegularElem_of_prime_iff Fact.out]
      exact ⟨isOfFinOrder_of_finite _, fun hdvd ↦ D.property.2 (dvd_trans hdvd
          (orderOf_dvd_natCard _))⟩
    · rfl
  rw [Finset.sum_eq_zero hzero] at hact
  exact (mul_eq_zero.mp hact.symm).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- For every $P \in \mathrm{proj}\,F[G]$ and $p$-singular $g \notin G^0$, $\Phi_P(g) = 0$. -/
theorem projectiveModuleCharacter_apply_of_not_isPRegularElem
    [Fact p.Prime] [CharP F p] [CharZero K]
    (P : (finiteProjectiveModules F[G]).FullSubcategory) {g : G} (hg : ¬ IsPRegularElem p g) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker P g = 0 :=
  projectiveModuleCharacterK0_apply_of_not_isPRegularElem hπ_surj hπ_ker (ExactK0.of.{u} P) hg
end FiniteGroup

/-- Averaging $\Phi_u(g)\,f(g^{-1})$ over $G$ equals the $p$-regular pairing on $G^0$. -/
theorem sum_projectiveModuleCharacter_mul_inv_eq_pRegularPairing {p : ℕ} {R K F G : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [CharZero K]
    [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Fintype G]
    (hπ_surj : Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure F[G])) (f : G → K) :
    (Nat.card G : K)⁻¹ * ∑ g : G, projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker u g * f g⁻¹ =
      pRegularPairing p K G (projectiveModuleCharacterK0 (K := K) hπ_surj hπ_ker u ∘ Subtype.val)
        (f ∘ Subtype.val) := by
  rw [pRegularPairing_comp_subtype]; congr 1; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hnot ↦ ?_
  rw [projectiveModuleCharacterK0_apply_of_not_isPRegularElem hπ_surj hπ_ker u
    (mem_pRegularFinset.not.mp hnot), zero_mul]
end ProjectiveCharacters
end BrauerCharacters

/-! ### 3. Concrete $(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ separation witness -/

section DyadicCyclicTwoWitness
/-- Canonical $\mathbb{Z}_2$-algebra structure on $\mathbb{F}_2 = \mathrm{ZMod}\,2$ via
`PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntTwoZModTwoBrauer : Algebra ℤ_[2] (ZMod 2) :=
  (PadicInt.toZMod (p := 2)).toAlgebra

/-- **Dyadic $C_2$ separation witness**: in the $2$-modular system
$(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ on the nontrivial group
$C_2 = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$, $1 \in C_2^0$ is $2$-regular whereas the
generator $\sigma = \mathrm{ofAdd}\,1 \notin C_2^0$ is $2$-singular, and the regular projective
module $P = \mathbb{F}_2[C_2]$ (`cyclicTwoZModTwoProj ()`) satisfies $\Phi_P(1) = 2 \neq 0$,
$\Phi_P(\sigma) = 0$, and $\varphi_{\mathbb{F}_2}(1) = 1$. -/
theorem dyadic_cyclicTwo_projectiveModuleCharacter_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      (1 : Multiplicative (ZMod 2)) ∈ pRegularSet 2 (Multiplicative (ZMod 2)) ∧
      Multiplicative.ofAdd (1 : ZMod 2) ∉ pRegularSet 2 (Multiplicative (ZMod 2)) ∧
      projectiveModuleCharacter (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
        (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
        (cyclicTwoZModTwoProj ()) 1 = 2 ∧
      projectiveModuleCharacter (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
        (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
        (cyclicTwoZModTwoProj ()) (Multiplicative.ofAdd 1) = 0 ∧
      brauerCharacter (p := 2) (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
        (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
        (cyclicTwoZModTwoSimple ()) 1 = 1 := by
  let G := Multiplicative (ZMod 2); let A := (ZMod 2)[G]
  have hnt : Nontrivial G := ⟨⟨1, Multiplicative.ofAdd 1, one_ne_ofAdd_one⟩⟩
  have hsing : ¬ IsPRegularElem 2 (Multiplicative.ofAdd (1 : ZMod 2)) := fun hreg ↦ by
    obtain ⟨-, hndvd⟩ := (isPRegularElem_of_prime_iff Fact.out _).mp hreg
    have hdvd : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by rw [sq, ofAdd_one_mul_ofAdd_one])
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | h2
    · exact one_ne_ofAdd_one (orderOf_eq_one_iff.mp h1).symm
    · exact hndvd (dvd_of_eq h2.symm)
  have hsurj : Surjective (algebraMap ℤ_[2] (ZMod 2)) :=
    ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))
  have hker : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  let ρT := _root_.Representation.trivial (ZMod 2) G (ZMod 2)
  let _ : Module.Finite A ρT.asModule := Module.Finite.of_restrictScalars_finite (ZMod 2) A _
  let T : FGModuleCat A := FGModuleCat.of A ρT.asModule
  have hTsimple : IsSimpleModule A T := by
    rw [← _root_.Representation.irreducible_iff_isSimpleModule_asModule]
    simpa using _root_.Representation.isIrreducible_ofLinearCharacter (1 : G →* (ZMod 2)ˣ)
  obtain ⟨⟨⟩, ⟨eTS⟩⟩ := (isExhaustiveSimpleFamily_iff cyclicTwoZModTwoSimple).mp
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple T hTsimple
  have hfinS : finrankK0 (ZMod 2) A (ExactK0.of (cyclicTwoZModTwoSimple ())) = 1 := by
    rw [ExactK0.of_congr eTS.symm.toFGModuleCatIso, finrankK0_of]
    exact mod_cast (_root_.Representation.finrank_moduleCat_asModule ρT).trans
      (Module.finrank_self (ZMod 2))
  refine ⟨hnt, isPRegularElem_one, hsing, ?_,
    projectiveModuleCharacter_apply_of_not_isPRegularElem (p := 2) hsurj hker _ hsing, ?_⟩
  · have hcartan : cartanMap A (ExactK0.of (cyclicTwoZModTwoProj ())) =
        ExactK0.of (cyclicTwoZModTwoSimple ()) + ExactK0.of (cyclicTwoZModTwoSimple ()) := by
      rw [← decompositionMapK0_brauerLiftK0 (K := ℚ_[2]) hsurj hker,
        brauerLiftK0_cyclicTwoZModTwoProj, map_add,
        decompositionMapK0_cyclicTwoRatPadicSimple, decompositionMapK0_cyclicTwoRatPadicSimple]
    have h1 := projectiveModuleCharacterK0_apply_pRegular (p := 2) (K := ℚ_[2]) hsurj hker
      (ExactK0.of (cyclicTwoZModTwoProj ())) 1
    rw [val_one_pRegularSet, ← projectiveModuleCharacter_def, hcartan, map_add, Pi.add_apply,
      brauerCharacterK0_apply_one, hfinS] at h1
    simpa [one_add_one_eq_two] using h1
  · rw [brauerCharacter_def, brauerCharacterK0_apply_one, hfinS, Int.cast_one]
end DyadicCyclicTwoWitness
end TauCeti
end

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.GrothendieckRing

/-!
# Grothendieck Group Rank, Rank-Zero Rigidity, and Cofinal Free Bases

This module develops the Grothendieck group completion and rational rank of commutative monoids,
the rank-zero finite group rigidity theorem for finitely generated cancellative commutative
monoids, and the existence of full-rank cofinal free bases on finitely generated cancellative
commutative monoids.

## Main declarations
- `AddCommGroup.cardinalRatRank`, `AddCommGroup.ratRank`: cardinal and natural-number torsion-free
  rational rank $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} G)$ of an additive commutative
  group $G$, proven equal whenever $\mathbb{Q} \otimes_{\mathbb{Z}} G$ is finite-dimensional.
- `AddCommMonoid.cardinalGrothendieckRank`, `AddCommMonoid.grothendieckRank`: cardinal and
  natural-number torsion-free rank of an additive commutative monoid $P$ via $\mathrm{Gp}(P)$.
- `AddSubmonoid.toAddSubgroupOfFinite`: promotion of an additive submonoid of a finite additive
  group to an additive subgroup.
- `Algebra.GrothendieckAddGroup.ofAddEquivOfRankZero`: canonical additive isomorphism
  $P \simeq_+ \mathrm{Gp}(P)$ when $P$ is finitely generated, cancellative, and of rank zero.
- `AddCommMonoid.freeSubmonoidEquivOfLinearIndependent`: canonical additive equivalence
  $(\iota \to \mathbb{N}) \simeq_+ \langle \mathrm{range}(q) \rangle_{\mathbb{N}}$ when the
  Grothendieck images of $q : \iota \to P$ are $\mathbb{Z}$-linearly independent.
- `AddCommMonoid.IsCofinalFreeBasis`, `AddCommMonoid.exists_isCofinalFreeBasis`,
  `AddCommMonoid.cofinalFreeBasis`: full-rank cofinal free basis property and canonical basis
  extraction for finitely generated cancellative commutative monoids.
-/

@[expose] public section

universe u

section GrothendieckGroup

namespace Algebra.GrothendieckAddGroup

variable {P : Type*} [AddCommMonoid P]

/-- The image $\iota(P)$ of an additive commutative monoid $P$ generates $\mathrm{Gp}(P)$ as an
additive subgroup. -/
theorem closure_range_of : AddSubgroup.closure (Set.range (of (M := P))) = ⊤ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure (Set.mem_range_self a))
    (AddSubgroup.subset_closure (Set.mem_range_self b))

private lemma closure_image_of_eq_top {S : Set P} (hS : AddSubmonoid.closure S = ⊤) :
    AddSubgroup.closure (of '' S) = ⊤ := by
  rw [← top_le_iff, ← closure_range_of, AddSubgroup.closure_le]
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ AddSubmonoid.closure S := hS ▸ trivial
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx => exact AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact AddSubgroup.add_mem _ ihx ihy

/-- When an additive commutative monoid $P$ is finitely generated, its Grothendieck group
$\mathrm{Gp}(P)$ is a finitely generated additive group. -/
theorem fg_of_fg (hP : (⊤ : AddSubmonoid P).FG) : AddGroup.FG (GrothendieckAddGroup P) := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hP
  exact AddGroup.fg_iff.mpr
    ⟨S.image of, by rw [Finset.coe_image]; exact closure_image_of_eq_top hS, Finset.finite_toSet _⟩

/-- In a cancellative commutative monoid $P$, two formal differences in $\mathrm{Gp}(P)$ satisfy
$\iota(a) - \iota(b) = \iota(c) - \iota(d)$ if and only if $a + d = b + c$. -/
theorem of_sub_of_eq_iff [IsCancelAdd P] {a b c d : P} :
    of a - of b = of c - of d ↔ a + d = b + c := by
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, (of_injective (M := P)).eq_iff,
    add_comm c b]

/-- Addition of formal differences in $\mathrm{Gp}(P)$ satisfies
$(\iota(a) - \iota(b)) + (\iota(c) - \iota(d)) = \iota(a + c) - \iota(b + d)$. -/
theorem of_sub_of_add_of_sub_of (a b c d : P) :
    (of a - of b) + (of c - of d) = of (a + c) - of (b + d) := by
  simp only [map_add]; abel

end Algebra.GrothendieckAddGroup

end GrothendieckGroup

section RationalRank

open scoped TensorProduct DirectSum

namespace AddCommGroup

/-- The cardinal torsion-free rational rank
$\mathrm{rank}_{\mathbb{Z}}(G) := \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} G)$
of an additive commutative group $G$. -/
noncomputable def cardinalRatRank (G : Type u) [AddCommGroup G] : Cardinal.{u} :=
  Module.rank ℚ (ℚ ⊗[ℤ] G)

/-- Definitional equation for `cardinalRatRank`. -/
lemma cardinalRatRank_def (G : Type u) [AddCommGroup G] :
    cardinalRatRank G = Module.rank ℚ (ℚ ⊗[ℤ] G) := rfl

/-- The natural-number torsion-free rational rank
$\mathrm{rank}_{\mathbb{Z}}(G) := \mathrm{finrank}_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} G)$
of an additive commutative group $G$. This equals the cardinal $\mathbb{Q}$-dimension
`AddCommGroup.cardinalRatRank` whenever $\mathbb{Q} \otimes_{\mathbb{Z}} G$ is finite-dimensional
over $\mathbb{Q}$ (in particular for all finitely generated abelian groups $G$), and equals $0$
when $\mathbb{Q} \otimes_{\mathbb{Z}} G$ is infinite-dimensional. -/
noncomputable def ratRank (G : Type*) [AddCommGroup G] : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] G)

/-- Definitional equation for `ratRank`. -/
lemma ratRank_def (G : Type*) [AddCommGroup G] :
    ratRank G = Module.finrank ℚ (ℚ ⊗[ℤ] G) := rfl

/-- The natural-number rational rank equals `Cardinal.toNat` of the cardinal rational rank. -/
lemma ratRank_eq_toNat_cardinalRatRank (G : Type*) [AddCommGroup G] :
    ratRank G = Cardinal.toNat (cardinalRatRank G) := rfl

/-- Additive equivalences preserve the cardinal rational rank. -/
lemma cardinalRatRank_congr {G H : Type u} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    cardinalRatRank G = cardinalRatRank H :=
  (e.toIntLinearEquiv.baseChange ℤ ℚ G H).rank_eq

/-- Additive equivalences preserve the natural-number rational rank. -/
lemma ratRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    ratRank G = ratRank H :=
  (e.toIntLinearEquiv.baseChange ℤ ℚ G H).finrank_eq

/-- For any finitely generated additive commutative group $G$, the rationalized tensor product
$\mathbb{Q} \otimes_{\mathbb{Z}} G$ is finite-dimensional over $\mathbb{Q}$. -/
instance instModuleFiniteRatTensorOfFG (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Module.Finite ℚ (ℚ ⊗[ℤ] G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  infer_instance

/-- When $\mathbb{Q} \otimes_{\mathbb{Z}} G$ is finite-dimensional over $\mathbb{Q}$, the
natural-number rational rank of $G$ equals the cardinal $\mathbb{Q}$-dimension of
$\mathbb{Q} \otimes_{\mathbb{Z}} G$. -/
theorem cast_ratRank_eq_cardinalRatRank (G : Type u) [AddCommGroup G]
    [Module.Finite ℚ (ℚ ⊗[ℤ] G)] : (ratRank G : Cardinal.{u}) = cardinalRatRank G :=
  Module.finrank_eq_rank ℚ (ℚ ⊗[ℤ] G)

/-- For every finitely generated additive commutative group $G$, the natural-number rational rank
of $G$ equals the cardinal $\mathbb{Q}$-dimension of $\mathbb{Q} \otimes_{\mathbb{Z}} G$. -/
theorem cast_ratRank_eq_cardinalRatRank_of_fg (G : Type u) [AddCommGroup G] [AddGroup.FG G] :
    (ratRank G : Cardinal.{u}) = cardinalRatRank G :=
  cast_ratRank_eq_cardinalRatRank G

private lemma subsingleton_rat_tensor_of_forall_isOfFinAddOrder (T : Type*) [AddCommGroup T]
    (hT : ∀ t : T, IsOfFinAddOrder t) : Subsingleton (ℚ ⊗[ℤ] T) :=
  (subsingleton_iff_forall_eq 0).mpr fun x ↦ by
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨n, hn, hnt⟩ := (hT t).exists_nsmul_eq_zero
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hnq]
    rw [hq, TensorProduct.smul_tmul, natCast_zsmul, hnt, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Every finite additive commutative group has cardinal rational rank $0$. -/
@[simp, grind =]
lemma cardinalRatRank_of_finite (T : Type u) [AddCommGroup T] [Finite T] :
    cardinalRatRank T = 0 := by
  have := subsingleton_rat_tensor_of_forall_isOfFinAddOrder T isOfFinAddOrder_of_finite
  exact rank_subsingleton' ℚ (ℚ ⊗[ℤ] T)

private lemma ratRank_eq_zero_of_forall_isOfFinAddOrder (T : Type*) [AddCommGroup T]
    (hT : ∀ t : T, IsOfFinAddOrder t) : ratRank T = 0 := by
  have := subsingleton_rat_tensor_of_forall_isOfFinAddOrder T hT
  exact Module.finrank_zero_of_subsingleton

/-- Every finite additive commutative group has natural-number rational rank $0$. -/
@[simp, grind =]
lemma ratRank_of_finite (T : Type*) [AddCommGroup T] [Finite T] : ratRank T = 0 :=
  ratRank_eq_zero_of_forall_isOfFinAddOrder T isOfFinAddOrder_of_finite

/-- If an additive commutative group $G$ decomposes as
$G \simeq_+ (\mathrm{Fin}\,r \to \mathbb{Z}) \times T$ with $T$ finite, then
$\mathrm{rank}_{\mathbb{Z}}(G) = r$. -/
theorem ratRank_eq_of_addEquiv_pi_int_prod_finite {G T : Type*} [AddCommGroup G]
    [AddCommGroup T] [Finite T] (r : ℕ) (e : G ≃+ (Fin r → ℤ) × T) : ratRank G = r := by
  have := subsingleton_rat_tensor_of_forall_isOfFinAddOrder T isOfFinAddOrder_of_finite
  let : Unique (ℚ ⊗[ℤ] T) := uniqueOfSubsingleton 0
  let e₁ := e.toIntLinearEquiv.baseChange ℤ ℚ G ((Fin r → ℤ) × T)
  let e₂ := TensorProduct.prodRight ℤ ℚ ℚ (Fin r → ℤ) T
  let e₃ : ((ℚ ⊗[ℤ] (Fin r → ℤ)) × (ℚ ⊗[ℤ] T)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] (Fin r → ℤ)) :=
    LinearEquiv.prodUnique
  let e₄ := TensorProduct.piRight ℤ ℚ ℚ (fun _ : Fin r ↦ ℤ)
  let e₅ : (Fin r → ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] (Fin r → ℚ) :=
    LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
  rw [ratRank_def, (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))).finrank_eq,
    Module.finrank_fin_fun]

/-- The free abelian group $\mathrm{Fin}\,r \to \mathbb{Z}$ has rational rank $r$. -/
@[simp]
lemma ratRank_pi_int (r : ℕ) : ratRank (Fin r → ℤ) = r :=
  ratRank_eq_of_addEquiv_pi_int_prod_finite (T := Unit) r AddEquiv.prodUnique.symm

/-- The additive group $\mathbb{Z}$ has rational rank $1$. -/
@[simp]
lemma ratRank_int : ratRank ℤ = 1 := by
  rw [ratRank_congr (AddEquiv.funUnique (Fin 1) ℤ).symm, ratRank_pi_int]

/-- The free abelian group $\mathrm{Fin}\,r \to \mathbb{Z}$ has cardinal rational rank $r$. -/
@[simp]
lemma cardinalRatRank_pi_int (r : ℕ) : cardinalRatRank (Fin r → ℤ) = r := by
  rw [← cast_ratRank_eq_cardinalRatRank_of_fg, ratRank_pi_int]

/-- The additive group $\mathbb{Z}$ has cardinal rational rank $1$. -/
@[simp]
lemma cardinalRatRank_int : cardinalRatRank ℤ = 1 := by
  rw [← cast_ratRank_eq_cardinalRatRank_of_fg, ratRank_int, Nat.cast_one]

/-- Every finitely generated additive commutative group $G$ decomposes as
$(\mathrm{Fin}\,\mathrm{rank}_{\mathbb{Z}}(G) \to \mathbb{Z}) \times T$ for a finite additive
subgroup $T \le G$. -/
theorem exists_addEquiv_pi_int_prod_finite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ T : AddSubgroup G, Finite T ∧ Nonempty (G ≃+ (Fin (ratRank G) → ℤ) × T) := by
  obtain ⟨n, ι, fι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T₀ := ⨁ i : ι, ZMod (p i ^ e i)
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have : Finite T₀ := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let e_pi : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
  let f' : G ≃+ (Fin n → ℤ) × T₀ := f.trans (e_pi.prodCongr (AddEquiv.refl T₀))
  let ιT : T₀ →+ G := f'.symm.toAddMonoidHom.comp (AddMonoidHom.inr (Fin n → ℤ) T₀)
  let T : AddSubgroup G := ιT.range
  let eT : T₀ ≃+ T := AddEquiv.ofBijective ιT.rangeRestrict
    ⟨fun t₁ t₂ h ↦ (f'.symm.injective.comp (Prod.mk_right_injective 0)) (Subtype.ext_iff.mp h),
     ιT.rangeRestrict_surjective⟩
  have hT_fin : Finite T := Finite.of_equiv T₀ eT.toEquiv
  let f'' : G ≃+ (Fin n → ℤ) × T := f'.trans ((AddEquiv.refl _).prodCongr eT)
  have hn : ratRank G = n := ratRank_eq_of_addEquiv_pi_int_prod_finite n f''
  subst hn
  exact ⟨T, hT_fin, ⟨f''⟩⟩

/-- A finitely generated additive commutative group $G$ with $\mathrm{rank}_{\mathbb{Z}}(G) = 0$ is
finite. -/
theorem finite_of_fg_of_ratRank_eq_zero {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (hr : ratRank G = 0) : Finite G := by
  obtain ⟨T, hT_fin, ⟨e⟩⟩ := exists_addEquiv_pi_int_prod_finite G
  rw [hr] at e
  exact Finite.of_equiv _ e.symm.toEquiv

/-- A finitely generated additive commutative group $G$ has rational rank $0$ if and only if it is
finite. -/
lemma ratRank_eq_zero_iff_finite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ratRank G = 0 ↔ Finite G :=
  ⟨finite_of_fg_of_ratRank_eq_zero, fun _ ↦ ratRank_of_finite G⟩

end AddCommGroup

namespace AddCommMonoid

/-- The cardinal torsion-free rank
$\mathrm{rank}(P) := \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Gp}(P))$
of an additive commutative monoid $P$. -/
noncomputable def cardinalGrothendieckRank (P : Type u) [AddCommMonoid P] : Cardinal.{u} :=
  AddCommGroup.cardinalRatRank (Algebra.GrothendieckAddGroup P)

/-- Definitional equation for `cardinalGrothendieckRank`. -/
lemma cardinalGrothendieckRank_def (P : Type u) [AddCommMonoid P] :
    cardinalGrothendieckRank P = AddCommGroup.cardinalRatRank (Algebra.GrothendieckAddGroup P) :=
  rfl

/-- The natural-number torsion-free rank
$\mathrm{rank}(P) := \mathrm{rank}_{\mathbb{Z}}(\mathrm{Gp}(P))$ of an additive commutative monoid
$P$ via its Grothendieck group $\mathrm{Gp}(P)$. This equals the cardinal $\mathbb{Q}$-dimension
`AddCommMonoid.cardinalGrothendieckRank` whenever
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Gp}(P)$ is finite-dimensional over $\mathbb{Q}$ (in
particular for all finitely generated commutative monoids $P$), and equals $0$ when
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Gp}(P)$ is infinite-dimensional. -/
noncomputable def grothendieckRank (P : Type*) [AddCommMonoid P] : ℕ :=
  AddCommGroup.ratRank (Algebra.GrothendieckAddGroup P)

/-- Definitional equation for `grothendieckRank`. -/
lemma grothendieckRank_def (P : Type*) [AddCommMonoid P] :
    grothendieckRank P = AddCommGroup.ratRank (Algebra.GrothendieckAddGroup P) := rfl

/-- The natural-number Grothendieck rank equals `Cardinal.toNat` of the cardinal Grothendieck
rank. -/
lemma grothendieckRank_eq_toNat_cardinalGrothendieckRank (P : Type*) [AddCommMonoid P] :
    grothendieckRank P = Cardinal.toNat (cardinalGrothendieckRank P) := rfl

private noncomputable def grothendieckAddGroupCongr {P Q : Type*} [AddCommMonoid P]
    [AddCommMonoid Q] (e : P ≃+ Q) :
    Algebra.GrothendieckAddGroup P ≃+ Algebra.GrothendieckAddGroup Q where
  toFun := Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp e.toAddMonoidHom)
  invFun := Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom)
  left_inv z := by
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
    simp only [map_sub, Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]
  right_inv z := by
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
    simp only [map_sub, Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply]
  map_add' := map_add _

/-- Additive equivalences preserve the cardinal Grothendieck rank. -/
lemma cardinalGrothendieckRank_congr {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    (e : P ≃+ Q) : cardinalGrothendieckRank P = cardinalGrothendieckRank Q :=
  AddCommGroup.cardinalRatRank_congr (grothendieckAddGroupCongr e)

/-- Additive equivalences preserve the natural-number Grothendieck rank. -/
lemma grothendieckRank_congr {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (e : P ≃+ Q) :
    grothendieckRank P = grothendieckRank Q :=
  AddCommGroup.ratRank_congr (grothendieckAddGroupCongr e)

/-- When an additive commutative monoid $P$ is finitely generated, its natural-number Grothendieck
rank equals the cardinal $\mathbb{Q}$-dimension of
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Gp}(P)$. -/
theorem cast_grothendieckRank_eq_cardinalGrothendieckRank {P : Type u} [AddCommMonoid P]
    (hP : (⊤ : AddSubmonoid P).FG) :
    (grothendieckRank P : Cardinal.{u}) = cardinalGrothendieckRank P := by
  have := Algebra.GrothendieckAddGroup.fg_of_fg hP
  exact AddCommGroup.cast_ratRank_eq_cardinalRatRank_of_fg (Algebra.GrothendieckAddGroup P)

private lemma finite_grothendieckAddGroup_of_finite (P : Type*) [AddCommMonoid P] [Finite P] :
    Finite (Algebra.GrothendieckAddGroup P) := by
  refine Finite.of_surjective
    (fun p : P × P ↦ Algebra.GrothendieckAddGroup.of p.1 - Algebra.GrothendieckAddGroup.of p.2)
    fun x ↦ ?_
  obtain ⟨a, b, hx⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  exact ⟨(a, b), hx.symm⟩

/-- Every finite additive commutative monoid has cardinal Grothendieck rank $0$. -/
@[simp, grind =]
lemma cardinalGrothendieckRank_of_finite (P : Type u) [AddCommMonoid P] [Finite P] :
    cardinalGrothendieckRank P = 0 := by
  have := finite_grothendieckAddGroup_of_finite P
  exact AddCommGroup.cardinalRatRank_of_finite (Algebra.GrothendieckAddGroup P)

/-- Every finite additive commutative monoid has natural-number Grothendieck rank $0$. -/
@[simp, grind =]
lemma grothendieckRank_of_finite (P : Type*) [AddCommMonoid P] [Finite P] :
    grothendieckRank P = 0 := by
  have := finite_grothendieckAddGroup_of_finite P
  exact AddCommGroup.ratRank_of_finite (Algebra.GrothendieckAddGroup P)

/-- The additive monoid $\mathbb{N}$ has Grothendieck rank $1$. -/
@[simp]
lemma grothendieckRank_nat : grothendieckRank ℕ = 1 := by
  let φ : Algebra.GrothendieckAddGroup ℕ →+ ℤ :=
    Algebra.GrothendieckAddGroup.lift (Nat.castAddMonoidHom ℤ)
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
      simp only [φ, map_sub, Algebra.GrothendieckAddGroup.lift_apply_of,
        Nat.coe_castAddMonoidHom, sub_eq_zero, Nat.cast_inj] at hx
      rw [hx, sub_self]
    · rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact ⟨Algebra.GrothendieckAddGroup.of n,
          Algebra.GrothendieckAddGroup.lift_apply_of _ n⟩
      · exact ⟨-Algebra.GrothendieckAddGroup.of n, by
          rw [map_neg, Algebra.GrothendieckAddGroup.lift_apply_of]; rfl⟩
  rw [grothendieckRank_def, AddCommGroup.ratRank_congr (AddEquiv.ofBijective φ hbij),
    AddCommGroup.ratRank_int]

/-- The additive monoid $\mathbb{N}$ has cardinal Grothendieck rank $1$. -/
@[simp]
lemma cardinalGrothendieckRank_nat : cardinalGrothendieckRank ℕ = 1 := by
  have hfg : (⊤ : AddSubmonoid ℕ).FG := AddSubmonoid.isAddFG_iff.mpr
    ⟨{1}, eq_top_iff.mpr fun n _ ↦ by simp [Finset.coe_singleton]⟩
  rw [← cast_grothendieckRank_eq_cardinalGrothendieckRank hfg, grothendieckRank_nat, Nat.cast_one]

/-- If $\mathrm{Gp}(P) \simeq_+ (\mathrm{Fin}\,r \to \mathbb{Z}) \times T$ with $T$ finite, then
$\mathrm{rank}(P) = r$. -/
theorem grothendieckRank_eq_of_addEquiv_pi_int_prod_finite {P T : Type*} [AddCommMonoid P]
    [AddCommGroup T] [Finite T] (r : ℕ) (e : Algebra.GrothendieckAddGroup P ≃+ (Fin r → ℤ) × T) :
    grothendieckRank P = r := AddCommGroup.ratRank_eq_of_addEquiv_pi_int_prod_finite r e

end AddCommMonoid

namespace Algebra.GrothendieckAddGroup

variable {P : Type*} [AddCommMonoid P]

/-- When an additive commutative monoid $P$ is finitely generated, its Grothendieck group
$\mathrm{Gp}(P)$ decomposes as $(\mathrm{Fin}\,\mathrm{rank}(P) \to \mathbb{Z}) \times T$ for a
finite additive subgroup $T \le \mathrm{Gp}(P)$. -/
theorem exists_addEquiv_pi_int_prod_finite (hP : (⊤ : AddSubmonoid P).FG) :
    ∃ T : AddSubgroup (GrothendieckAddGroup P), Finite T ∧
      Nonempty (GrothendieckAddGroup P ≃+ (Fin (AddCommMonoid.grothendieckRank P) → ℤ) × T) := by
  have := fg_of_fg hP
  rw [AddCommMonoid.grothendieckRank_def]
  exact AddCommGroup.exists_addEquiv_pi_int_prod_finite (GrothendieckAddGroup P)

/-- When a finitely generated additive commutative monoid $P$ has $\mathrm{rank}(P) = 0$, its
Grothendieck group $\mathrm{Gp}(P)$ is finite. -/
theorem finite_of_fg_of_grothendieckRank_eq_zero (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) : Finite (GrothendieckAddGroup P) := by
  have := fg_of_fg hP
  rw [AddCommMonoid.grothendieckRank_def] at hr
  exact AddCommGroup.finite_of_fg_of_ratRank_eq_zero hr

end Algebra.GrothendieckAddGroup

end RationalRank

section RankZeroRigidity

namespace AddSubmonoid

variable {G : Type*} [AddGroup G] [Finite G]

/-- Every additive submonoid $S$ of a finite additive group $G$ is closed under negation:
for all $x \in S$, $-x \in S$. -/
theorem neg_mem_of_finite (S : AddSubmonoid G) {x : G} (hx : x ∈ S) : -x ∈ S := by
  obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_of_finite x).exists_nsmul_eq_zero
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  have hm : m • x + x = 0 := by rwa [succ_nsmul] at hnx
  exact (eq_neg_of_add_eq_zero_left hm).symm ▸ S.nsmul_mem hx m

/-- An additive submonoid $S$ of a finite additive group $G$ promoted to an additive subgroup of
$G$ with the same underlying carrier. -/
def toAddSubgroupOfFinite (S : AddSubmonoid G) : AddSubgroup G where
  __ := S
  neg_mem' hx := neg_mem_of_finite S hx

/-- Definitional equation for `toAddSubgroupOfFinite`. -/
lemma toAddSubgroupOfFinite_def (S : AddSubmonoid G) :
    toAddSubgroupOfFinite S = { S with neg_mem' := fun hx ↦ neg_mem_of_finite S hx } := rfl

/-- Membership in `toAddSubgroupOfFinite S` coincides with membership in `S`. -/
@[simp, grind =]
lemma mem_toAddSubgroupOfFinite (S : AddSubmonoid G) {x : G} :
    x ∈ toAddSubgroupOfFinite S ↔ x ∈ S := Iff.rfl

/-- The underlying set of `toAddSubgroupOfFinite S` coincides with that of `S`. -/
@[simp, grind =]
lemma coe_toAddSubgroupOfFinite (S : AddSubmonoid G) :
    (toAddSubgroupOfFinite S : Set G) = (S : Set G) := rfl

/-- If an additive submonoid $S$ of a finite additive group $G$ generates $G$ as an additive
subgroup, then $S = \top$. -/
theorem eq_top_of_finite_of_closure_eq_top (S : AddSubmonoid G)
    (hS : AddSubgroup.closure (S : Set G) = ⊤) : S = ⊤ := by
  have hle : (⊤ : AddSubgroup G) ≤ toAddSubgroupOfFinite S := by
    rw [← hS, AddSubgroup.closure_le]; exact le_rfl
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ hle trivial⟩

end AddSubmonoid

namespace Algebra.GrothendieckAddGroup

variable {P : Type*} [AddCommMonoid P]

private lemma of_surjective_of_finite [Finite (GrothendieckAddGroup P)] :
    Function.Surjective (of (M := P)) := by
  rw [← AddMonoidHom.mrange_eq_top]
  apply AddSubmonoid.eq_top_of_finite_of_closure_eq_top
  rw [AddMonoidHom.coe_mrange, closure_range_of]

private lemma of_surjective_of_fg_of_grothendieckRank_eq_zero (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) : Function.Surjective (of (M := P)) := by
  have := finite_of_fg_of_grothendieckRank_eq_zero hP hr
  exact of_surjective_of_finite

/-- If $P$ is a finitely generated cancellative commutative monoid with $\mathrm{rank}(P) = 0$,
then the canonical map $\iota : P \to+ \mathrm{Gp}(P)$ is bijective. -/
theorem of_bijective_of_fg_of_grothendieckRank_eq_zero [IsCancelAdd P]
    (hP : (⊤ : AddSubmonoid P).FG) (hr : AddCommMonoid.grothendieckRank P = 0) :
    Function.Bijective (of (M := P)) :=
  ⟨of_injective, of_surjective_of_fg_of_grothendieckRank_eq_zero hP hr⟩

/-- The canonical additive equivalence $P \simeq_+ \mathrm{Gp}(P)$ for a finitely generated
cancellative commutative monoid $P$ of rank $0$. -/
noncomputable def ofAddEquivOfRankZero [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) : P ≃+ GrothendieckAddGroup P :=
  AddEquiv.ofBijective (of (M := P)) (of_bijective_of_fg_of_grothendieckRank_eq_zero hP hr)

/-- Definitional equation for `ofAddEquivOfRankZero`. -/
lemma ofAddEquivOfRankZero_def [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) : ofAddEquivOfRankZero hP hr =
      AddEquiv.ofBijective (of (M := P)) (of_bijective_of_fg_of_grothendieckRank_eq_zero hP hr) :=
  rfl

/-- Forward application of `ofAddEquivOfRankZero` equals the canonical inclusion
$\iota : P \to+ \mathrm{Gp}(P)$. -/
@[simp, grind =]
lemma ofAddEquivOfRankZero_apply [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) (p : P) :
    ofAddEquivOfRankZero hP hr p = of p := rfl

/-- Applying $\iota$ to the inverse image under `ofAddEquivOfRankZero` recovers $x$. -/
lemma of_ofAddEquivOfRankZero_symm_apply [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) (x : GrothendieckAddGroup P) :
    of ((ofAddEquivOfRankZero hP hr).symm x) = x :=
  (ofAddEquivOfRankZero hP hr).apply_symm_apply x

/-- Applying `AddLocalization.addMonoidOf ⊤` to the inverse image under `ofAddEquivOfRankZero`
recovers $x$. -/
@[simp, grind =]
lemma addMonoidOf_ofAddEquivOfRankZero_symm_apply [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) (x : GrothendieckAddGroup P) :
    AddLocalization.addMonoidOf (⊤ : AddSubmonoid P) ((ofAddEquivOfRankZero hP hr).symm x) = x :=
  of_ofAddEquivOfRankZero_symm_apply hP hr x

/-- The inverse of `ofAddEquivOfRankZero` sends $\iota(p)$ back to $p$. -/
lemma ofAddEquivOfRankZero_symm_of [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) (p : P) :
    (ofAddEquivOfRankZero hP hr).symm (of p) = p :=
  (ofAddEquivOfRankZero hP hr).symm_apply_apply p

/-- The inverse of `ofAddEquivOfRankZero` sends `AddLocalization.addMonoidOf ⊤ p` back to $p$. -/
@[simp, grind =]
lemma ofAddEquivOfRankZero_symm_addMonoidOf [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG)
    (hr : AddCommMonoid.grothendieckRank P = 0) (p : P) :
    (ofAddEquivOfRankZero hP hr).symm (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P) p) = p :=
  ofAddEquivOfRankZero_symm_of hP hr p

end Algebra.GrothendieckAddGroup

namespace AddCommMonoid

variable {P : Type*} [AddCommMonoid P] [IsCancelAdd P]

/-- Every finitely generated cancellative commutative monoid $P$ with $\mathrm{rank}(P) = 0$ is
finite. -/
theorem finite_of_fg_of_grothendieckRank_eq_zero (hP : (⊤ : AddSubmonoid P).FG)
    (hr : grothendieckRank P = 0) : Finite P :=
  have := Algebra.GrothendieckAddGroup.finite_of_fg_of_grothendieckRank_eq_zero hP hr
  Finite.of_equiv _ (Algebra.GrothendieckAddGroup.ofAddEquivOfRankZero hP hr).symm.toEquiv

private lemma exists_add_eq_zero_of_fg_of_grothendieckRank_eq_zero (hP : (⊤ : AddSubmonoid P).FG)
    (hr : grothendieckRank P = 0) (p : P) : ∃ q : P, p + q = 0 ∧ q + p = 0 := by
  let e := Algebra.GrothendieckAddGroup.ofAddEquivOfRankZero hP hr
  refine ⟨e.symm (-e p), e.injective ?_, e.injective ?_⟩
  · rw [map_add, e.apply_symm_apply, add_neg_cancel, map_zero]
  · rw [map_add, e.apply_symm_apply, neg_add_cancel, map_zero]

/-- In a finitely generated cancellative commutative monoid $P$ with $\mathrm{rank}(P) = 0$, every
left translation map $x \mapsto p + x$ on $P$ is bijective. -/
theorem bijective_add_left_of_fg_of_grothendieckRank_eq_zero (hP : (⊤ : AddSubmonoid P).FG)
    (hr : grothendieckRank P = 0) (p : P) : Function.Bijective (fun x : P ↦ p + x) := by
  obtain ⟨q, hpq, hqp⟩ := exists_add_eq_zero_of_fg_of_grothendieckRank_eq_zero hP hr p
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ q + x, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; rw [← add_assoc, hqp, zero_add]
  · dsimp only; rw [← add_assoc, hpq, zero_add]

/-- When a finitely generated cancellative commutative monoid $P$ with $\mathrm{rank}(P) = 0$ acts
additively on a type $X$, every action map $x \mapsto p +ᵥ x$ is a bijection. -/
theorem bijective_vadd_of_fg_of_grothendieckRank_eq_zero {X : Type*} [AddAction P X]
    (hP : (⊤ : AddSubmonoid P).FG) (hr : grothendieckRank P = 0) (p : P) :
    Function.Bijective (fun x : X ↦ p +ᵥ x) := by
  obtain ⟨q, hpq, hqp⟩ := exists_add_eq_zero_of_fg_of_grothendieckRank_eq_zero hP hr p
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ q +ᵥ x, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; rw [vadd_vadd, hqp, zero_vadd]
  · dsimp only; rw [vadd_vadd, hpq, zero_vadd]

end AddCommMonoid

end RankZeroRigidity

section CofinalFreeBasis

namespace AddCommMonoid

variable {P : Type*} [AddCommMonoid P]

private lemma exists_basis_of_rat_span_eq_top {α : Type*} (r : ℕ) (φ : α → (Fin r → ℚ))
    (hspan : Submodule.span ℚ (Set.range φ) = ⊤) :
    ∃ q : Fin r → α,
      LinearIndependent ℚ (φ ∘ q) ∧ Submodule.span ℚ (Set.range (φ ∘ q)) = ⊤ := by
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' (K := ℚ) φ
  rw [hspan] at hsp
  let b : Module.Basis κ ℚ (Fin r → ℚ) := Module.Basis.mk hli hsp.ge
  have : Finite κ := Module.Finite.finite_basis b
  cases nonempty_fintype κ
  have hcard : Fintype.card κ = r :=
    (Module.finrank_fin_fun (R := ℚ) (n := r)).symm.trans (Module.finrank_eq_card_basis b) |>.symm
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← Function.comp_assoc, Set.range_comp (φ ∘ a) e, Equiv.range_eq_univ, Set.image_univ, hsp]

private lemma exists_pos_nsmul_mem_closure_of_rat_span_eq_top {r : ℕ} (v : Fin r → (Fin r → ℤ))
    (hspan : Submodule.span ℚ (Set.range (fun i j ↦ (v i j : ℚ))) = ⊤) :
    ∃ D : ℕ, 0 < D ∧ ∀ y : Fin r → ℤ, D • y ∈ AddSubgroup.closure (Set.range v) := by
  have hj : ∀ j : Fin r,
      ∃ c : Fin r → ℚ, ∑ i, c i • (fun k ↦ (v i k : ℚ)) = Pi.single j 1 := fun j ↦ by
    rw [← Submodule.mem_span_range_iff_exists_fun, hspan]; exact Submodule.mem_top
  choose c hc using hj
  let d : Fin r → ℕ := fun j ↦ ∏ i : Fin r, (c j i).den
  let D : ℕ := ∏ j : Fin r, d j
  refine ⟨D, Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ (c j i).den_pos, fun y ↦ ?_⟩
  have hsingle : ∀ j : Fin r, D • (Pi.single j (1 : ℤ)) ∈ AddSubgroup.closure (Set.range v) := by
    intro j
    have hdvd : ∀ i : Fin r, (c j i).den ∣ D := fun i ↦
      dvd_trans (Finset.dvd_prod_of_mem (fun k ↦ (c j k).den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem d (Finset.mem_univ j))
    choose m hm using hdvd
    let z : Fin r → ℤ := fun i ↦ (c j i).num * (m i : ℤ)
    have hz : D • (Pi.single j (1 : ℤ)) = ∑ i : Fin r, z i • v i := by
      ext k
      apply (Int.cast_injective (α := ℚ))
      have hck : ∀ i : Fin r, (z i : ℚ) = (D : ℚ) * c j i := fun i ↦ by
        simp only [z, Int.cast_mul, Int.cast_natCast, hm i, Nat.cast_mul]
        rw [mul_comm ((c j i).den : ℚ) (m i : ℚ), mul_assoc,
          mul_comm ((c j i).den : ℚ) (c j i), Rat.mul_den_eq_num, mul_comm]
      have heval := congr_fun (hc j) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast] at heval ⊢
      have hpi : (((Pi.single j (1 : ℤ) : Fin r → ℤ) k : ℤ) : ℚ) =
          (Pi.single j (1 : ℚ) : Fin r → ℚ) k := by by_cases hkj : k = j <;> simp [hkj]
      rw [hpi, ← heval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hck i, mul_assoc]
    exact hz ▸ AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have hy : D • y = ∑ j : Fin r, y j • (D • Pi.single j (1 : ℤ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [smul_eq_mul, nsmul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  exact hy ▸ AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.zsmul_mem _ (hsingle j) _

private lemma linearIndependent_int_of_rat {r : ℕ} (v : Fin r → (Fin r → ℤ))
    (hli : LinearIndependent ℚ (fun i j ↦ (v i j : ℚ))) : LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  refine (Int.cast_injective (α := ℚ)) <| Int.cast_zero (R := ℚ) ▸ hli (fun j ↦ (g j : ℚ)) ?_ i
  ext k
  have hk := congr_fun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
  exact_mod_cast hk

private lemma finiteIndex_of_fg_of_exists_pos_nsmul_mem {K : Type*} [AddCommGroup K]
    [AddGroup.FG K] (L : AddSubgroup K) (h : ∃ m : ℕ, 0 < m ∧ ∀ x : K, m • x ∈ L) :
    L.FiniteIndex := by
  obtain ⟨m, hm, hmL⟩ := h
  have : AddGroup.FG (K ⧸ L) := AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective L)
  have htor : ∀ y : K ⧸ L, IsOfFinAddOrder y := fun y ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L y
    have hmy : m • QuotientAddGroup.mk' L x = 0 := by
      rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hmL x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, hmy⟩
  have : Finite (K ⧸ L) := AddCommGroup.finite_of_fg_of_ratRank_eq_zero
    (AddCommGroup.ratRank_eq_zero_of_forall_isOfFinAddOrder (K ⧸ L) htor)
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- An element $x \in P$ lies in the submonoid generated by the range of a finite family
$q : \iota \to P$ if and only if $x = \sum_i a_i \cdot q_i$ for some $a : \iota \to \mathbb{N}$. -/
lemma mem_closure_range_iff_exists_sum_nsmul {ι : Type*} [Fintype ι] (q : ι → P) (x : P) :
    x ∈ AddSubmonoid.closure (Set.range q) ↔ ∃ a : ι → ℕ, ∑ i, a i • q i = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      classical
      exact ⟨Pi.single i 1, by rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [*])]; simp⟩
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, rfl⟩; rcases ih₂ with ⟨a₂, rfl⟩
      exact ⟨a₁ + a₂, by simp [add_nsmul, Finset.sum_add_distrib]⟩
  · rintro ⟨a, rfl⟩
    exact AddSubmonoid.sum_mem _ fun i _ ↦
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (a i)

private lemma mem_closure_range_iff_exists_sum_zsmul {G : Type*} [AddCommGroup G]
    {ι : Type*} [Fintype ι] (v : ι → G) (x : G) :
    x ∈ AddSubgroup.closure (Set.range v) ↔ ∃ z : ι → ℤ, ∑ i, z i • v i = x := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, ← SetLike.mem_coe, Submodule.coe_toAddSubgroup,
    SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]

/-- If the Grothendieck images $\iota(q_i)$ of a finite family $q : \iota \to P$ in an additive
commutative monoid $P$ are $\mathbb{Z}$-linearly independent, then nonnegative integer combinations
of $q$ have unique coefficients: $\sum_i a_i \cdot q_i = \sum_i b_i \cdot q_i \implies a = b$. -/
theorem sum_nsmul_inj_of_linearIndependent_grothendieck {ι : Type*} [Fintype ι] {q : ι → P}
    (hli : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))
    {a b : ι → ℕ} (hab : ∑ i, a i • q i = ∑ i, b i • q i) : a = b := by
  have hof : ∑ i : ι, (a i : ℤ) • Algebra.GrothendieckAddGroup.of (q i) =
      ∑ i : ι, (b i : ℤ) • Algebra.GrothendieckAddGroup.of (q i) := by
    simp only [natCast_zsmul, ← map_nsmul, ← map_sum, hab]
  have hsub : ∑ i : ι, ((a i : ℤ) - (b i : ℤ)) • Algebra.GrothendieckAddGroup.of (q i) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ sub_zsmul _ _ _, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, hof, add_neg_cancel]
  have heq := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ (a i : ℤ) - (b i : ℤ)) hsub
  exact funext fun i ↦ Int.ofNat.inj (sub_eq_zero.mp (heq i))

/-- When the Grothendieck images $\iota(q_i)$ of a finite family $q : \iota \to P$ in an additive
commutative monoid $P$ are $\mathbb{Z}$-linearly independent, the submonoid generated by the range
of $q$ is canonically isomorphic to the free commutative monoid $\iota \to \mathbb{N}$ via
$a \mapsto \sum_i a_i \cdot q_i$. -/
noncomputable def freeSubmonoidEquivOfLinearIndependent {ι : Type*} [Fintype ι] {q : ι → P}
    (hli : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i))) :
    (ι → ℕ) ≃+ AddSubmonoid.closure (Set.range q) :=
  AddEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨∑ i, a i • q i, (mem_closure_range_iff_exists_sum_nsmul q _).mpr ⟨a, rfl⟩⟩
       map_zero' := by ext; simp
       map_add' := fun a b ↦ by ext; simp [add_nsmul, Finset.sum_add_distrib] } :
      (ι → ℕ) →+ AddSubmonoid.closure (Set.range q))
    ⟨fun a b hab ↦ sum_nsmul_inj_of_linearIndependent_grothendieck hli (Subtype.ext_iff.mp hab),
      fun ⟨x, hx⟩ ↦ let ⟨a, ha⟩ := (mem_closure_range_iff_exists_sum_nsmul q x).mp hx
        ⟨a, Subtype.ext ha⟩⟩

/-- Definitional equation for `freeSubmonoidEquivOfLinearIndependent`. -/
lemma freeSubmonoidEquivOfLinearIndependent_def {ι : Type*} [Fintype ι] {q : ι → P}
    (hli : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i))) :
    freeSubmonoidEquivOfLinearIndependent hli =
      AddEquiv.ofBijective
        ({ toFun := fun a ↦
             ⟨∑ i, a i • q i, (mem_closure_range_iff_exists_sum_nsmul q _).mpr ⟨a, rfl⟩⟩
           map_zero' := by ext; simp
           map_add' := fun a b ↦ by ext; simp [add_nsmul, Finset.sum_add_distrib] } :
          (ι → ℕ) →+ AddSubmonoid.closure (Set.range q))
        ⟨fun a b hab ↦
            sum_nsmul_inj_of_linearIndependent_grothendieck hli (Subtype.ext_iff.mp hab),
          fun ⟨x, hx⟩ ↦ let ⟨a, ha⟩ := (mem_closure_range_iff_exists_sum_nsmul q x).mp hx
            ⟨a, Subtype.ext ha⟩⟩ := rfl

/-- The underlying value of `freeSubmonoidEquivOfLinearIndependent hli a` in $P$ is
$\sum_i a_i \cdot q_i$. -/
@[simp, grind =]
lemma coe_freeSubmonoidEquivOfLinearIndependent_apply {ι : Type*} [Fintype ι] {q : ι → P}
    (hli : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i))) (a : ι → ℕ) :
    (freeSubmonoidEquivOfLinearIndependent hli a : P) = ∑ i, a i • q i := rfl

/-- Summing `q` weighted by the inverse coordinates of `freeSubmonoidEquivOfLinearIndependent`
recovers the underlying element of $P$. -/
@[simp]
lemma sum_freeSubmonoidEquivOfLinearIndependent_symm_apply {ι : Type*} [Fintype ι] {q : ι → P}
    (hli : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))
    (x : AddSubmonoid.closure (Set.range q)) :
    ∑ i, (freeSubmonoidEquivOfLinearIndependent hli).symm x i • q i = (x : P) := by
  rw [← coe_freeSubmonoidEquivOfLinearIndependent_apply hli, AddEquiv.apply_symm_apply]

private lemma exists_add_mem_closure_of_coset [IsCancelAdd P] {ι : Type*} [Finite ι] (q : ι → P)
    [hL : (AddSubgroup.closure
      (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))).FiniteIndex] (A : Finset P)
    (hcoset : ∀ a ∈ A, ∀ b ∈ A,
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
        AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))) :
    ∃ c : P, ∀ a ∈ A, a + c ∈ AddSubmonoid.closure (Set.range q) := by
  cases nonempty_fintype ι
  let L := AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  · let π : Algebra.GrothendieckAddGroup P →+ Algebra.GrothendieckAddGroup P ⧸ L :=
      QuotientAddGroup.mk' L
    let ψ : P →+ Algebra.GrothendieckAddGroup P ⧸ L := π.comp Algebra.GrothendieckAddGroup.of
    have hψ_surj : Function.Surjective ψ := by
      rw [← AddMonoidHom.mrange_eq_top]
      refine AddSubmonoid.eq_top_of_finite_of_closure_eq_top _ (eq_top_iff.mpr fun y _ ↦ ?_)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L y
      obtain ⟨u, v, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
      rw [map_sub]
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨u, rfl⟩)
        (AddSubgroup.subset_closure ⟨v, rfl⟩)
    obtain ⟨c₀, hc₀⟩ := hψ_surj (-ψ a₀)
    have ha₀c₀ : Algebra.GrothendieckAddGroup.of (a₀ + c₀) ∈ L := by
      rw [← QuotientAddGroup.eq_zero_iff]
      exact (map_add ψ a₀ c₀).trans (hc₀ ▸ add_neg_cancel (ψ a₀))
    have hac₀ : ∀ a : A, ∃ z : ι → ℤ,
        ∑ i, z i • Algebra.GrothendieckAddGroup.of (q i) =
          Algebra.GrothendieckAddGroup.of (a.val + c₀) := by
      rintro ⟨a, ha⟩
      rw [← mem_closure_range_iff_exists_sum_zsmul]
      have h1 : Algebra.GrothendieckAddGroup.of (a + c₀) =
          (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of a₀) +
            Algebra.GrothendieckAddGroup.of (a₀ + c₀) := by simp only [map_add]; abel
      exact h1 ▸ L.add_mem (hcoset a ha a₀ ha₀) ha₀c₀
    choose z hz using hac₀
    let N : ℕ := A.attach.sup fun a ↦ Finset.univ.sup fun i ↦ (-z a i).toNat
    let c : P := c₀ + ∑ i : ι, N • q i
    refine ⟨c, fun a ha ↦ ?_⟩
    rw [mem_closure_range_iff_exists_sum_nsmul]
    refine ⟨fun i ↦ (z ⟨a, ha⟩ i + (N : ℤ)).toNat, ?_⟩
    apply Algebra.GrothendieckAddGroup.of_injective
    have hnonneg : ∀ i : ι, 0 ≤ z ⟨a, ha⟩ i + (N : ℤ) := fun i ↦ by
      have hle : (-z ⟨a, ha⟩ i).toNat ≤ N := le_trans
        (Finset.le_sup (f := fun j ↦ (-z ⟨a, ha⟩ j).toNat) (Finset.mem_univ i))
        (Finset.le_sup (f := fun b : {x // x ∈ A} ↦ Finset.univ.sup fun j ↦ (-z b j).toNat)
          (Finset.mem_attach A ⟨a, ha⟩))
      omega
    calc Algebra.GrothendieckAddGroup.of (∑ i : ι, (z ⟨a, ha⟩ i + (N : ℤ)).toNat • q i)
      _ = ∑ i : ι, ((z ⟨a, ha⟩ i + (N : ℤ)).toNat : ℤ) •
            Algebra.GrothendieckAddGroup.of (q i) := by
        simp only [natCast_zsmul, map_sum, map_nsmul]
      _ = ∑ i : ι, (z ⟨a, ha⟩ i + (N : ℤ)) • Algebra.GrothendieckAddGroup.of (q i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Int.toNat_of_nonneg (hnonneg i)]
      _ = (∑ i : ι, z ⟨a, ha⟩ i • Algebra.GrothendieckAddGroup.of (q i)) +
            ∑ i : ι, (N : ℤ) • Algebra.GrothendieckAddGroup.of (q i) := by
        simp only [add_zsmul, Finset.sum_add_distrib]
      _ = Algebra.GrothendieckAddGroup.of (a + c) := by
        rw [hz ⟨a, ha⟩]
        simp only [c, natCast_zsmul, ← map_nsmul, ← map_sum, ← map_add, add_assoc]

/-- An indexed family $q : \iota \to P$ in an additive commutative monoid $P$ is a cofinal free
basis if its images $\iota(q_i) \in \mathrm{Gp}(P)$ are $\mathbb{Z}$-linearly independent and
generate a finite-index subgroup $L \le \mathrm{Gp}(P)$, and the submonoid
$Q = \langle \mathrm{range}(q) \rangle_{\mathbb{N}} \le P$ absorbs every finite subset
$A \subseteq P$ contained in a single coset of $L$ via translation by an element $c \in P$. -/
def IsCofinalFreeBasis {ι : Type*} (q : ι → P) : Prop :=
  LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)) ∧
    (AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))).FiniteIndex ∧
    ∀ A : Finset P, (∀ a ∈ A, ∀ b ∈ A,
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
        AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))) →
      ∃ c : P, ∀ a ∈ A, a + c ∈ AddSubmonoid.closure (Set.range q)

/-- Definitional equation for `IsCofinalFreeBasis`. -/
lemma isCofinalFreeBasis_def {ι : Type*} (q : ι → P) :
    IsCofinalFreeBasis q = (LinearIndependent ℤ (Algebra.GrothendieckAddGroup.of ∘ q) ∧
      (AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))).FiniteIndex ∧
      ∀ A : Finset P, (∀ a ∈ A, ∀ b ∈ A,
        Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
          AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))) →
        ∃ c : P, ∀ a ∈ A, a + c ∈ AddSubmonoid.closure (Set.range q)) := rfl

/-- Unfolding characterization of `IsCofinalFreeBasis`. -/
@[simp, grind =]
lemma isCofinalFreeBasis_iff {ι : Type*} (q : ι → P) :
    IsCofinalFreeBasis q ↔ LinearIndependent ℤ (Algebra.GrothendieckAddGroup.of ∘ q) ∧
      (AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))).FiniteIndex ∧
      ∀ A : Finset P, (∀ a ∈ A, ∀ b ∈ A,
        Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
          AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))) →
        ∃ c : P, ∀ a ∈ A, a + c ∈ AddSubmonoid.closure (Set.range q) := Iff.rfl

namespace IsCofinalFreeBasis

variable {ι : Type*} {q : ι → P}

/-- The Grothendieck images $\iota(q_i) \in \mathrm{Gp}(P)$ of a cofinal free basis
$q : \iota \to P$ are $\mathbb{Z}$-linearly independent. -/
theorem linearIndependent (hq : IsCofinalFreeBasis q) :
    LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)) := hq.1

/-- The subgroup $L = \langle \{\iota(q_i)\} \rangle_{\mathbb{Z}} \le \mathrm{Gp}(P)$ generated by
the Grothendieck images of a cofinal free basis $q : \iota \to P$ has finite index. -/
theorem finiteIndex (hq : IsCofinalFreeBasis q) :
    (AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))).FiniteIndex := hq.2.1

/-- For a cofinal free basis $q : \iota \to P$, the subgroup
$L = \langle \{\iota(q_i)\} \rangle_{\mathbb{Z}} \le \mathrm{Gp}(P)$ has nonzero index. -/
theorem index_ne_zero (hq : IsCofinalFreeBasis q) :
    (AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q))).index ≠ 0 :=
  have := hq.finiteIndex; AddSubgroup.index_ne_zero_of_finite

/-- For any finite subset $A \subseteq P$ lying in a single coset of the subgroup
$L = \langle \{\iota(q_i)\} \rangle_{\mathbb{Z}} \le \mathrm{Gp}(P)$ associated to a cofinal free
basis $q : \iota \to P$, there exists $c \in P$ translating $A$ into the submonoid
$\langle \mathrm{range}(q) \rangle_{\mathbb{N}} \le P$. -/
theorem exists_add_mem_closure (hq : IsCofinalFreeBasis q) (A : Finset P)
    (hcoset : ∀ a ∈ A, ∀ b ∈ A,
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
        AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))) :
    ∃ c : P, ∀ a ∈ A, a + c ∈ AddSubmonoid.closure (Set.range q) :=
  hq.2.2 A hcoset

/-- Nonnegative integer combinations of a finite cofinal free basis $q : \iota \to P$ have unique
coefficients. -/
theorem sum_nsmul_inj [Fintype ι] (hq : IsCofinalFreeBasis q) {a b : ι → ℕ}
    (hab : ∑ i, a i • q i = ∑ i, b i • q i) : a = b :=
  sum_nsmul_inj_of_linearIndependent_grothendieck hq.linearIndependent hab

/-- The canonical additive equivalence
$(\iota \to \mathbb{N}) \simeq_+ \langle \mathrm{range}(q) \rangle_{\mathbb{N}}$ induced by a
finite cofinal free basis $q : \iota \to P$. -/
noncomputable def freeSubmonoidEquiv [Fintype ι] (hq : IsCofinalFreeBasis q) :
    (ι → ℕ) ≃+ AddSubmonoid.closure (Set.range q) :=
  freeSubmonoidEquivOfLinearIndependent hq.linearIndependent

/-- Definitional equation for `IsCofinalFreeBasis.freeSubmonoidEquiv`. -/
lemma freeSubmonoidEquiv_def [Fintype ι] (hq : IsCofinalFreeBasis q) :
    hq.freeSubmonoidEquiv = freeSubmonoidEquivOfLinearIndependent hq.linearIndependent := rfl

/-- The underlying value of `hq.freeSubmonoidEquiv a` in $P$ is $\sum_i a_i \cdot q_i$. -/
@[simp, grind =]
lemma coe_freeSubmonoidEquiv_apply [Fintype ι] (hq : IsCofinalFreeBasis q) (a : ι → ℕ) :
    (hq.freeSubmonoidEquiv a : P) = ∑ i, a i • q i := rfl

/-- Summing `q` weighted by the inverse coordinates of `hq.freeSubmonoidEquiv` recovers the
underlying element of $P$. -/
@[simp]
lemma sum_freeSubmonoidEquiv_symm_apply [Fintype ι] (hq : IsCofinalFreeBasis q)
    (x : AddSubmonoid.closure (Set.range q)) :
    ∑ i, hq.freeSubmonoidEquiv.symm x i • q i = (x : P) :=
  sum_freeSubmonoidEquivOfLinearIndependent_symm_apply hq.linearIndependent x

end IsCofinalFreeBasis

/-- For any finitely generated cancellative commutative monoid $P$ of rank $r = \mathrm{rank}(P)$,
there exists a family $q : \mathrm{Fin}\,r \to P$ forming a cofinal free basis of $P$. -/
theorem exists_isCofinalFreeBasis [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG) :
    ∃ q : Fin (grothendieckRank P) → P, IsCofinalFreeBasis q := by
  have := Algebra.GrothendieckAddGroup.fg_of_fg hP
  obtain ⟨T, hT_fin, ⟨e⟩⟩ :=
    Algebra.GrothendieckAddGroup.exists_addEquiv_pi_int_prod_finite hP
  let r := grothendieckRank P
  let π : Algebra.GrothendieckAddGroup P →+ (Fin r → ℤ) :=
    (AddMonoidHom.fst (Fin r → ℤ) T).comp e.toAddMonoidHom
  let v₀ : P → (Fin r → ℤ) := fun p ↦ π (Algebra.GrothendieckAddGroup.of p)
  let φ : P → (Fin r → ℚ) := fun p j ↦ (v₀ p j : ℚ)
  have hspan : Submodule.span ℚ (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = ∑ j : Fin r, y j • Pi.single j (1 : ℚ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hy]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (y j) ?_
    obtain ⟨a, b, hab⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of (e.symm (Pi.single j 1, 0))
    have hπ : v₀ a - v₀ b = Pi.single j 1 := by
      dsimp only [v₀, π]
      rw [← map_sub, ← hab]
      exact congr_arg Prod.fst (e.apply_symm_apply (Pi.single j 1, 0))
    have hφ : φ a - φ b = Pi.single j (1 : ℚ) := by
      ext k
      have hk := congr_fun hπ k
      simp only [Pi.sub_apply, φ] at hk ⊢
      rw [← Int.cast_sub, hk]
      by_cases hkj : k = j <;> simp [hkj]
    exact hφ ▸ Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self a))
      (Submodule.subset_span (Set.mem_range_self b))
  obtain ⟨q, hli_rat, hspan_q⟩ := exists_basis_of_rat_span_eq_top r φ hspan
  have hli_v : LinearIndependent ℤ (fun i ↦ v₀ (q i)) :=
    linearIndependent_int_of_rat (fun i ↦ v₀ (q i)) hli_rat
  have hli_of : LinearIndependent ℤ (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)) := by
    rw [Fintype.linearIndependent_iff] at hli_v ⊢
    exact fun g hg ↦ hli_v g (by simpa [v₀, map_sum, map_zsmul] using congr_arg π hg)
  obtain ⟨D_int, hD_pos, hD_mem⟩ :=
    exists_pos_nsmul_mem_closure_of_rat_span_eq_top (fun i ↦ v₀ (q i)) hspan_q
  let L := AddSubgroup.closure (Set.range (fun i ↦ Algebra.GrothendieckAddGroup.of (q i)))
  have hL_fin : L.FiniteIndex := by
    cases nonempty_fintype T
    let M := Fintype.card T
    refine finiteIndex_of_fg_of_exists_pos_nsmul_mem L
      ⟨M * D_int, mul_pos Fintype.card_pos hD_pos, fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ :=
      (mem_closure_range_iff_exists_sum_zsmul (fun i ↦ v₀ (q i)) (D_int • π x)).mp (hD_mem (π x))
    have h_eq : (M * D_int) • x = ∑ i : Fin r, (M * z i) •
        Algebra.GrothendieckAddGroup.of (q i) := by
      apply e.injective
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · have hk := congr_fun hz k
        have hπ_sum : π (∑ i : Fin r, (M * z i) • Algebra.GrothendieckAddGroup.of (q i)) k =
            (M : ℤ) * (∑ i : Fin r, z i • v₀ (q i)) k := by
          simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, mul_assoc, v₀]
        change π ((M * D_int) • x) k =
          π (∑ i : Fin r, (M * z i) • Algebra.GrothendieckAddGroup.of (q i)) k
        rw [hπ_sum, hk, map_nsmul]
        simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      · simp only [map_nsmul, map_sum, map_zsmul, Prod.smul_snd, Prod.snd_sum]
        rw [mul_comm M D_int, mul_nsmul', addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (addOrderOf_dvd_card (x := (e x).2)), nsmul_zero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [mul_comm (M : ℤ) (z i), mul_zsmul, natCast_zsmul,
          addOrderOf_dvd_iff_nsmul_eq_zero.mp
            (addOrderOf_dvd_card (x := (e (Algebra.GrothendieckAddGroup.of (q i))).2)), smul_zero]
    exact h_eq ▸ AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  exact ⟨q, hli_of, hL_fin, exists_add_mem_closure_of_coset q⟩

/-- Canonical chosen cofinal free basis $q : \mathrm{Fin}\,\mathrm{rank}(P) \to P$ for a finitely
generated cancellative commutative monoid $P$. -/
noncomputable def cofinalFreeBasis [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG) :
    Fin (grothendieckRank P) → P :=
  (exists_isCofinalFreeBasis hP).choose

/-- Definitional equation for `cofinalFreeBasis`. -/
lemma cofinalFreeBasis_def [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG) :
    cofinalFreeBasis hP = (exists_isCofinalFreeBasis hP).choose := rfl

/-- For any finitely generated cancellative commutative monoid $P$, the canonical chosen
family $q : \mathrm{Fin}\,\mathrm{rank}(P) \to P$ is a cofinal free basis of $P$. -/
theorem isCofinalFreeBasis_cofinalFreeBasis [IsCancelAdd P] (hP : (⊤ : AddSubmonoid P).FG) :
    IsCofinalFreeBasis (cofinalFreeBasis hP) :=
  (exists_isCofinalFreeBasis hP).choose_spec

/-- Nontrivial positive witness on $\mathbb{N}$: $\mathbb{N}$ admits a cofinal free basis. -/
theorem exists_isCofinalFreeBasis_nat : ∃ q : Fin (grothendieckRank ℕ) → ℕ, IsCofinalFreeBasis q :=
  exists_isCofinalFreeBasis (AddSubmonoid.isAddFG_iff.mpr
    ⟨{1}, eq_top_iff.mpr fun n _ ↦ by simp [Finset.coe_singleton]⟩)

/-- Nontrivial negative witness on $\mathbb{N}$: the zero family
$0 : \mathrm{Fin}(\mathrm{rank}(\mathbb{N})) \to \mathbb{N}$ is not a cofinal free basis of
$\mathbb{N}$. -/
theorem not_isCofinalFreeBasis_zero_nat :
    ¬ IsCofinalFreeBasis (0 : Fin (grothendieckRank ℕ) → ℕ) := by
  intro h
  let q₀ : Fin (grothendieckRank ℕ) → ℕ := 0
  have := h.finiteIndex
  have hfin_quot : Finite (Algebra.GrothendieckAddGroup ℕ ⧸
      AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q₀))) := inferInstance
  have hL : AddSubgroup.closure (Set.range (Algebra.GrothendieckAddGroup.of ∘ q₀)) = ⊥ :=
    AddSubgroup.closure_eq_bot_iff.mpr (by rintro _ ⟨i, rfl⟩; simp [q₀])
  rw [hL] at hfin_quot
  have : Finite (Algebra.GrothendieckAddGroup ℕ) :=
    Finite.of_equiv _ QuotientAddGroup.quotientBot.toEquiv
  have : Finite ℕ := Finite.of_injective _ (Algebra.GrothendieckAddGroup.of_injective (M := ℕ))
  exact not_finite ℕ

end AddCommMonoid

end CofinalFreeBasis

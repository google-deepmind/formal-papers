module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Additive Retracts, Finite-$p$-Socle Ulm–Kaplansky Theory, and Cyclic $p$-Primary Summand Counts

Extension of finite Ulm–Kaplansky theory from `PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`
to arbitrary additive commutative groups $G$ whose $p$-socle $G[p]$ is finite (in particular all
finitely generated abelian groups, including infinite groups with free summands), together with
additive retracts, $(\mathbb{Z}/m\mathbb{Z})^c$ direct summands, and the total cyclic $p$-primary
summand count $\sum_{k=0}^\infty u_p(k, G)$.

## Main declarations

* **Additive retracts and cyclic summands**: `AddCommGroup.HasAddRetract` (`refl`, `trans`,
  `of_addEquiv`, `prod_left`, `prod_right`, `pi_eval`, `congr`, `prod_map`, `finite_torsionBy`),
  `AddCommGroup.HasZModSummands` (`zero`, `mono_le`, `of_hasAddRetract`, `add_prod`),
  `AddCommGroup.pPrimarySummandCount` (`_def`).
* **Finite-$p$-socle Ulm theory**: `AddCommGroup.instModuleZModUlmQuotient`,
  `AddCommGroup.finite_ulmSubgroup_of_finite_torsionBy`,
  `AddCommGroup.finite_ulmQuotient_of_finite_torsionBy`,
  `AddCommGroup.card_torsionBy_prime_eq_pow_pRank_of_finite_torsionBy`,
  `AddCommGroup.card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy`,
  `AddCommGroup.finrank_ulmQuotient_eq_ulmInvariant`,
  `AddCommGroup.ulmQuotientMap`, `AddCommGroup.ulmQuotientLinearMap`,
  `AddCommGroup.ulmQuotientLinearMap_injective_of_retract`,
  `AddCommGroup.pRank_le_of_hasAddRetract`, `AddCommGroup.ulmInvariant_le_of_hasAddRetract`.
* **Products, cyclic powers, and summand counts**: `AddCommGroup.pRank_prod_of_finite_torsionBy`,
  `AddCommGroup.pRank_pi_of_finite_torsionBy`, `AddCommGroup.ulmInvariant_prod_of_finite_torsionBy`,
  `AddCommGroup.ulmInvariant_pi_of_finite_socle`, `AddCommGroup.ulmInvariant_fin_zmod_prime_pow`,
  `AddCommGroup.le_ulmInvariant_of_hasZModSummands`, `AddCommGroup.torsionBy_int_eq_bot`,
  `AddCommGroup.ulmInvariant_int`, `AddCommGroup.exists_forall_ulmInvariant_eq_zero`,
  `AddCommGroup.summable_ulmInvariant`,
  `AddCommGroup.pPrimarySummandCount_eq_sum_range_of_vanishing`,
  `AddCommGroup.ulmInvariant_le_pPrimarySummandCount`,
  `AddCommGroup.pPrimarySummandCount_le_of_hasAddRetract`,
  `AddCommGroup.pPrimarySummandCount_congr`, `AddCommGroup.pPrimarySummandCount_zmod_prime_pow`,
  `AddCommGroup.pPrimarySummandCount_int`, `AddCommGroup.pPrimarySummandCount_prod`,
  `AddCommGroup.pPrimarySummandCount_pi`, `AddCommGroup.pPrimarySummandCount_le_pRank`,
  `AddCommGroup.pPrimarySummandCount_eq_sum_range`.
* **Concrete `[Nontrivial]` witnesses**: `AddCommGroup.hasAddRetract_zmod_four_int_prod`,
  `AddCommGroup.not_hasAddRetract_zmod_four_zmod_two`,
  `AddCommGroup.ulmInvariant_int_prod_zmod_four_zmod_two`,
  `AddCommGroup.pPrimarySummandCount_int_prod_zmod_four_zmod_two`.
-/

public section

namespace AddCommGroup

/-! ### 1. Additive retracts, cyclic summands, and total $p$-primary summand count -/

/-- `HasAddRetract A B` holds when `A` is an additive retract (equivalently, direct summand) of
`B`: there exist additive homomorphisms `i : A →+ B` and `r : B →+ A` with `r.comp i = id`. -/
def HasAddRetract (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Prop :=
  ∃ (i : A →+ B) (r : B →+ A), r.comp i = AddMonoidHom.id A

/-- Definitional unfolding of `AddCommGroup.HasAddRetract`. -/
@[grind =]
theorem hasAddRetract_def (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    HasAddRetract A B ↔ ∃ (i : A →+ B) (r : B →+ A), r.comp i = AddMonoidHom.id A := Iff.rfl

namespace HasAddRetract

/-- Reflexivity of additive retracts. -/
theorem refl (A : Type*) [AddCommGroup A] : HasAddRetract A A :=
  ⟨AddMonoidHom.id A, AddMonoidHom.id A, AddMonoidHom.comp_id _⟩

/-- Transitivity of additive retracts. -/
theorem trans {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (hAB : HasAddRetract A B) (hBC : HasAddRetract B C) : HasAddRetract A C := by
  rcases hAB with ⟨i₁, r₁, h₁⟩
  rcases hBC with ⟨i₂, r₂, h₂⟩
  refine ⟨i₂.comp i₁, r₁.comp r₂, ?_⟩
  ext x
  change r₁ (r₂ (i₂ (i₁ x))) = x
  have h2x : r₂ (i₂ (i₁ x)) = i₁ x := DFunLike.congr_fun h₂ (i₁ x)
  rw [h2x]
  exact DFunLike.congr_fun h₁ x

/-- Every additive equivalence witnesses an additive retract. -/
theorem of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    HasAddRetract A B :=
  ⟨e.toAddMonoidHom, e.symm.toAddMonoidHom, by ext x; simp⟩

/-- The left factor `A` is an additive retract of `A × B`. -/
theorem prod_left (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    HasAddRetract A (A × B) :=
  ⟨AddMonoidHom.inl A B, AddMonoidHom.fst A B, by ext x; rfl⟩

/-- The right factor `B` is an additive retract of `A × B`. -/
theorem prod_right (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    HasAddRetract B (A × B) :=
  ⟨AddMonoidHom.inr A B, AddMonoidHom.snd A B, by ext x; rfl⟩

/-- Each coordinate `A i` is an additive retract of the product `∀ j, A j`. -/
theorem pi_eval {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (i : ι) :
    HasAddRetract (A i) (∀ j, A j) := by
  classical
  exact ⟨AddMonoidHom.single A i, Pi.evalAddMonoidHom A i, by ext x; simp⟩

/-- Additive retracts are invariant under additive equivalences on both sides. -/
theorem congr {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (eA : A ≃+ A') (eB : B ≃+ B') :
    HasAddRetract A B ↔ HasAddRetract A' B' :=
  ⟨fun h ↦ (of_addEquiv eA.symm).trans (h.trans (of_addEquiv eB)),
    fun h ↦ (of_addEquiv eA).trans (h.trans (of_addEquiv eB.symm))⟩

/-- Product of two additive retracts is an additive retract. -/
theorem prod_map {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₁] [AddCommGroup B₂]
    (h₁ : HasAddRetract A₁ B₁) (h₂ : HasAddRetract A₂ B₂) :
    HasAddRetract (A₁ × A₂) (B₁ × B₂) := by
  rcases h₁ with ⟨i₁, r₁, hr₁⟩
  rcases h₂ with ⟨i₂, r₂, hr₂⟩
  refine ⟨AddMonoidHom.prodMap i₁ i₂, AddMonoidHom.prodMap r₁ r₂, ?_⟩
  ext x <;> [exact DFunLike.congr_fun hr₁ x.1; exact DFunLike.congr_fun hr₂ x.2]

/-- An additive retract of a group with finite `n`-torsion subgroup also has finite `n`-torsion. -/
theorem finite_torsionBy {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℤ}
    (h : HasAddRetract A B) [Finite (AddSubgroup.torsionBy B n)] :
    Finite (AddSubgroup.torsionBy A n) := by
  rcases h with ⟨i, r, hri⟩
  have hinj : Function.Injective i :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hri x)
  let f : AddSubgroup.torsionBy A n → AddSubgroup.torsionBy B n :=
    fun x ↦ ⟨i x.val, (Submodule.mem_torsionBy_iff n (i x.val)).mpr <| by
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff n x.val).mp x.property, map_zero]⟩
  exact Finite.of_injective f fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))

end HasAddRetract

/-- `HasZModSummands G m c` holds when `(Fin c → ZMod m)` is an additive retract of `G`. -/
def HasZModSummands (G : Type*) [AddCommGroup G] (m c : ℕ) : Prop :=
  HasAddRetract (Fin c → ZMod m) G

/-- Definitional unfolding of `AddCommGroup.HasZModSummands`. -/
@[grind =]
theorem hasZModSummands_def (G : Type*) [AddCommGroup G] (m c : ℕ) :
    HasZModSummands G m c ↔ HasAddRetract (Fin c → ZMod m) G := Iff.rfl

namespace HasZModSummands

/-- Every additive commutative group admits `0` summands of `ZMod m`. -/
theorem zero (G : Type*) [AddCommGroup G] (m : ℕ) : HasZModSummands G m 0 :=
  ⟨0, 0, by ext x; exact Fin.elim0 x⟩

/-- Monotonicity in the multiplicity: if `c₁ ≤ c₂` and `HasZModSummands G m c₂`, then
`HasZModSummands G m c₁`. -/
theorem mono_le {G : Type*} [AddCommGroup G] {m c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (h : HasZModSummands G m c₂) : HasZModSummands G m c₁ := by
  let i : (Fin c₁ → ZMod m) →+ (Fin c₂ → ZMod m) :=
    { toFun := fun f j ↦ if hj : j.val < c₁ then f ⟨j.val, hj⟩ else 0
      map_zero' := by ext j; simp
      map_add' := fun f g ↦ by
        funext j
        change (if hj : j.val < c₁ then (f + g) ⟨j.val, hj⟩ else 0) =
          (if hj : j.val < c₁ then f ⟨j.val, hj⟩ else 0) +
          (if hj : j.val < c₁ then g ⟨j.val, hj⟩ else 0)
        by_cases hj : j.val < c₁ <;> simp [hj] }
  let r : (Fin c₂ → ZMod m) →+ (Fin c₁ → ZMod m) :=
    { toFun := fun g j ↦ g (Fin.castLE hle j)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hri : r.comp i = AddMonoidHom.id (Fin c₁ → ZMod m) := by
    apply AddMonoidHom.ext
    intro f
    funext j
    change (if hj : j.val < c₁ then f ⟨j.val, hj⟩ else 0) = f j
    simp [j.isLt]
  exact HasAddRetract.trans ⟨i, r, hri⟩ h

/-- Pushforward of `HasZModSummands` along an additive retract. -/
theorem of_hasAddRetract {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m c : ℕ}
    (hAB : HasAddRetract A B) (hA : HasZModSummands A m c) : HasZModSummands B m c :=
  HasAddRetract.trans hA hAB

/-- Product additivity of cyclic summands: `c₁` summands in `G` and `c₂` summands in `H` give
`c₁ + c₂` summands in `G × H`. -/
theorem add_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] {m c₁ c₂ : ℕ}
    (hG : HasZModSummands G m c₁) (hH : HasZModSummands H m c₂) :
    HasZModSummands (G × H) m (c₁ + c₂) := by
  let e : (Fin (c₁ + c₂) → ZMod m) ≃+ (Fin c₁ → ZMod m) × (Fin c₂ → ZMod m) :=
    { toFun := fun f ↦ (fun j ↦ f (Fin.castAdd c₂ j), fun j ↦ f (Fin.natAdd c₁ j))
      invFun := fun p j ↦ Fin.addCases p.1 p.2 j
      left_inv := fun f ↦ by
        ext j
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j <;> simp
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (by ext j; simp) (by ext j; simp)
      map_add' := fun _ _ ↦ rfl }
  exact (HasAddRetract.of_addEquiv e).trans (hG.prod_map hH)

end HasZModSummands

/-- The total count of cyclic $p$-primary direct summands of $G$ of all positive prime-power
orders $p^{k+1}$ ($k \in \mathbb{N}$), defined as the infinite sum
$\sum_{k=0}^\infty u_p(k, G)$ over the $0$-indexed Ulm–Kaplansky invariants. -/
noncomputable def pPrimarySummandCount (G : Type*) [AddCommGroup G] (p : ℕ) : ℕ :=
  ∑' k : ℕ, ulmInvariant G p k

/-- Definitional unfolding of `AddCommGroup.pPrimarySummandCount`. -/
theorem pPrimarySummandCount_def (G : Type*) [AddCommGroup G] (p : ℕ) :
    pPrimarySummandCount G p = ∑' k : ℕ, ulmInvariant G p k := (rfl)

/-! ### 2. Finite-$p$-socle Ulm–Kaplansky theory and monotonicity under retracts -/

/-- The canonical `ZMod p`-module structure on the $k$-th Ulm quotient `UlmQuotient G p k`,
induced by `nsmul_ulmQuotient_eq_zero`. -/
instance instModuleZModUlmQuotient (G : Type*) [AddCommGroup G] (p k : ℕ) :
    Module (ZMod p) (UlmQuotient G p k) :=
  AddCommGroup.zmodModule (nsmul_ulmQuotient_eq_zero p k)

/-- Every Ulm filtration subgroup $S_p(k, G)$ is finite whenever the $p$-socle $G[p]$ is finite. -/
theorem finite_ulmSubgroup_of_finite_torsionBy (G : Type*) [AddCommGroup G] (p k : ℕ)
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    Finite (ulmSubgroup G p k) := by
  let incl : ulmSubgroup G p k → AddSubgroup.torsionBy G (p : ℤ) :=
    fun x ↦ ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr (mem_ulmSubgroup_iff.mp x.property).2⟩
  exact Finite.of_injective incl fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : AddSubgroup.torsionBy G (p : ℤ) → G) hxy)

/-- Every Ulm quotient $U_p(k, G)$ is finite whenever the $p$-socle $G[p]$ is finite. -/
theorem finite_ulmQuotient_of_finite_torsionBy (G : Type*) [AddCommGroup G] (p k : ℕ)
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    Finite (UlmQuotient G p k) := by
  have : Finite (ulmSubgroup G p k) := finite_ulmSubgroup_of_finite_torsionBy G p k
  exact Finite.of_surjective (ulmQuotientMk G p k) (ulmQuotientMk_surjective G p k)

private lemma card_eq_prime_pow_factorization_of_nsmul {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hkill : ∀ x : A, p • x = 0) :
    Nat.card A = p ^ (Nat.card A).factorization p := by
  have htop : AddSubgroup.torsionBy A (p : ℤ) = ⊤ := by
    ext x
    simp [hkill]
  have h := card_torsionBy_prime_eq_pow_pRank (G := A) hp
  rw [pRank_def, htop, AddSubgroup.card_top] at h
  exact h

/-- When $G[p]$ is finite and $p$ is prime, $|G[p]| = p^{r_p(G)}$ (generalizing
`card_torsionBy_prime_eq_pow_pRank` without requiring `[Finite G]`). -/
theorem card_torsionBy_prime_eq_pow_pRank_of_finite_torsionBy {G : Type*} [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = p ^ pRank G p := by
  rw [pRank_def]
  exact card_eq_prime_pow_factorization_of_nsmul Fact.out AddSubgroup.torsionBy.nsmul

/-- When $G[p]$ is finite and $p$ is prime, $|U_p(k, G)| = p^{u_p(k, G)}$ (generalizing
`card_ulmQuotient_eq_pow_ulmInvariant` without requiring `[Finite G]`). -/
theorem card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy {G : Type*} [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] [Finite (AddSubgroup.torsionBy G (p : ℤ))] (k : ℕ) :
    Nat.card (UlmQuotient G p k) = p ^ ulmInvariant G p k := by
  have : Finite (UlmQuotient G p k) := finite_ulmQuotient_of_finite_torsionBy G p k
  rw [ulmInvariant_def]
  exact card_eq_prime_pow_factorization_of_nsmul Fact.out (nsmul_ulmQuotient_eq_zero p k)

/-- Over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, the vector-space dimension of $U_p(k, G)$ equals
the Ulm–Kaplansky invariant $u_p(k, G)$ whenever $G[p]$ is finite. -/
theorem finrank_ulmQuotient_eq_ulmInvariant {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] (k : ℕ) :
    Module.finrank (ZMod p) (UlmQuotient G p k) = ulmInvariant G p k := by
  classical
  have : Finite (UlmQuotient G p k) := finite_ulmQuotient_of_finite_torsionBy G p k
  let _ : Fintype (UlmQuotient G p k) := Fintype.ofFinite _
  have hcard : Nat.card (UlmQuotient G p k) =
      p ^ Module.finrank (ZMod p) (UlmQuotient G p k) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := UlmQuotient G p k),
      ZMod.card]
  rw [card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm

private noncomputable def ulmQuotientEquivQuot (G : Type*) [AddCommGroup G] (p k : ℕ) :
    (ulmSubgroup G p k ⧸ (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)) ≃+
      UlmQuotient G p k :=
  QuotientAddGroup.liftEquiv
    ((ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k))
    (φ := ulmQuotientMk G p k)
    (ulmQuotientMk_surjective G p k)
    (by
      ext x
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, ulmQuotientMk_eq_zero_iff])

private lemma ulmQuotientEquivQuot_mk (G : Type*) [AddCommGroup G] (p k : ℕ)
    (x : ulmSubgroup G p k) :
    ulmQuotientEquivQuot G p k (QuotientAddGroup.mk x) = ulmQuotientMk G p k x := rfl

private def ulmSubgroupMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (p k : ℕ) :
    ulmSubgroup A p k →+ ulmSubgroup B p k where
  toFun x := ⟨f x.val, mem_ulmSubgroup_iff.mpr <| by
    rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
    exact ⟨⟨f y, by rw [← map_nsmul, hy]⟩, by rw [← map_nsmul, hpx, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

private lemma ulmSubgroupMap_ker_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p k : ℕ) :
    (ulmSubgroup A p (k + 1)).addSubgroupOf (ulmSubgroup A p k) ≤
      ((ulmQuotientMk B p k).comp (ulmSubgroupMap f p k)).ker := fun x hx ↦ by
  rw [AddSubgroup.mem_addSubgroupOf] at hx
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ulmQuotientMk_eq_zero_iff]
  rcases mem_ulmSubgroup_iff.mp hx with ⟨⟨y, hy⟩, hpx⟩
  exact mem_ulmSubgroup_iff.mpr
    ⟨⟨f y, by rw [← map_nsmul, hy]; rfl⟩,
      by change p • f x.val = 0; rw [← map_nsmul, hpx, map_zero]⟩

/-- Functorial additive homomorphism $U_p(k, A) \to_+ U_p(k, B)$ induced by any additive
homomorphism $f : A \to_+ B$. -/
noncomputable def ulmQuotientMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (p k : ℕ) : UlmQuotient A p k →+ UlmQuotient B p k :=
  (QuotientAddGroup.lift ((ulmSubgroup A p (k + 1)).addSubgroupOf (ulmSubgroup A p k))
    ((ulmQuotientMk B p k).comp (ulmSubgroupMap f p k)) (ulmSubgroupMap_ker_le f p k)).comp
      (ulmQuotientEquivQuot A p k).symm.toAddMonoidHom

/-- Evaluation of `AddCommGroup.ulmQuotientMap` on a coset representative. -/
@[simp]
theorem ulmQuotientMap_mk {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (p k : ℕ) (x : ulmSubgroup A p k) :
    ulmQuotientMap f p k (ulmQuotientMk A p k x) =
      ulmQuotientMk B p k ⟨f x.val, mem_ulmSubgroup_iff.mpr <| by
        rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
        exact ⟨⟨f y, by rw [← map_nsmul, hy]⟩, by rw [← map_nsmul, hpx, map_zero]⟩⟩ := by
  have hsymm : (ulmQuotientEquivQuot A p k).symm (ulmQuotientMk A p k x) =
      QuotientAddGroup.mk x :=
    (ulmQuotientEquivQuot A p k).symm_apply_eq.mpr (ulmQuotientEquivQuot_mk A p k x).symm
  rw [ulmQuotientMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm]
  rfl

/-- Functoriality of `ulmQuotientMap` on the identity homomorphism. -/
@[simp]
theorem ulmQuotientMap_id (A : Type*) [AddCommGroup A] (p k : ℕ) :
    ulmQuotientMap (AddMonoidHom.id A) p k = AddMonoidHom.id (UlmQuotient A p k) := by
  ext q
  obtain ⟨x, rfl⟩ := ulmQuotientMk_surjective A p k q
  exact ulmQuotientMap_mk (AddMonoidHom.id A) p k x

/-- Functoriality of `ulmQuotientMap` on compositions. -/
@[simp]
theorem ulmQuotientMap_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) (p k : ℕ) :
    ulmQuotientMap (g.comp f) p k = (ulmQuotientMap g p k).comp (ulmQuotientMap f p k) := by
  ext q
  obtain ⟨x, rfl⟩ := ulmQuotientMk_surjective A p k q
  simp only [AddMonoidHom.comp_apply, ulmQuotientMap_mk]

/-- The functorial $\mathbb{Z}/p\mathbb{Z}$-linear map $U_p(k, A) \to_{\mathbb{Z}/p\mathbb{Z}}
U_p(k, B)$ induced by an additive homomorphism $f : A \to_+ B$. -/
noncomputable def ulmQuotientLinearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p k : ℕ) : UlmQuotient A p k →ₗ[ZMod p] UlmQuotient B p k :=
  (ulmQuotientMap f p k).toZModLinearMap p

/-- Underlying function of `AddCommGroup.ulmQuotientLinearMap`. -/
@[simp]
theorem coe_ulmQuotientLinearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (p k : ℕ) : ⇑(ulmQuotientLinearMap f p k) = ⇑(ulmQuotientMap f p k) := (rfl)

/-- If `r.comp i = id`, then `ulmQuotientLinearMap i p k` is injective (with left inverse
`ulmQuotientLinearMap r p k`). -/
theorem ulmQuotientLinearMap_injective_of_retract {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {i : A →+ B} {r : B →+ A} (hri : r.comp i = AddMonoidHom.id A) (p k : ℕ) :
    Function.Injective (ulmQuotientLinearMap i p k) := by
  refine Function.LeftInverse.injective (g := ulmQuotientLinearMap r p k) fun q ↦ ?_
  change (ulmQuotientMap r p k).comp (ulmQuotientMap i p k) q = q
  rw [← ulmQuotientMap_comp, hri, ulmQuotientMap_id]
  rfl

/-- Monotonicity of $p$-rank under additive retracts for groups with finite $p$-socle. -/
theorem pRank_le_of_hasAddRetract {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ}
    [Fact p.Prime] [Finite (AddSubgroup.torsionBy B (p : ℤ))]
    (h : HasAddRetract A B) : pRank A p ≤ pRank B p := by
  have : Finite (AddSubgroup.torsionBy A (p : ℤ)) := h.finite_torsionBy
  rcases h with ⟨i, r, hri⟩
  have hinj : Function.Injective i :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hri x)
  let f : AddSubgroup.torsionBy A (p : ℤ) → AddSubgroup.torsionBy B (p : ℤ) :=
    fun x ↦ ⟨i x.val, (Submodule.mem_torsionBy_iff (p : ℤ) (i x.val)).mpr <| by
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff (p : ℤ) x.val).mp x.property, map_zero]⟩
  have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hcard : Nat.card (AddSubgroup.torsionBy A (p : ℤ)) ≤
      Nat.card (AddSubgroup.torsionBy B (p : ℤ)) := Nat.card_le_card_of_injective f hf
  rw [card_torsionBy_prime_eq_pow_pRank_of_finite_torsionBy,
    card_torsionBy_prime_eq_pow_pRank_of_finite_torsionBy] at hcard
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard

/-- Monotonicity of Ulm–Kaplansky invariants under additive retracts for groups with finite
$p$-socle: if `A` is an additive retract of `B`, then `ulmInvariant A p k ≤ ulmInvariant B p k`. -/
theorem ulmInvariant_le_of_hasAddRetract {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ}
    [Fact p.Prime] [Finite (AddSubgroup.torsionBy B (p : ℤ))]
    (h : HasAddRetract A B) (k : ℕ) : ulmInvariant A p k ≤ ulmInvariant B p k := by
  have : Finite (AddSubgroup.torsionBy A (p : ℤ)) := h.finite_torsionBy
  have : Finite (UlmQuotient A p k) := finite_ulmQuotient_of_finite_torsionBy A p k
  have : Finite (UlmQuotient B p k) := finite_ulmQuotient_of_finite_torsionBy B p k
  rcases h with ⟨i, r, hri⟩
  rw [← finrank_ulmQuotient_eq_ulmInvariant k, ← finrank_ulmQuotient_eq_ulmInvariant k]
  exact LinearMap.finrank_le_finrank_of_injective
    (ulmQuotientLinearMap_injective_of_retract hri p k)

/-! ### 3. Products, cyclic prime powers, and free summands under finite $p$-socle -/

private lemma finite_torsionBy_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] (n : ℤ)
    [Finite (AddSubgroup.torsionBy G n)] [Finite (AddSubgroup.torsionBy H n)] :
    Finite (AddSubgroup.torsionBy (G × H) n) := by
  let e : AddSubgroup.torsionBy (G × H) n ≃
      AddSubgroup.torsionBy G n × AddSubgroup.torsionBy H n :=
    { toFun := fun x ↦
        (⟨x.val.1, (Submodule.mem_torsionBy_iff n x.val.1).mpr
            (congrArg Prod.fst ((Submodule.mem_torsionBy_iff n x.val).mp x.property))⟩,
         ⟨x.val.2, (Submodule.mem_torsionBy_iff n x.val.2).mpr
            (congrArg Prod.snd ((Submodule.mem_torsionBy_iff n x.val).mp x.property))⟩)
      invFun := fun y ↦
        ⟨(y.1.val, y.2.val), (Submodule.mem_torsionBy_iff n (y.1.val, y.2.val)).mpr <|
          Prod.ext ((Submodule.mem_torsionBy_iff n y.1.val).mp y.1.property)
            ((Submodule.mem_torsionBy_iff n y.2.val).mp y.2.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ e.symm

private lemma finite_torsionBy_pi {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (n : ℤ) [∀ i, Finite (AddSubgroup.torsionBy (A i) n)] :
    Finite (AddSubgroup.torsionBy (∀ i, A i) n) :=
  Finite.of_equiv _ (TauCeti.AddSubgroup.torsionByPiEquiv A n).symm.toEquiv

/-- Binary product additivity of $p$-rank under finite $p$-socles (without requiring `[Finite G]`
or `[Finite H]`). -/
theorem pRank_prod_of_finite_torsionBy {G H : Type*} [AddCommGroup G] [AddCommGroup H] {p : ℕ}
    [Finite (AddSubgroup.torsionBy G (p : ℤ))]
    [Finite (AddSubgroup.torsionBy H (p : ℤ))] :
    pRank (G × H) p = pRank G p + pRank H p := by
  have hker : AddSubgroup.torsionBy (G × H) (p : ℤ) =
      (AddSubgroup.torsionBy G (p : ℤ)).prod (AddSubgroup.torsionBy H (p : ℤ)) := by
    ext x; simp [AddSubgroup.mem_prod]
  rw [pRank_def, pRank_def, pRank_def, hker, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply]

/-- Finite indexed-product additivity of $p$-rank under finite $p$-socles. -/
theorem pRank_pi_of_finite_torsionBy {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] {p : ℕ}
    [∀ i, Finite (AddSubgroup.torsionBy (A i) (p : ℤ))] :
    pRank (∀ i, A i) p = ∑ i, pRank (A i) p := by
  rw [pRank_def, Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv A (p : ℤ)).toEquiv,
    Nat.card_pi, Nat.factorization_prod (fun i _ ↦ Nat.card_pos.ne'), sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (pRank_def (A i) p).symm

/-- Binary product additivity of Ulm–Kaplansky invariants under finite $p$-socles. -/
theorem ulmInvariant_prod_of_finite_torsionBy {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p : ℕ} [Fact p.Prime] [Finite (AddSubgroup.torsionBy G (p : ℤ))]
    [Finite (AddSubgroup.torsionBy H (p : ℤ))] (k : ℕ) :
    ulmInvariant (G × H) p k = ulmInvariant G p k + ulmInvariant H p k := by
  have : Finite (AddSubgroup.torsionBy (G × H) (p : ℤ)) := finite_torsionBy_prod (p : ℤ)
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  dsimp only
  rw [pow_add, ← card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k,
    ← card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k,
    ← card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k,
    Nat.card_congr (ulmQuotientProdEquiv G H p k).toEquiv, Nat.card_prod]

/-- Finite indexed-product additivity of Ulm–Kaplansky invariants under finite $p$-socles. -/
theorem ulmInvariant_pi_of_finite_socle {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] {p : ℕ} [Fact p.Prime]
    [∀ i, Finite (AddSubgroup.torsionBy (A i) (p : ℤ))] (k : ℕ) :
    ulmInvariant (∀ i, A i) p k = ∑ i, ulmInvariant (A i) p k := by
  have : Finite (AddSubgroup.torsionBy (∀ i, A i) (p : ℤ)) := finite_torsionBy_pi A (p : ℤ)
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  dsimp only
  rw [← Finset.prod_pow_eq_pow_sum,
    ← card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k,
    Nat.card_congr (ulmQuotientPiEquiv A p k).toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k

/-- Exact evaluation of Ulm–Kaplansky invariants on homocyclic prime-power groups
`Fin c → ZMod (p ^ r)`: $u_p(k, (\mathbb{Z}/p^r\mathbb{Z})^c) = c$ if $r = k + 1$, and $0$
otherwise. -/
theorem ulmInvariant_fin_zmod_prime_pow {p : ℕ} [Fact p.Prime] (c r k : ℕ) :
    ulmInvariant (Fin c → ZMod (p ^ r)) p k = if r = k + 1 then c else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [ulmInvariant_pi (fun _ : Fin c ↦ ZMod (p ^ r)) hp k]
  simp only [ulmInvariant_zmod_prime_pow hp hp r k, true_and, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  split_ifs <;> simp

/-- If `G` has `c` direct summands isomorphic to `ZMod (p ^ (k + 1))` and finite $p$-socle, then
`c ≤ ulmInvariant G p k`. -/
theorem le_ulmInvariant_of_hasZModSummands {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] {c k : ℕ}
    (h : HasZModSummands G (p ^ (k + 1)) c) : c ≤ ulmInvariant G p k := by
  have hle := ulmInvariant_le_of_hasAddRetract (p := p) h k
  rwa [ulmInvariant_fin_zmod_prime_pow, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)] at hle

/-- The $p$-torsion subgroup of $\mathbb{Z}$ is trivial for every `p ≠ 0`. -/
theorem torsionBy_int_eq_bot {p : ℕ} (hp : p ≠ 0) :
    AddSubgroup.torsionBy ℤ (p : ℤ) = ⊥ := by
  ext x
  simp [hp]

/-- For every prime $p$ and $k \in \mathbb{N}$, all Ulm–Kaplansky invariants of $\mathbb{Z}$
vanish. -/
@[simp]
theorem ulmInvariant_int {p : ℕ} [Fact p.Prime] (k : ℕ) : ulmInvariant ℤ p k = 0 := by
  have hp : p.Prime := Fact.out
  have hsub : ulmSubgroup ℤ p k = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have hpx : p • x = 0 := (mem_ulmSubgroup_iff.mp hx).2
    simpa [hp.ne_zero] using hpx
  have hcard : Nat.card (UlmQuotient ℤ p k) = 1 := by
    have : Subsingleton (ulmSubgroup ℤ p k) := by rw [hsub]; infer_instance
    have : Subsingleton (UlmQuotient ℤ p k) :=
      Function.Surjective.subsingleton (ulmQuotientMk_surjective ℤ p k)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [ulmInvariant_def, hcard, Nat.factorization_one, zero_apply]

/-! ### 4. Stabilization, summability, and `pPrimarySummandCount` -/

private lemma card_ulmSubgroup_eq_card_ulmQuotient_mul' {G : Type*} [AddCommGroup G] (p k : ℕ) :
    Nat.card (ulmSubgroup G p k) =
      Nat.card (UlmQuotient G p k) * Nat.card (ulmSubgroup G p (k + 1)) := by
  let N := (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)
  have hsub : Nat.card N = Nat.card (ulmSubgroup G p (k + 1)) :=
    Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, ulmSubgroup_succ_le p k
        y.property⟩, y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hq : Nat.card (ulmSubgroup G p k ⧸ N) = Nat.card (UlmQuotient G p k) :=
    Nat.card_congr (ulmQuotientEquivQuot G p k).toEquiv
  rw [← hsub, ← hq]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N

/-- Stabilization of the Ulm filtration under finite $p$-socle: since the decreasing chain
$S_p(k, G) \le G[p]$ takes values in a finite group, there exists $N$ such that $u_p(k, G) = 0$
for all $k \ge N$. -/
theorem exists_forall_ulmInvariant_eq_zero (G : Type*) [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    ∃ N : ℕ, ∀ k ≥ N, ulmInvariant G p k = 0 := by
  have hp : p.Prime := Fact.out
  have hcard_le (k : ℕ) : Nat.card (ulmSubgroup G p (k + 1)) ≤ Nat.card (ulmSubgroup G p k) := by
    have : Finite (ulmSubgroup G p k) := finite_ulmSubgroup_of_finite_torsionBy G p k
    let incl : ulmSubgroup G p (k + 1) → ulmSubgroup G p k :=
      fun x ↦ ⟨x.val, ulmSubgroup_succ_le p k x.property⟩
    exact Nat.card_le_card_of_injective incl fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : ulmSubgroup G p k → G) hxy)
  have hanti : Antitone (fun k ↦ Nat.card (ulmSubgroup G p k)) :=
    antitone_nat_of_succ_le hcard_le
  have hne : (Set.range (fun k ↦ Nat.card (ulmSubgroup G p k))).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.sInf_mem hne
  refine ⟨N, fun k hk ↦ ?_⟩
  have hmin (m : ℕ) : Nat.card (ulmSubgroup G p N) ≤ Nat.card (ulmSubgroup G p m) := by
    have hN' : Nat.card (ulmSubgroup G p N) =
        sInf (Set.range fun j ↦ Nat.card (ulmSubgroup G p j)) := hN
    rw [hN']
    exact Nat.sInf_le ⟨m, rfl⟩
  have heq : Nat.card (ulmSubgroup G p k) = Nat.card (ulmSubgroup G p (k + 1)) :=
    le_antisymm ((hanti hk).trans (hmin (k + 1))) (hcard_le k)
  have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul' (G := G) p k
  have hpos : 0 < Nat.card (ulmSubgroup G p (k + 1)) := by
    have : Finite (ulmSubgroup G p (k + 1)) := finite_ulmSubgroup_of_finite_torsionBy G p (k + 1)
    exact Nat.card_pos
  rw [heq, card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy k] at hrel
  have hp1 : p ^ ulmInvariant G p k = p ^ 0 := by
    have hmul : p ^ ulmInvariant G p k * Nat.card (ulmSubgroup G p (k + 1)) =
        1 * Nat.card (ulmSubgroup G p (k + 1)) := by
      rw [one_mul]; exact hrel.symm
    exact (Nat.eq_of_mul_eq_mul_right hpos hmul).trans (pow_zero p).symm
  exact Nat.pow_right_injective hp.two_le hp1

/-- Under finite $p$-socle, `ulmInvariant G p` has finite support and is therefore `Summable` in
`ℕ`. -/
theorem summable_ulmInvariant (G : Type*) [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    Summable (fun k : ℕ ↦ ulmInvariant G p k) := by
  obtain ⟨N, hN⟩ := exists_forall_ulmInvariant_eq_zero G (p := p)
  exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
    hN k (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk))

/-- Whenever $u_p(k, G) = 0$ for all $k \ge N$, `pPrimarySummandCount G p` collapses to the finite
sum $\sum_{k=0}^{N-1} u_p(k, G)$. -/
theorem pPrimarySummandCount_eq_sum_range_of_vanishing {G : Type*} [AddCommGroup G] {p N : ℕ}
    (hN : ∀ k ≥ N, ulmInvariant G p k = 0) :
    pPrimarySummandCount G p = ∑ k ∈ Finset.range N, ulmInvariant G p k :=
  tsum_eq_sum (s := Finset.range N) fun k hk ↦
    hN k (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk))

/-- Every individual Ulm–Kaplansky invariant is bounded above by `pPrimarySummandCount G p`. -/
theorem ulmInvariant_le_pPrimarySummandCount {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] (k : ℕ) :
    ulmInvariant G p k ≤ pPrimarySummandCount G p := by
  obtain ⟨N, hN⟩ := exists_forall_ulmInvariant_eq_zero G (p := p)
  have hM : ∀ j ≥ max N (k + 1), ulmInvariant G p j = 0 :=
    fun j hj ↦ hN j (le_trans (le_max_left _ _) hj)
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hM]
  exact Finset.single_le_sum (f := fun j ↦ ulmInvariant G p j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)))

/-- Monotonicity of `pPrimarySummandCount` under additive retracts for groups with finite
$p$-socle. -/
theorem pPrimarySummandCount_le_of_hasAddRetract {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {p : ℕ} [Fact p.Prime] [Finite (AddSubgroup.torsionBy B (p : ℤ))]
    (h : HasAddRetract A B) :
    pPrimarySummandCount A p ≤ pPrimarySummandCount B p := by
  have : Finite (AddSubgroup.torsionBy A (p : ℤ)) := h.finite_torsionBy
  obtain ⟨NA, hNA⟩ := exists_forall_ulmInvariant_eq_zero A (p := p)
  obtain ⟨NB, hNB⟩ := exists_forall_ulmInvariant_eq_zero B (p := p)
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing
      (fun k hk ↦ hNA k (le_trans (le_max_left NA NB) hk)),
    pPrimarySummandCount_eq_sum_range_of_vanishing
      (fun k hk ↦ hNB k (le_trans (le_max_right NA NB) hk))]
  exact Finset.sum_le_sum fun k _ ↦ ulmInvariant_le_of_hasAddRetract h k

/-- Additive equivalences preserve `pPrimarySummandCount`. -/
theorem pPrimarySummandCount_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p : ℕ) :
    pPrimarySummandCount G p = pPrimarySummandCount H p := by
  simp only [pPrimarySummandCount_def, ulmInvariant_congr e p]

/-- Exact evaluation on cyclic prime powers: for prime $p$ and $r \ge 1$,
`pPrimarySummandCount (ZMod (p ^ r)) p = 1`, while for $r = 0$ it is $0$. -/
theorem pPrimarySummandCount_zmod_prime_pow {p : ℕ} [Fact p.Prime] (r : ℕ) :
    pPrimarySummandCount (ZMod (p ^ r)) p = if 0 < r then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hvan : ∀ k ≥ r, ulmInvariant (ZMod (p ^ r)) p k = 0 := fun k hk ↦ by
    rw [ulmInvariant_zmod_prime_pow hp hp r k]
    simp [show r ≠ k + 1 by omega]
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hvan]
  cases r with
  | zero => simp
  | succ m =>
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_pos m)).elim), Finset.sum_eq_single m]
    · simp [ulmInvariant_zmod_prime_pow hp hp (m + 1) m]
    · intro k _ hkm
      rw [ulmInvariant_zmod_prime_pow hp hp (m + 1) k]
      simp [hkm.symm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- On $\mathbb{Z}$, `pPrimarySummandCount ℤ p = 0` for every prime $p$. -/
@[simp]
theorem pPrimarySummandCount_int {p : ℕ} [Fact p.Prime] :
    pPrimarySummandCount ℤ p = 0 := by
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing (N := 0) (fun k _ ↦ ulmInvariant_int k)]
  simp

/-- Binary product additivity of `pPrimarySummandCount` under finite $p$-socles. -/
theorem pPrimarySummandCount_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] {p : ℕ}
    [Fact p.Prime] [Finite (AddSubgroup.torsionBy G (p : ℤ))]
    [Finite (AddSubgroup.torsionBy H (p : ℤ))] :
    pPrimarySummandCount (G × H) p = pPrimarySummandCount G p + pPrimarySummandCount H p := by
  obtain ⟨NG, hNG⟩ := exists_forall_ulmInvariant_eq_zero G (p := p)
  obtain ⟨NH, hNH⟩ := exists_forall_ulmInvariant_eq_zero H (p := p)
  let N := max NG NH
  have hG : ∀ k ≥ N, ulmInvariant G p k = 0 := fun k hk ↦ hNG k (le_trans (le_max_left _ _) hk)
  have hH : ∀ k ≥ N, ulmInvariant H p k = 0 := fun k hk ↦ hNH k (le_trans (le_max_right _ _) hk)
  have hGH : ∀ k ≥ N, ulmInvariant (G × H) p k = 0 := fun k hk ↦ by
    rw [ulmInvariant_prod_of_finite_torsionBy k, hG k hk, hH k hk]
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hGH,
    pPrimarySummandCount_eq_sum_range_of_vanishing hG,
    pPrimarySummandCount_eq_sum_range_of_vanishing hH, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ ulmInvariant_prod_of_finite_torsionBy k

/-- Finite indexed-product additivity of `pPrimarySummandCount` under finite $p$-socles. -/
theorem pPrimarySummandCount_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] {p : ℕ} [Fact p.Prime]
    [∀ i, Finite (AddSubgroup.torsionBy (A i) (p : ℤ))] :
    pPrimarySummandCount (∀ i, A i) p = ∑ i, pPrimarySummandCount (A i) p := by
  choose N hN using fun i ↦ exists_forall_ulmInvariant_eq_zero (A i) (p := p)
  let M : ℕ := Finset.univ.sup N
  have hAi (i : ι) : ∀ k ≥ M, ulmInvariant (A i) p k = 0 :=
    fun k hk ↦ hN i k (le_trans (Finset.le_sup (Finset.mem_univ i)) hk)
  have hPi : ∀ k ≥ M, ulmInvariant (∀ i, A i) p k = 0 := fun k hk ↦ by
    rw [ulmInvariant_pi_of_finite_socle A k]
    exact Finset.sum_eq_zero fun i _ ↦ hAi i k hk
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hPi]
  simp_rw [fun i ↦ pPrimarySummandCount_eq_sum_range_of_vanishing (hAi i)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ ulmInvariant_pi_of_finite_socle A k

/-- Upper bound `pPrimarySummandCount G p ≤ pRank G p` for any group with finite $p$-socle. -/
theorem pPrimarySummandCount_le_pRank {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Finite (AddSubgroup.torsionBy G (p : ℤ))] :
    pPrimarySummandCount G p ≤ pRank G p := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN⟩ := exists_forall_ulmInvariant_eq_zero G (p := p)
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hN]
  have htelescope (M : ℕ) : Nat.card (ulmSubgroup G p 0) =
      (∏ j ∈ Finset.range M, p ^ ulmInvariant G p j) * Nat.card (ulmSubgroup G p M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [ih, card_ulmSubgroup_eq_card_ulmQuotient_mul' p M,
        card_ulmQuotient_eq_pow_ulmInvariant_of_finite_torsionBy M, Finset.prod_range_succ,
        mul_assoc]
  have hM := htelescope N
  rw [ulmSubgroup_zero_right, card_torsionBy_prime_eq_pow_pRank_of_finite_torsionBy,
    Finset.prod_pow_eq_pow_sum] at hM
  have hpos : 0 < Nat.card (ulmSubgroup G p N) := by
    have : Finite (ulmSubgroup G p N) := finite_ulmSubgroup_of_finite_torsionBy G p N
    exact Nat.card_pos
  have hle : p ^ (∑ j ∈ Finset.range N, ulmInvariant G p j) ≤ p ^ pRank G p := by
    calc p ^ (∑ j ∈ Finset.range N, ulmInvariant G p j)
        = p ^ (∑ j ∈ Finset.range N, ulmInvariant G p j) * 1 := (mul_one _).symm
      _ ≤ p ^ (∑ j ∈ Finset.range N, ulmInvariant G p j) * Nat.card (ulmSubgroup G p N) :=
          Nat.mul_le_mul_left _ hpos
      _ = p ^ pRank G p := hM.symm
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle

/-- If every element of the $p$-primary torsion subgroup $G_{(p)}$ is annihilated by $p^R$, then
$u_p(k, G) = 0$ for all $k \ge R$ and `pPrimarySummandCount G p` equals the range-$R$ sum
$\sum_{k=0}^{R-1} u_p(k, G)$. -/
theorem pPrimarySummandCount_eq_sum_range {G : Type*} [AddCommGroup G]
    {p R : ℕ} (hexp : ∀ x ∈ primaryComponent G p, p ^ R • x = 0) :
    pPrimarySummandCount G p = ∑ k ∈ Finset.range R, ulmInvariant G p k := by
  refine pPrimarySummandCount_eq_sum_range_of_vanishing fun k hk ↦ ?_
  have hbot : ulmSubgroup G p k = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    rcases mem_ulmSubgroup_iff.mp hx with ⟨⟨y, rfl⟩, hpy⟩
    have hy : y ∈ primaryComponent G p :=
      mem_primaryComponent.mpr ⟨k + 1, by rw [pow_succ', mul_nsmul', hpy]⟩
    have hyR : p ^ R • y = 0 := hexp y hy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, mul_comm, mul_nsmul', hyR, nsmul_zero]
  have hcard : Nat.card (UlmQuotient G p k) = 1 := by
    have : Subsingleton (ulmSubgroup G p k) := by rw [hbot]; infer_instance
    have : Subsingleton (UlmQuotient G p k) :=
      Function.Surjective.subsingleton (ulmQuotientMk_surjective G p k)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [ulmInvariant_def, hcard, Nat.factorization_one, zero_apply]

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

/-- Positive `[Nontrivial]` witness: $\mathbb{Z}/4\mathbb{Z}$ is an additive retract of the
infinite finitely generated abelian group $\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$, and that ambient group satisfies `HasZModSummands _ 4 1`. -/
theorem hasAddRetract_zmod_four_int_prod :
    Nontrivial (ℤ × ZMod 4 × ZMod 2) ∧
      HasAddRetract (ZMod 4) (ℤ × ZMod 4 × ZMod 2) ∧
      HasZModSummands (ℤ × ZMod 4 × ZMod 2) 4 1 := by
  have hret : HasAddRetract (ZMod 4) (ℤ × ZMod 4 × ZMod 2) :=
    (HasAddRetract.prod_left (ZMod 4) (ZMod 2)).trans
      (HasAddRetract.prod_right ℤ (ZMod 4 × ZMod 2))
  let e1 : (Fin 1 → ZMod 4) ≃+ ZMod 4 :=
    { toFun := fun f ↦ f 0
      invFun := fun x _ ↦ x
      left_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨inferInstance, hret, (HasAddRetract.of_addEquiv e1).trans hret⟩

/-- Negative `[Nontrivial]` witness: on nontrivial carriers $\mathbb{Z}/4\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$ is not an additive retract of
$\mathbb{Z}/2\mathbb{Z}$ and `¬ HasZModSummands (ZMod 2) 4 1`. -/
theorem not_hasAddRetract_zmod_four_zmod_two :
    Nontrivial (ZMod 4) ∧ Nontrivial (ZMod 2) ∧
      ¬ HasAddRetract (ZMod 4) (ZMod 2) ∧ ¬ HasZModSummands (ZMod 2) 4 1 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot : ¬ HasAddRetract (ZMod 4) (ZMod 2) := fun h ↦ by
    have hle := ulmInvariant_le_of_hasAddRetract (p := 2) h 1
    have h4 : ulmInvariant (ZMod 4) 2 1 = 1 := ulmInvariant_zmod_four_two_one
    have h2 : ulmInvariant (ZMod 2) 2 1 = 0 := by
      simpa using ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 1
    omega
  let e1 : ZMod 4 ≃+ (Fin 1 → ZMod 4) :=
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      map_add' := fun _ _ ↦ rfl }
  refine ⟨inferInstance, inferInstance, hnot, fun hs ↦ hnot ?_⟩
  exact (HasAddRetract.of_addEquiv e1).trans hs

/-- Concrete evaluation on the infinite group $G = \mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$: $u_2(0, G) = 1$, $u_2(1, G) = 1$, and $u_2(k, G) = 0$ for $k \ge 2$. -/
theorem ulmInvariant_int_prod_zmod_four_zmod_two :
    ulmInvariant (ℤ × ZMod 4 × ZMod 2) 2 0 = 1 ∧
      ulmInvariant (ℤ × ZMod 4 × ZMod 2) 2 1 = 1 ∧
      ∀ k ≥ 2, ulmInvariant (ℤ × ZMod 4 × ZMod 2) 2 k = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinZ : Finite (AddSubgroup.torsionBy ℤ ((2 : ℕ) : ℤ)) := by
    rw [torsionBy_int_eq_bot (p := 2) (by norm_num)]; infer_instance
  have hsplit (k : ℕ) :
      ulmInvariant (ℤ × ZMod 4 × ZMod 2) 2 k =
        ulmInvariant (ZMod 4) 2 k + ulmInvariant (ZMod 2) 2 k := by
    rw [ulmInvariant_prod_of_finite_torsionBy (G := ℤ) (H := ZMod 4 × ZMod 2) k,
      ulmInvariant_int k, zero_add, ulmInvariant_prod Nat.prime_two k]
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · rw [hsplit 0, ulmInvariant_zmod_four_two_zero]
    simpa using ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 0
  · rw [hsplit 1, ulmInvariant_zmod_four_two_one]
    simpa using ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 1
  · rw [hsplit k]
    have heqv4 : ZMod 4 ≃+ ZMod (2 ^ 2) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
    have h4 : ulmInvariant (ZMod 4) 2 k = 0 := by
      rw [ulmInvariant_congr heqv4 2 k, ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 2 k]
      simp [show 2 ≠ k + 1 by omega]
    have h2 : ulmInvariant (ZMod 2) 2 k = 0 := by
      have h2' := ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 k
      have hne : k ≠ 0 := by omega
      simpa [hne] using h2'
    omega

/-- Concrete evaluation on the infinite group $G = \mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$: `pPrimarySummandCount G 2 = 2`. -/
theorem pPrimarySummandCount_int_prod_zmod_four_zmod_two :
    pPrimarySummandCount (ℤ × ZMod 4 × ZMod 2) 2 = 2 := by
  obtain ⟨h0, h1, hge⟩ := ulmInvariant_int_prod_zmod_four_zmod_two
  rw [pPrimarySummandCount_eq_sum_range_of_vanishing hge, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1]

end AddCommGroup

end

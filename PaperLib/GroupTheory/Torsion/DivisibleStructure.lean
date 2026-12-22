module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.Algebra.Module.Injective
public import TauCeti.Data.Nat.Prime.Basic

import Mathlib.Algebra.Category.Grp.Injective

/-!
# Baer Splitting and the Structure Theorem for Divisible Abelian Groups

This module establishes Baer's criterion for divisible additive commutative groups over
$\mathbb{Z}$, constructs direct-summand retractions and product-quotient isomorphisms for divisible
additive subgroups, proves divisibility permanence for direct sums, $p$-divisible $p$-groups,
torsion subgroups, and primary components, and derives the complete structure theorem decomposing
every divisible additive commutative group into Prüfer $p$-groups $\mathbb{Z}(p^\infty)$ and copies
of $\mathbb{Q}$.

## Main declarations
- `PaperLib.AddCommGroup.IsDivisible.baer_int`: Baer's criterion over $\mathbb{Z}$ from
  `PaperLib.AddCommGroup.IsDivisible` (delegating to Mathlib's `Module.Baer.of_isDivisibleBy`).
- `AddSubgroup.divisibleRetraction`, `AddSubgroup.isCompl_ker_divisibleRetraction`,
  `AddSubgroup.divisibleProdQuotientEquiv`: additive retraction onto a divisible subgroup $H \le A$,
  direct-summand complement $\ker r$, and explicit isomorphism $A \simeq^+ H \times (A / H)$.
- `DFinsupp.instIsDivisibleBy`, `DirectSum.instIsDivisibleBy`, `DirectSum.instIsDivisible`:
  divisibility of finitely supported direct sums.
- `PaperLib.AddCommGroup.isDivisible_of_isAddPGroup`, `AddCommGroup.instIsDivisibleTorsion`,
  `AddCommGroup.instIsDivisiblePrimaryComponent`, `AddCommGroup.instIsDivisibleQuotient`:
  divisibility of $p$-divisible $p$-groups, torsion subgroups, primary components, and quotients.
- `AddCommGroup.ratModuleOfDivisibleTorsionFree`,
  `AddCommGroup.ratModuleOfIsDivisibleTorsionFree`, `AddCommGroup.DivisibleTorsionFreeRatIndex`,
  `AddCommGroup.ratDirectSumEquivOfBasis`, `AddCommGroup.divisibleTorsionFreeEquivRatDirectSum`:
  canonical $\mathbb{Q}$-vector space structure and $\mathbb{Q}$-basis direct-sum isomorphism on
  torsion-free divisible abelian groups.
- `AddCommGroup.IsPDivisibleTower`, `Rat.pruferStdTower`, `Rat.pruferTowerHom`,
  `AddCommGroup.exists_isPDivisibleTower`, `AddCommGroup.pruferDirectSumEquivOfBasis`,
  `AddCommGroup.divisiblePGroupEquiv`: compatible $p$-divisible towers, Prüfer tower homomorphisms,
  and Prüfer direct-sum isomorphisms for $p$-divisible $p$-groups.
- `AddCommGroup.divisibleStructureEquiv`, `PaperLib.AddCommGroup.IsDivisible.structureEquiv`: global
  classification isomorphism
  $D \simeq^+ (\bigoplus_{p \in \mathbb{P}} \bigoplus_{\kappa_p} \mathbb{Z}(p^\infty)) \times
  (\bigoplus_{\kappa_0} \mathbb{Q})$.
-/
open scoped DirectSum

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup PaperLib.MulEquiv PaperLib.GroupTheory.Torsion

/-! ### Baer's Criterion and Direct-Summand Splitting of Divisible Subgroups -/

section BaerAndSplitting
/-- Every divisible additive commutative group `D` (`[PaperLib.AddCommGroup.IsDivisible D]`)
satisfies Baer's criterion over $\mathbb{Z}$. -/
theorem PaperLib.AddCommGroup.IsDivisible.baer_int (D : Type*) [AddCommGroup D]
    [hD : PaperLib.AddCommGroup.IsDivisible D] : Module.Baer ℤ D :=
  have : IsDivisibleBy D ℕ := (PaperLib.AddCommGroup.isDivisible_iff_divisibleByNat D).mp hD
  Module.Baer.of_isDivisibleBy D
namespace AddSubgroup
open PaperLib.AddCommGroup PaperLib.AddSubgroup
variable {A : Type*} [AddCommGroup A]

/-- Existence of an additive retraction $r : A \to^+ H$ extending $\mathrm{id}_H$ along
$H \hookrightarrow A$ for any divisible additive subgroup $H \le A$. -/
theorem exists_divisibleRetraction (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    ∃ r : A →+ H, r.comp H.subtype = AddMonoidHom.id H :=
  (PaperLib.AddCommGroup.IsDivisible.baer_int H).extension_property_addMonoidHom
    H.subtype H.subtype_injective (AddMonoidHom.id H)

/-- Chosen additive retraction $r : A \to^+ H$ extending $\mathrm{id}_H$ along $H \hookrightarrow A$
for any divisible additive subgroup $H \le A$. -/
noncomputable def divisibleRetraction (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
  A →+ H :=
  (exists_divisibleRetraction H).choose

/-- Definitional unfolding of `AddSubgroup.divisibleRetraction`. -/
lemma divisibleRetraction_def (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    divisibleRetraction H = (exists_divisibleRetraction H).choose := rfl

/-- Defining extension identity `(divisibleRetraction H).comp H.subtype = AddMonoidHom.id H`. -/
theorem divisibleRetraction_comp_subtype (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    (divisibleRetraction H).comp H.subtype = AddMonoidHom.id H :=
  (exists_divisibleRetraction H).choose_spec

/-- `AddSubgroup.divisibleRetraction H` acts as the identity on elements of $H$. -/
@[simp, grind =]
theorem divisibleRetraction_coe (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] (h : H) :
    divisibleRetraction H (h : A) = h :=
  DFunLike.congr_fun (divisibleRetraction_comp_subtype H) h

/-- `AddSubgroup.divisibleRetraction` is idempotent along the subgroup coercion. -/
theorem divisibleRetraction_idem (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] (a : A) :
    divisibleRetraction H (divisibleRetraction H a : A) = divisibleRetraction H a :=
  divisibleRetraction_coe H (divisibleRetraction H a)

/-- Subtracting `divisibleRetraction H a` sends $a \in A$ into `(divisibleRetraction H).ker`. -/
theorem sub_divisibleRetraction_mem_ker (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H]
  (a : A) :
    a - (divisibleRetraction H a : A) ∈ (divisibleRetraction H).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, divisibleRetraction_coe, sub_self]

/-- A divisible subgroup $H \le A$ intersects the kernel of `H.divisibleRetraction` trivially. -/
@[simp, grind =]
theorem inf_ker_divisibleRetraction (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    H ⊓ (divisibleRetraction H).ker = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦
    congrArg Subtype.val ((divisibleRetraction_coe H ⟨x, hx.1⟩).symm.trans hx.2)

/-- A divisible subgroup $H \le A$ and the kernel of `H.divisibleRetraction` span $A$. -/
@[simp, grind =]
theorem sup_ker_divisibleRetraction (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    H ⊔ (divisibleRetraction H).ker = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ AddSubgroup.mem_sup.mpr ⟨(divisibleRetraction H a : A),
    (divisibleRetraction H a).property, a - (divisibleRetraction H a : A),
    sub_divisibleRetraction_mem_ker H a, add_sub_cancel _ _⟩

/-- Every divisible subgroup $H \le A$ is complemented by `(divisibleRetraction H).ker`. -/
theorem isCompl_ker_divisibleRetraction (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    IsCompl H (divisibleRetraction H).ker :=
  ⟨disjoint_iff.mpr (inf_ker_divisibleRetraction H),
    codisjoint_iff.mpr (sup_ker_divisibleRetraction H)⟩

/-- Additive section $A \mathbin{/} H \to^+ A$ sending $a + H \mapsto a - r(a)$ associated to
`AddSubgroup.divisibleRetraction H`. -/
noncomputable def divisibleQuotientSection (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible
  H] :
    A ⧸ H →+ A :=
  QuotientAddGroup.lift H (AddMonoidHom.id A - H.subtype.comp (divisibleRetraction H)) fun x hx ↦ by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, H.subtype_apply]
    change x - (divisibleRetraction H (⟨x, hx⟩ : H) : A) = 0
    rw [divisibleRetraction_coe, sub_self]

/-- Evaluation of `AddSubgroup.divisibleQuotientSection` on a quotient class $a + H$. -/
@[simp, grind =]
theorem divisibleQuotientSection_mk (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] (a :
  A) :
    divisibleQuotientSection H (QuotientAddGroup.mk a) = a - (divisibleRetraction H a : A) := rfl

/-- Explicit additive group isomorphism $A \simeq^+ H \times (A \mathbin{/} H)$ induced by
`AddSubgroup.divisibleRetraction` for any divisible subgroup $H \le A$, sending
$a \mapsto (r(a), a + H)$ with inverse $(h, a + H) \mapsto h + (a - r(a))$. -/
noncomputable def divisibleProdQuotientEquiv (H : AddSubgroup A)
  [PaperLib.AddCommGroup.IsDivisible H] :
    A ≃+ H × (A ⧸ H) where
  toFun a := (divisibleRetraction H a, QuotientAddGroup.mk a)
  invFun p := (p.1 : A) + divisibleQuotientSection H p.2
  left_inv a := by
    change (divisibleRetraction H a : A) + divisibleQuotientSection H (QuotientAddGroup.mk a) = a
    rw [divisibleQuotientSection_mk, add_sub_cancel]
  right_inv := by
    rintro ⟨h, q⟩; obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine Prod.ext ?_ ?_
    · change divisibleRetraction H
        ((h : A) + divisibleQuotientSection H (QuotientAddGroup.mk a)) = h
      rw [divisibleQuotientSection_mk, map_add, map_sub, divisibleRetraction_coe,
        divisibleRetraction_coe, sub_self, add_zero]
    · change QuotientAddGroup.mk ((h : A) + divisibleQuotientSection H (QuotientAddGroup.mk a)) =
        (QuotientAddGroup.mk a : A ⧸ H)
      rw [divisibleQuotientSection_mk, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
        (QuotientAddGroup.eq_zero_iff _).mpr h.property,
        (QuotientAddGroup.eq_zero_iff _).mpr (divisibleRetraction H a).property, zero_add, sub_zero]
  map_add' a b := Prod.ext (map_add _ a b) (QuotientAddGroup.mk_add (N := H) a b)

/-- The underlying additive homomorphism of `AddSubgroup.divisibleProdQuotientEquiv` is the product
of `divisibleRetraction` and `QuotientAddGroup.mk'`. -/
lemma divisibleProdQuotientEquiv_def (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H] :
    (divisibleProdQuotientEquiv H).toAddMonoidHom =
      (divisibleRetraction H).prod (QuotientAddGroup.mk' H) := rfl

/-- Evaluation of `AddSubgroup.divisibleProdQuotientEquiv` on $a \in A$. -/
@[simp, grind =]
theorem divisibleProdQuotientEquiv_apply (H : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible H]
  (a : A) :
    divisibleProdQuotientEquiv H a = (divisibleRetraction H a, QuotientAddGroup.mk a) := rfl

/-- Evaluation of the inverse of `AddSubgroup.divisibleProdQuotientEquiv` on $(h, a + H)$. -/
@[simp, grind =]
theorem divisibleProdQuotientEquiv_symm_apply_mk (H : AddSubgroup A)
  [PaperLib.AddCommGroup.IsDivisible H]
    (h : H) (a : A) :
    (divisibleProdQuotientEquiv H).symm (h, QuotientAddGroup.mk a) =
      (h : A) + (a - (divisibleRetraction H a : A)) := rfl
end AddSubgroup
end BaerAndSplitting

/-! ### Divisibility Permanence: Direct Sums, $p$-Groups, Torsion, and Quotients -/

section DivisibilityPermanence
namespace DFinsupp
/-- Finitely supported dependent functions $\Pi_0 i, M_i$ of $\alpha$-divisible additive
commutative monoids are $\alpha$-divisible. -/
instance instIsDivisibleBy {ι α : Type*} [Zero α] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, SMulZeroClass α (M i)] [∀ i, IsDivisibleBy (M i) α] :
    IsDivisibleBy (Π₀ i, M i) α where
  exists_div x {a} ha := by
    classical
    choose f hf using fun i ↦ IsDivisibleBy.exists_div (x i) ha
    refine ⟨DFinsupp.mapRange (fun i m ↦ if m = 0 then (0 : M i) else f i)
      (fun _ ↦ by simp) x, ?_⟩
    ext i
    rw [DFinsupp.smul_apply, DFinsupp.mapRange_apply]
    split_ifs with h
    · rw [h, smul_zero]
    · exact hf i
end DFinsupp

namespace DirectSum
/-- Finitely supported direct sums $\bigoplus_{i \in \iota} M_i$ of $\alpha$-divisible modules over
a semiring $\alpha$ are $\alpha$-divisible. -/
instance instIsDivisibleBy {ι α : Type*} [Semiring α] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module α (M i)] [∀ i, IsDivisibleBy (M i) α] :
    IsDivisibleBy (⨁ i, M i) α :=
  inferInstanceAs (IsDivisibleBy (Π₀ i, M i) α)

/-- A direct sum $\bigoplus_{i \in \iota} D_i$ of divisible additive commutative groups is
divisible. -/
instance instIsDivisible {ι : Type*} {D : ι → Type*} [∀ i, AddCommGroup (D i)]
    [hD : ∀ i, PaperLib.AddCommGroup.IsDivisible (D i)] :
    PaperLib.AddCommGroup.IsDivisible (⨁ i, D i) :=
  have : ∀ i, IsDivisibleBy (D i) ℕ := fun i ↦
    (PaperLib.AddCommGroup.isDivisible_iff_divisibleByNat (D i)).mp (hD i)
  inferInstance
end DirectSum
namespace AddCommGroup
open PaperLib.AddCommGroup PaperLib.AddSubgroup
/-- Every $p$-divisible $p$-primary additive commutative group ($p$ prime) is $\mathbb{N}$-divisible
(`PaperLib.AddCommGroup.IsDivisible`). -/
theorem isDivisible_of_isAddPGroup {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    (hP : IsAddPGroup p P) (hdiv : ∀ x : P, ∃ y : P, p • y = x) : IsDivisible P where
  exists_nsmul_eq x n hn := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hn1 : n = 1
      · exact ⟨x, by rw [hn1, one_smul]⟩
      · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn
        have hqz : ∃ z : P, q • z = x := by
          by_cases hqp : q = p
          · subst hqp; exact hdiv x
          · obtain ⟨k, hk⟩ := hP x
            rcases (((Nat.coprime_primes hq hp).mpr hqp).pow_right k).isCoprime with ⟨a, b, hab⟩
            have hpk : ((p ^ k : ℕ) : ℤ) • x = 0 := by rwa [natCast_zsmul]
            refine ⟨a • x, ?_⟩
            calc q • (a • x)
                = (a * (q : ℤ)) • x := by rw [← natCast_zsmul, ← mul_zsmul, mul_comm]
              _ = (a * (q : ℤ) + b * ((p ^ k : ℕ) : ℤ)) • x - b • (((p ^ k : ℕ) : ℤ) • x) := by
                  rw [add_zsmul, mul_zsmul x b, add_sub_cancel_right]
              _ = x := by rw [hab, one_zsmul, hpk, smul_zero, sub_zero]
        obtain ⟨z, hz⟩ := hqz
        obtain ⟨y, hy⟩ := ih m (lt_mul_of_one_lt_left hm_pos hq.one_lt) z hm_pos
        exact ⟨y, by rw [mul_comm, mul_nsmul, hy, hz]⟩

/-- The torsion subgroup $T(D)$ of any divisible additive commutative group $D$ is divisible. -/
instance instIsDivisibleTorsion (D : Type*) [AddCommGroup D] [IsDivisible D] :
    IsDivisible (torsion D) := by
  rw [← PaperLib.AddSubgroup.divisionSubgroup_bot (M := D)]; infer_instance

/-- Explicit theorem form of divisibility of `AddCommGroup.torsion D`. -/
theorem isDivisible_torsion (D : Type*) [AddCommGroup D] [IsDivisible D] :
    IsDivisible (torsion D) := inferInstance

/-- The $p$-primary component $D[p^\infty]$ of an additive commutative group $D$ is a $p$-group. -/
theorem isAddPGroup_primaryComponent (D : Type*) [AddCommGroup D] (p : ℕ) :
    IsAddPGroup p (primaryComponent D p) :=
  fun x ↦ x.property.imp fun _ hk ↦ Subtype.ext hk

/-- In any divisible additive commutative group $D$, every $p$-primary component $D[p^\infty]$
($p > 0$) is $p$-divisible. -/
theorem exists_smul_eq_primaryComponent (D : Type*) [AddCommGroup D] [IsDivisible D]
    {p : ℕ} (hp : 0 < p) (x : primaryComponent D p) :
    ∃ y : primaryComponent D p, p • y = x := by
  obtain ⟨k, hk⟩ := x.property
  obtain ⟨y, hy⟩ := IsDivisible.exists_nsmul_eq x.val p hp
  exact ⟨⟨y, k + 1, by rw [pow_succ, mul_comm, mul_nsmul, hy, hk]⟩, Subtype.ext hy⟩

/-- For any prime $p$ (`[Fact p.Prime]`) and divisible additive commutative group $D$, the
$p$-primary component $D[p^\infty]$ is $\mathbb{N}$-divisible
  (`PaperLib.AddCommGroup.IsDivisible`). -/
instance instIsDivisiblePrimaryComponent (D : Type*) [AddCommGroup D] [IsDivisible D]
    (p : ℕ) [Fact p.Prime] : IsDivisible (primaryComponent D p) :=
  isDivisible_of_isAddPGroup (Fact.out : p.Prime) (isAddPGroup_primaryComponent D p)
    (exists_smul_eq_primaryComponent D (Fact.out : p.Prime).pos)

/-- Explicit theorem form of divisibility of `AddCommGroup.primaryComponent D p` for prime $p$. -/
theorem isDivisible_primaryComponent (D : Type*) [AddCommGroup D] [IsDivisible D]
    {p : ℕ} (hp : p.Prime) : IsDivisible (primaryComponent D p) :=
  let _ : Fact p.Prime := ⟨hp⟩; inferInstance

/-- Every quotient $D \mathbin{/} H$ of a divisible additive commutative group $D$ is divisible. -/
instance instIsDivisibleQuotient (D : Type*) [AddCommGroup D] [IsDivisible D]
    (H : AddSubgroup D) : IsDivisible (D ⧸ H) where
  exists_nsmul_eq q n hn := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := IsDivisible.exists_nsmul_eq x n hn
    exact ⟨QuotientAddGroup.mk y, (QuotientAddGroup.mk_nsmul (N := H) y n).symm⟩

/-- For any additive commutative group $D$, the quotient $D \mathbin{/} T(D)$ by its torsion
subgroup is torsion-free. -/
instance instIsAddTorsionFreeQuotientTorsion (D : Type*) [AddCommGroup D] :
    IsAddTorsionFree (D ⧸ torsion D) := by
  rw [← PaperLib.AddSubgroup.divisionSubgroup_bot (M := D)]; infer_instance
end AddCommGroup
end DivisibilityPermanence

/-! ### Rational Vector Space Structure on Torsion-Free Divisible Groups -/

section DivisibleTorsionFree
namespace AddCommGroup
open PaperLib.AddCommGroup PaperLib.AddSubgroup

private lemma nsmul_inj_of_isAddTorsionFree {V : Type*} [AddCommGroup V] [IsAddTorsionFree V]
    {n : ℕ} (hn : n ≠ 0) {x y : V} (h : n • x = n • y) : x = y :=
  eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) h

private lemma nsmul_mul_zsmul_choose_div {V : Type*} [AddCommGroup V] [IsDivisibleBy V ℕ]
    {b₁ b₂ : ℕ} (hb₁ : b₁ ≠ 0) (a : ℤ) (v : V) :
    (b₁ * b₂) • (a • (IsDivisibleBy.exists_div v hb₁).choose) = (a * (b₂ : ℤ)) • v := by
  calc (b₁ * b₂) • (a • (IsDivisibleBy.exists_div v hb₁).choose)
      = b₁ • (b₂ • (a • (IsDivisibleBy.exists_div v hb₁).choose)) := by rw [mul_comm, mul_nsmul]
    _ = b₂ • (a • v) := by
        rw [smul_comm b₁ b₂, smul_comm b₁ a, (IsDivisibleBy.exists_div v hb₁).choose_spec]
    _ = (a * (b₂ : ℤ)) • v := by rw [← natCast_zsmul, ← mul_zsmul, mul_comm]

section IsDivisibleByNat
variable (V : Type*) [AddCommGroup V] [IsAddTorsionFree V] [IsDivisibleBy V ℕ]

private lemma choose_div_unique {v w : V} {n : ℕ} (hn : n ≠ 0) (hw : n • w = v) :
    w = (IsDivisibleBy.exists_div v hn).choose :=
  nsmul_inj_of_isAddTorsionFree hn (hw.trans (IsDivisibleBy.exists_div v hn).choose_spec.symm)

private lemma zsmul_choose_div_eq_of_mul_eq {a₁ a₂ : ℤ} {b₁ b₂ : ℕ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (v : V) (heq : a₁ * (b₂ : ℤ) = a₂ * (b₁ : ℤ)) :
    a₁ • (IsDivisibleBy.exists_div v hb₁).choose =
      a₂ • (IsDivisibleBy.exists_div v hb₂).choose := by
  apply nsmul_inj_of_isAddTorsionFree (mul_ne_zero hb₁ hb₂)
  rw [nsmul_mul_zsmul_choose_div hb₁ a₁ v, mul_comm b₁ b₂,
    nsmul_mul_zsmul_choose_div hb₂ a₂ v, heq]

private lemma rat_smul_eq_of_div {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) (v : V) :
    q.num • (IsDivisibleBy.exists_div v q.den_nz).choose =
      a • (IsDivisibleBy.exists_div v hb).choose := by
  apply zsmul_choose_div_eq_of_mul_eq V q.den_nz hb v
  have hqb : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den, hq]
  exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) (Nat.cast_ne_zero.mpr hb)).mp hqb

/-- Canonical $\mathbb{Q}$-vector space structure on an $\mathbb{N}$-divisible torsion-free
additive commutative group $V$, acting by $q \cdot v := q.\mathrm{num} \cdot w$ where
$q.\mathrm{den} \cdot w = v$. -/
@[instance_reducible]
noncomputable def ratModuleOfDivisibleTorsionFree : Module ℚ V where
  smul q v := q.num • (IsDivisibleBy.exists_div v q.den_nz).choose
  one_smul v := by
    change (1 : ℚ).num • (IsDivisibleBy.exists_div v (1 : ℚ).den_nz).choose = v
    rw [Rat.num_one, one_zsmul]
    exact (choose_div_unique V (1 : ℚ).den_nz (by rw [Rat.den_one, one_nsmul])).symm
  mul_smul q₁ q₂ v := by
    change (q₁ * q₂).num • (IsDivisibleBy.exists_div v (q₁ * q₂).den_nz).choose =
      q₁.num • (IsDivisibleBy.exists_div
        (q₂.num • (IsDivisibleBy.exists_div v q₂.den_nz).choose) q₁.den_nz).choose
    have hmul : q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      rw [div_mul_div_comm]; push_cast; rfl
    have hden : q₁.den * q₂.den ≠ 0 := mul_ne_zero q₁.den_nz q₂.den_nz
    rw [rat_smul_eq_of_div V hden hmul v, mul_zsmul]
    congr 1
    apply nsmul_inj_of_isAddTorsionFree hden
    calc (q₁.den * q₂.den) • (q₂.num • (IsDivisibleBy.exists_div v hden).choose)
        = q₂.num • v := by
          rw [smul_comm, (IsDivisibleBy.exists_div v hden).choose_spec]
      _ = q₂.den • (q₂.num • (IsDivisibleBy.exists_div v q₂.den_nz).choose) := by
          rw [smul_comm, (IsDivisibleBy.exists_div v q₂.den_nz).choose_spec]
      _ = (q₁.den * q₂.den) • (IsDivisibleBy.exists_div
            (q₂.num • (IsDivisibleBy.exists_div v q₂.den_nz).choose) q₁.den_nz).choose := by
          rw [mul_nsmul, (IsDivisibleBy.exists_div _ q₁.den_nz).choose_spec]
  smul_zero q := by
    change q.num • (IsDivisibleBy.exists_div (0 : V) q.den_nz).choose = 0
    rw [(choose_div_unique V q.den_nz (nsmul_zero q.den)).symm, smul_zero]
  smul_add q v w := by
    change q.num • (IsDivisibleBy.exists_div (v + w) q.den_nz).choose =
      q.num • (IsDivisibleBy.exists_div v q.den_nz).choose +
        q.num • (IsDivisibleBy.exists_div w q.den_nz).choose
    have hadd : (IsDivisibleBy.exists_div (v + w) q.den_nz).choose =
        (IsDivisibleBy.exists_div v q.den_nz).choose +
          (IsDivisibleBy.exists_div w q.den_nz).choose :=
      (choose_div_unique V q.den_nz (by
        rw [smul_add, (IsDivisibleBy.exists_div v q.den_nz).choose_spec,
          (IsDivisibleBy.exists_div w q.den_nz).choose_spec])).symm
    rw [hadd, smul_add]
  add_smul q₁ q₂ v := by
    change (q₁ + q₂).num • (IsDivisibleBy.exists_div v (q₁ + q₂).den_nz).choose =
      q₁.num • (IsDivisibleBy.exists_div v q₁.den_nz).choose +
        q₂.num • (IsDivisibleBy.exists_div v q₂.den_nz).choose
    have hadd : q₁ + q₂ = ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
        ((q₁.den * q₂.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      rw [div_add_div _ _ (Nat.cast_ne_zero.mpr q₁.den_nz) (Nat.cast_ne_zero.mpr q₂.den_nz)]
      push_cast; ring
    have hden : q₁.den * q₂.den ≠ 0 := mul_ne_zero q₁.den_nz q₂.den_nz
    rw [rat_smul_eq_of_div V hden hadd v, add_zsmul]
    exact congrArg₂ (· + ·)
      (zsmul_choose_div_eq_of_mul_eq V hden q₁.den_nz v (by push_cast; ring))
      (zsmul_choose_div_eq_of_mul_eq V hden q₂.den_nz v (by push_cast; ring))
  zero_smul v := by
    change (0 : ℚ).num • (IsDivisibleBy.exists_div v (0 : ℚ).den_nz).choose = 0
    rw [Rat.num_zero, zero_zsmul]

/-- Explicit scalar formula for `AddCommGroup.ratModuleOfDivisibleTorsionFree`. -/
lemma ratModuleOfDivisibleTorsionFree_smul_def (q : ℚ) (v : V) :
    (let _ := ratModuleOfDivisibleTorsionFree V; q • v) =
      q.num • (IsDivisibleBy.exists_div v q.den_nz).choose := rfl

variable {V} in
/-- Under `AddCommGroup.ratModuleOfDivisibleTorsionFree V`, if $b \cdot w = v$ with $0 < b$, then
$((a : \mathbb{Q}) / b) \cdot v = a \cdot w$ independently of reducedness. -/
theorem ratModuleOfDivisibleTorsionFree_div_smul (a : ℤ) {b : ℕ} (hb : 0 < b) {v w : V}
    (hw : b • w = v) :
    (let _ := ratModuleOfDivisibleTorsionFree V; ((a : ℚ) / (b : ℚ)) • v) = a • w := by
  rw [ratModuleOfDivisibleTorsionFree_smul_def, rat_smul_eq_of_div V hb.ne' rfl v,
    ← choose_div_unique V hb.ne' hw]
end IsDivisibleByNat

/-- Canonical $\mathbb{Q}$-vector space structure on a torsion-free additive commutative group $V$
satisfying `[PaperLib.AddCommGroup.IsDivisible V]`. -/
@[instance_reducible]
noncomputable def ratModuleOfIsDivisibleTorsionFree (V : Type*) [AddCommGroup V]
    [IsAddTorsionFree V] [hV : IsDivisible V] : Module ℚ V :=
  have : IsDivisibleBy V ℕ := (isDivisible_iff_divisibleByNat V).mp hV
  ratModuleOfDivisibleTorsionFree V

/-- Canonical $\mathbb{Q}$-basis index type of a torsion-free divisible additive commutative group
$V$ (`[PaperLib.AddCommGroup.IsDivisible V]`). -/
noncomputable abbrev DivisibleTorsionFreeRatIndex (V : Type*) [AddCommGroup V]
    [IsAddTorsionFree V] [IsDivisible V] : Type _ :=
  @Module.Basis.ofVectorSpaceIndex ℚ V _ _ (ratModuleOfIsDivisibleTorsionFree V)

/-- Additive group isomorphism $V \simeq^+ \bigoplus_{i \in \kappa_0} \mathbb{Q}$ induced by any
$\mathbb{Q}$-basis `b : Module.Basis κ₀ ℚ V` of a $\mathbb{Q}$-vector space $V$. -/
noncomputable def ratDirectSumEquivOfBasis {κ₀ V : Type*} [DecidableEq κ₀] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis κ₀ ℚ V) : V ≃+ (⨁ _ : κ₀, ℚ) :=
  (b.repr.trans (finsuppLEquivDirectSum ℚ ℚ κ₀)).toAddEquiv

/-- Definitional unfolding of `AddCommGroup.ratDirectSumEquivOfBasis`. -/
lemma ratDirectSumEquivOfBasis_def {κ₀ V : Type*} [DecidableEq κ₀] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis κ₀ ℚ V) :
    ratDirectSumEquivOfBasis b = (b.repr.trans (finsuppLEquivDirectSum ℚ ℚ κ₀)).toAddEquiv := rfl

/-- The $i$-th coordinate of `AddCommGroup.ratDirectSumEquivOfBasis b v` is `b.repr v i`. -/
@[simp, grind =]
theorem ratDirectSumEquivOfBasis_apply {κ₀ V : Type*} [DecidableEq κ₀] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis κ₀ ℚ V) (v : V) (i : κ₀) :
    ratDirectSumEquivOfBasis b v i = b.repr v i := rfl

/-- The inverse of `AddCommGroup.ratDirectSumEquivOfBasis b` maps a single-coordinate element
`DirectSum.of _ i q` to $q \cdot b_i$. -/
@[simp, grind =]
theorem ratDirectSumEquivOfBasis_symm_of {κ₀ V : Type*} [DecidableEq κ₀] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis κ₀ ℚ V) (i : κ₀) (q : ℚ) :
    (ratDirectSumEquivOfBasis b).symm (DirectSum.of (fun _ : κ₀ ↦ ℚ) i q) = q • b i := by
  change b.repr.symm ((finsuppLEquivDirectSum ℚ ℚ κ₀).symm (DirectSum.lof ℚ κ₀ _ i q)) = q • b i
  rw [finsuppLEquivDirectSum_symm_lof, Module.Basis.repr_symm_apply,
    Finsupp.linearCombination_single]

/-- Canonical additive group isomorphism
$V \simeq^+ \bigoplus_{i \in \kappa_0} \mathbb{Q}$ for any torsion-free divisible additive
commutative group $V$, indexed by `AddCommGroup.DivisibleTorsionFreeRatIndex V`. -/
noncomputable def divisibleTorsionFreeEquivRatDirectSum (V : Type*) [AddCommGroup V]
    [IsAddTorsionFree V] [IsDivisible V] :
    V ≃+ (⨁ _ : DivisibleTorsionFreeRatIndex V, ℚ) := by
  classical
  let _ : Module ℚ V := ratModuleOfIsDivisibleTorsionFree V
  exact ratDirectSumEquivOfBasis (Module.Basis.ofVectorSpace ℚ V)
end AddCommGroup
end DivisibleTorsionFree

/-! ### Compatible $p$-Divisible Towers and Prüfer Summation Isomorphisms -/

section PruferTowersAndPGroups
/-- A sequence $u : \mathbb{N} \to P$ in an additive commutative group $P$ is a *compatible
$p$-divisible tower* if $u_0 = 0$ and $p \cdot u_{k + 1} = u_k$ for all $k \in \mathbb{N}$. -/
def AddCommGroup.IsPDivisibleTower (p : ℕ) {P : Type*} [AddCommGroup P] (u : ℕ → P) : Prop :=
  u 0 = 0 ∧ ∀ k : ℕ, p • u (k + 1) = u k

/-- A sequence $u : \mathbb{N} \to P$ is a compatible $p$-divisible tower if and only if $u_0 = 0$
and $p \cdot u_{k + 1} = u_k$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma AddCommGroup.isPDivisibleTower_iff {p : ℕ} {P : Type*} [AddCommGroup P] {u : ℕ → P} :
    AddCommGroup.IsPDivisibleTower p u ↔ u 0 = 0 ∧ ∀ k : ℕ, p • u (k + 1) = u k := Iff.rfl

/-- Level $0$ of any compatible $p$-divisible tower vanishes. -/
theorem AddCommGroup.IsPDivisibleTower.zero_eq {p : ℕ} {P : Type*} [AddCommGroup P] {u : ℕ → P}
    (hu : AddCommGroup.IsPDivisibleTower p u) : u 0 = 0 := hu.1

/-- One-step compatibility $p \cdot u_{k + 1} = u_k$ in a compatible $p$-divisible tower. -/
theorem AddCommGroup.IsPDivisibleTower.smul_succ {p : ℕ} {P : Type*} [AddCommGroup P] {u : ℕ → P}
    (hu : AddCommGroup.IsPDivisibleTower p u) (k : ℕ) : p • u (k + 1) = u k := hu.2 k

/-- In any compatible $p$-divisible tower, $p^d \cdot u_{k + d} = u_k$ for all
$k, d \in \mathbb{N}$. -/
theorem AddCommGroup.IsPDivisibleTower.pow_smul_add {p : ℕ} {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) (k d : ℕ) :
    (p ^ d) • u (k + d) = u k := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_nsmul, ← add_assoc, hu.2 (k + d), ih]

/-- Every level $u_k$ of a compatible $p$-divisible tower is annihilated by $p^k$. -/
theorem AddCommGroup.IsPDivisibleTower.pow_smul_eq_zero {p : ℕ} {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) (k : ℕ) :
    (p ^ k) • u k = 0 := by
  simpa [hu.1] using hu.pow_smul_add 0 k

/-- Standard compatible $p$-divisible generator tower $k \mapsto (1 / p^k) + \mathbb{Z}$ in
`Rat.PruferGroup p` for a prime $p$. -/
noncomputable def Rat.pruferStdTower {p : ℕ} (hp : p.Prime) (k : ℕ) : Rat.PruferGroup p :=
  Rat.pruferQuotientMk p ⟨((p : ℚ) ^ k)⁻¹, Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩

/-- Definitional unfolding of `Rat.pruferStdTower hp k`. -/
lemma Rat.pruferStdTower_def {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Rat.pruferStdTower hp k =
      Rat.pruferQuotientMk p ⟨((p : ℚ) ^ k)⁻¹,
        Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩ := rfl

/-- `Rat.pruferStdTower hp` is a compatible $p$-divisible tower in `Rat.PruferGroup p`. -/
theorem Rat.isPDivisibleTower_pruferStdTower {p : ℕ} (hp : p.Prime) :
    AddCommGroup.IsPDivisibleTower p (Rat.pruferStdTower hp) := by
  rw [AddCommGroup.isPDivisibleTower_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [Rat.pruferStdTower_def, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by simp⟩
  · rw [Rat.pruferStdTower_def, Rat.pruferStdTower_def, ← map_nsmul]
    congr 1; ext
    rw [AddSubmonoidClass.coe_nsmul, Subtype.coe_mk, Subtype.coe_mk, nsmul_eq_mul, pow_succ',
      mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]

/-- Level $1$ of `Rat.pruferStdTower hp` is nonzero in `Rat.PruferGroup p`. -/
theorem Rat.pruferStdTower_one_ne_zero {p : ℕ} (hp : p.Prime) :
    Rat.pruferStdTower hp 1 ≠ 0 := by
  intro h
  rw [Rat.pruferStdTower_def, Rat.pruferQuotientMk_eq_zero_iff,
    Rat.mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_one, Subtype.coe_mk, pow_one] at hn
  have hint : n * (p : ℤ) = 1 := by exact_mod_cast (show (n : ℚ) * (p : ℚ) = 1 by
    rw [hn, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)])
  have hdvd : p ∣ 1 := by
    have hdvd_abs : p ∣ (1 : ℤ).natAbs := by
      rw [← Int.natAbs_natCast p, ← hint, Int.natAbs_mul]; exact dvd_mul_left _ _
    simpa using hdvd_abs
  exact hp.ne_one (Nat.dvd_one.mp hdvd)

/-- Non-vacuity witness: there exists a nontrivial additive commutative group carrying a non-zero
compatible $2$-divisible tower. -/
theorem AddCommGroup.exists_isPDivisibleTower_witness :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Nontrivial P) (u : ℕ → P),
      u 1 ≠ 0 ∧ AddCommGroup.IsPDivisibleTower 2 u :=
  ⟨Rat.PruferGroup 2, inferInstance, Rat.PruferGroup.nontrivial Nat.prime_two,
    Rat.pruferStdTower Nat.prime_two, Rat.pruferStdTower_one_ne_zero Nat.prime_two,
    Rat.isPDivisibleTower_pruferStdTower Nat.prime_two⟩

/-- The constant sequence $k \mapsto 1$ in $\mathbb{Z}$ is not a $2$-divisible tower. -/
theorem AddCommGroup.not_isPDivisibleTower_const_one_int :
    ¬ AddCommGroup.IsPDivisibleTower 2 (fun _ : ℕ ↦ (1 : ℤ)) := fun h ↦ one_ne_zero h.1

/-- Non-tautology witness: there exists a sequence in a nontrivial additive commutative group
failing `AddCommGroup.IsPDivisibleTower 2`. -/
theorem AddCommGroup.exists_not_isPDivisibleTower_witness :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Nontrivial P) (u : ℕ → P),
      ¬ AddCommGroup.IsPDivisibleTower 2 u :=
  ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, AddCommGroup.not_isPDivisibleTower_const_one_int⟩

private lemma tower_zsmul_well_defined {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) {a b : ℤ} {k l : ℕ}
    (hdiff : (a : ℚ) / (p : ℚ) ^ k - (b : ℚ) / (p : ℚ) ^ l ∈ AddSubgroup.zmultiples (1 : ℚ)) :
    a • u k = b • u l := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff
  rw [zsmul_one] at hn
  have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpl0 : (p : ℚ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq : (a : ℚ) / (p : ℚ) ^ k = (n : ℚ) + (b : ℚ) / (p : ℚ) ^ l := eq_add_of_sub_eq hn.symm
  have hclear :
      (a : ℚ) * (p : ℚ) ^ l = (b : ℚ) * (p : ℚ) ^ k + (n : ℚ) * ((p : ℚ) ^ k * (p : ℚ) ^ l) := by
    field_simp at hq ⊢; linarith
  have hint : a * (p : ℤ) ^ l = b * (p : ℤ) ^ k + n * (p : ℤ) ^ (k + l) := by
    rw [pow_add] at *; exact_mod_cast hclear
  calc a • u k
      = (a * (p : ℤ) ^ l) • u (k + l) := by
        rw [← hu.pow_smul_add k l, ← natCast_zsmul (u (k + l)), Nat.cast_pow, ← mul_zsmul]
    _ = b • ((p ^ k) • u (l + k)) + n • ((p ^ (k + l)) • u (0 + (k + l))) := by
        rw [hint, add_zsmul, mul_zsmul, mul_zsmul, ← Nat.cast_pow, natCast_zsmul,
          ← Nat.cast_pow, natCast_zsmul, add_comm k l, zero_add]
    _ = b • u l := by
        rw [hu.pow_smul_add l k, hu.pow_smul_add 0 (k + l), hu.1, smul_zero, add_zero]

/-- Auxiliary additive homomorphism $\mathbb{Z}[1/p] \to^+ P$ induced by a compatible
$p$-divisible tower $u : \mathbb{N} \to P$ ($p$ prime). -/
noncomputable def Rat.invPrimeTowerHom {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) : Rat.addSubgroupInvPrime p →+ P where
  toFun x :=
    let hx := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp x.property
    hx.choose • u hx.choose_spec.choose
  map_zero' := by
    let h0 := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp
      (0 : Rat.addSubgroupInvPrime p).property
    simpa using tower_zsmul_well_defined hp hu (a := h0.choose) (b := 0)
      (k := h0.choose_spec.choose) (l := 0) (by rw [← h0.choose_spec.choose_spec]; simp)
  map_add' x y := by
    let hx := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp x.property
    let hy := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp y.property
    let hxy := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp (x + y).property
    let a := hx.choose; let kx := hx.choose_spec.choose
    let b := hy.choose; let ky := hy.choose_spec.choose
    have hsum_q : ((x + y : Rat.addSubgroupInvPrime p) : ℚ) =
        ((a * (p : ℤ) ^ ky + b * (p : ℤ) ^ kx : ℤ) : ℚ) / (p : ℚ) ^ (kx + ky) := by
      rw [AddSubgroup.coe_add, hx.choose_spec.choose_spec, hy.choose_spec.choose_spec,
        div_add_div _ _ (pow_ne_zero kx (Nat.cast_ne_zero.mpr hp.ne_zero))
          (pow_ne_zero ky (Nat.cast_ne_zero.mpr hp.ne_zero)), pow_add]
      push_cast; ring
    have h1 : hxy.choose • u hxy.choose_spec.choose =
        (a * (p : ℤ) ^ ky + b * (p : ℤ) ^ kx) • u (kx + ky) :=
      tower_zsmul_well_defined hp hu
        (by rw [← hxy.choose_spec.choose_spec, ← hsum_q, sub_self]; exact zero_mem _)
    change hxy.choose • u hxy.choose_spec.choose = a • u kx + b • u ky
    rw [h1, add_zsmul]
    exact congrArg₂ (· + ·)
      (by rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul, hu.pow_smul_add kx ky])
      (by rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul, add_comm kx ky, hu.pow_smul_add ky kx])

/-- Well-defined additive homomorphism $\tau_u : \mathbb{Z}(p^\infty) \to^+ P$ associated to a
compatible $p$-divisible tower $u : \mathbb{N} \to P$ ($p$ prime), sending $(a / p^k) + \mathbb{Z}$
to $a \cdot u_k$. -/
noncomputable def Rat.pruferTowerHom {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) : Rat.PruferGroup p →+ P :=
  QuotientAddGroup.lift (Rat.intSubgroupInInvPrimes {p}) (Rat.invPrimeTowerHom hp hu) fun x hx ↦ by
    rw [AddMonoidHom.mem_ker]
    let h := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp x.property
    change h.choose • u h.choose_spec.choose = 0
    simpa using tower_zsmul_well_defined hp hu (a := h.choose) (b := 0)
      (k := h.choose_spec.choose) (l := 0)
      (by rw [← h.choose_spec.choose_spec, Int.cast_zero, zero_div, sub_zero]; exact hx)

/-- Evaluation formula for `Rat.pruferTowerHom` on a quotient class represented as $a / p^k$. -/
lemma Rat.pruferTowerHom_def {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) (x : Rat.addSubgroupInvPrime p)
    {a : ℤ} {k : ℕ} (hx : (x : ℚ) = (a : ℚ) / (p : ℚ) ^ k) :
    Rat.pruferTowerHom hp hu (Rat.pruferQuotientMk p x) = a • u k := by
  let h := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp x.property
  change h.choose • u h.choose_spec.choose = a • u k
  exact tower_zsmul_well_defined hp hu
    (by rw [← h.choose_spec.choose_spec, hx, sub_self]; exact zero_mem _)

/-- `Rat.pruferTowerHom` sends the quotient class of $a / p^k$ to $a \cdot u_k$. -/
@[simp, grind =]
theorem Rat.pruferTowerHom_mk_div_pow {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) (a : ℤ) (k : ℕ)
    (hmem : (a : ℚ) / (p : ℚ) ^ k ∈ Rat.addSubgroupInvPrime p) :
    Rat.pruferTowerHom hp hu (Rat.pruferQuotientMk p ⟨(a : ℚ) / (p : ℚ) ^ k, hmem⟩) =
      a • u k :=
  Rat.pruferTowerHom_def hp hu _ rfl

/-- `Rat.pruferTowerHom` sends the $k$-th standard Prüfer tower generator to $u_k$. -/
@[simp, grind =]
theorem Rat.pruferTowerHom_pruferStdTower_apply {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    {u : ℕ → P} (hu : AddCommGroup.IsPDivisibleTower p u) (k : ℕ) :
    Rat.pruferTowerHom hp hu (Rat.pruferStdTower hp k) = u k := by
  rw [Rat.pruferStdTower_def]
  have hq : (((p : ℚ) ^ k)⁻¹ : ℚ) = ((1 : ℤ) : ℚ) / (p : ℚ) ^ k := by simp [one_div]
  rw [Rat.pruferTowerHom_def hp hu _ hq, one_zsmul]
namespace AddCommGroup
open PaperLib.AddCommGroup PaperLib.AddSubgroup
/-- In any $p$-divisible additive commutative group $P$, every element $b_0 \in P$ with
$p \cdot b_0 = 0$ lifts to a compatible $p$-divisible tower $u : \mathbb{N} \to P$ with
$u_0 = 0$ and $u_1 = b_0$. -/
theorem exists_isPDivisibleTower {p : ℕ} {P : Type*} [AddCommGroup P]
    (hdiv : ∀ x : P, ∃ y : P, p • y = x) {b₀ : P} (hb₀ : p • b₀ = 0) :
    ∃ u : ℕ → P, IsPDivisibleTower p u ∧ u 1 = b₀ := by
  choose f hf using hdiv
  let u : ℕ → P := fun k ↦ match k with | 0 => 0 | n + 1 => f^[n] b₀
  refine ⟨u, ⟨rfl, fun k ↦ ?_⟩, rfl⟩
  cases k with
  | zero => exact hb₀
  | succ n => change p • (f^[n + 1] b₀) = f^[n] b₀; rw [Function.iterate_succ_apply']; exact hf _

private lemma exists_pow_smul_ne_zero_and_mem_pSocle {p : ℕ} {M : Type*} [AddCommGroup M]
    (hM : IsAddPGroup p M) {x : M} (hx : x ≠ 0) :
    ∃ s : ℕ, (p ^ s) • x ≠ 0 ∧ p • ((p ^ s) • x) = 0 := by
  suffices h : ∀ r : ℕ, (p ^ r) • x = 0 → ∃ s : ℕ, (p ^ s) • x ≠ 0 ∧ p • ((p ^ s) • x) = 0 by
    obtain ⟨r, hr⟩ := hM x; exact h r hr
  intro r; induction r with
  | zero => intro h0; rw [pow_zero, one_smul] at h0; exact (hx h0).elim
  | succ r ih =>
    intro hsucc
    by_cases hpr : (p ^ r) • x = 0
    · exact ih hpr
    · exact ⟨r, hpr, by rwa [← mul_nsmul, ← pow_succ]⟩

private lemma pruferGroup_eq_mk_div_prime_of_nsmul_eq_zero {p : ℕ} (hp : p.Prime)
    {z : Rat.PruferGroup p} (hz : p • z = 0) :
    ∃ m : ℕ, m < p ∧ z = Rat.pruferQuotientMk p
      ⟨(m : ℚ) / (p : ℚ), by
        simpa [div_eq_mul_inv] using (Rat.subringInvPrime p).mul_mem (natCast_mem _ m)
          (by simpa using Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp 1)⟩ := by
  obtain ⟨⟨q, hq⟩, rfl⟩ := Rat.pruferQuotientMk_surjective p z
  rw [← map_nsmul, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff] at hz
  obtain ⟨n, hn⟩ := hz
  rw [zsmul_one, AddSubmonoidClass.coe_nsmul, Subtype.coe_mk, nsmul_eq_mul] at hn
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqn : q = (n : ℚ) / (p : ℚ) := (eq_div_iff hp0).mpr (by rw [mul_comm]; exact hn.symm)
  have hpz0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let m : ℕ := (n % (p : ℤ)).toNat
  have hm_lt : m < p := by
    have hlt := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hp.pos)
    have hnonneg := Int.emod_nonneg n hpz0; omega
  refine ⟨m, hm_lt, ?_⟩
  rw [← sub_eq_zero, ← map_sub, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff]
  refine ⟨n / (p : ℤ), ?_⟩
  rw [zsmul_one, AddSubgroup.coe_sub, Subtype.coe_mk, Subtype.coe_mk, hqn]
  have hdivmod : (m : ℤ) + (p : ℤ) * (n / (p : ℤ)) = n := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hpz0)]; exact Int.emod_add_mul_ediv n (p : ℤ)
  have hdivmod_q : (m : ℚ) + (p : ℚ) * ((n / (p : ℤ) : ℤ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hdivmod
  field_simp; linarith

section PSocleBasis
attribute [local instance] AddCommGroup.instModuleZModPSocle

private lemma coe_pSocle_sum {P : Type*} [AddCommGroup P] {p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → pSocle P p) : ((∑ i ∈ s, f i : pSocle P p) : P) = ∑ i ∈ s, (f i : P) :=
  map_sum (pSocle P p).subtype f s

/-- For a $p$-primary additive commutative group $P$ ($p$ prime), any
$(\mathbb{Z}/p\mathbb{Z})$-basis $b : \iota \to P[p]$ lifted to compatible $p$-divisible towers
$u_i$ with $u_{i, 1} = b_i$ induces a bijective summation homomorphism
$\Psi_b : \bigoplus_{i \in \iota} \mathbb{Z}(p^\infty) \to^+ P$. -/
theorem bijective_toAddMonoid_pruferTowerHom {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    (hP : IsAddPGroup p P) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι (ZMod p) (pSocle P p))
    {u : ι → ℕ → P} (hu : ∀ i, IsPDivisibleTower p (u i)) (hu1 : ∀ i, u i 1 = (b i).val) :
    Function.Bijective (DirectSum.toAddMonoid fun i ↦ Rat.pruferTowerHom hp (hu i)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let Ψ := DirectSum.toAddMonoid fun i ↦ Rat.pruferTowerHom hp (hu i)
  have hP_sum : IsAddPGroup p (⨁ _ : ι, Rat.PruferGroup p) := fun c ↦ by
    choose k hk using fun i ↦ Rat.PruferGroup.exists_pow_smul_eq_zero hp (c i)
    refine ⟨c.support.sup k, ?_⟩
    ext i; change (p ^ c.support.sup k) • c i = 0
    by_cases hi : i ∈ c.support
    · obtain ⟨d, hd⟩ := pow_dvd_pow p (Finset.le_sup hi)
      rw [hd, mul_comm, mul_nsmul', hk i, smul_zero]
    · rw [not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hi), smul_zero]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro c hc; by_contra hc0
    obtain ⟨s, hcs_ne, hcs_p⟩ := exists_pow_smul_ne_zero_and_mem_pSocle hP_sum hc0
    let d := (p ^ s) • c
    have hd_ker : Ψ d = 0 := by dsimp [d]; rw [map_nsmul, hc, smul_zero]
    have hd_p : ∀ i, p • d i = 0 := fun i ↦
      congrArg (fun z : ⨁ _ : ι, Rat.PruferGroup p ↦ z i) hcs_p
    choose m hm_lt hm_eq using fun i ↦ pruferGroup_eq_mk_div_prime_of_nsmul_eq_zero hp (hd_p i)
    have hd_sum : d = ∑ i ∈ d.support, DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) i (d i) :=
      (DFinsupp.sum_single (f := d)).symm
    have hΨd : Ψ d = ∑ i ∈ d.support, m i • (b i).val := by
      conv_lhs => rw [hd_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [DirectSum.toAddMonoid_of, hm_eq i]
      have hval := Rat.pruferTowerHom_mk_div_pow hp (hu i) (m i) 1 (by
        simpa [pow_one, div_eq_mul_inv] using (Rat.subringInvPrime p).mul_mem (natCast_mem _ (m i))
          (by simpa using Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp 1))
      simpa [pow_one, natCast_zsmul, hu1 i] using hval
    have hsocle_zero : ∑ i ∈ d.support, ((m i : ZMod p) • b i) = 0 := by
      apply Subtype.ext; rw [coe_pSocle_sum, ZeroMemClass.coe_zero]
      have hcoe : (∑ i ∈ d.support, (((m i : ZMod p) • b i : pSocle P p) : P)) =
          ∑ i ∈ d.support, m i • (b i).val := Finset.sum_congr rfl fun i _ ↦ by
        rw [coe_zmod_smul_pSocle, ZMod.val_natCast, Nat.mod_eq_of_lt (hm_lt i)]
      rw [hcoe, ← hΨd, hd_ker]
    have hall_zero :=
      linearIndependent_iff'.mp b.linearIndependent d.support (fun i ↦ (m i : ZMod p)) hsocle_zero
    apply hcs_ne; ext i; change d i = 0
    by_cases hi : i ∈ d.support
    · have hmi0 : m i = 0 := by
        have hv := congrArg ZMod.val (hall_zero i hi)
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (hm_lt i), ZMod.val_zero] at hv
      rw [hm_eq i, hmi0]; simp
    · exact not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hi)
  · have hu_mem_range : ∀ (i : ι) (k : ℕ), u i k ∈ Ψ.range := fun i k ↦
      ⟨DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) i (Rat.pruferStdTower hp k), by
        rw [DirectSum.toAddMonoid_of, Rat.pruferTowerHom_pruferStdTower_apply]⟩
    suffices hsurj_pow : ∀ (r : ℕ) (x : P), (p ^ r) • x = 0 → x ∈ (Ψ.range : Set P) by
      intro x; obtain ⟨r, hr⟩ := hP x; exact hsurj_pow r x hr
    intro r; induction r with
    | zero => intro x hx; rw [pow_zero, one_smul] at hx; subst hx; exact Ψ.range.zero_mem
    | succ r ih =>
      intro x hx
      have hpr_mem : (p ^ r) • x ∈ pSocle P p := by
        rw [mem_pSocle_iff, ← mul_nsmul, ← pow_succ, hx]
      let coords : ι →₀ ZMod p := b.repr ⟨(p ^ r) • x, hpr_mem⟩
      let w : P := ∑ i ∈ coords.support, (coords i).val • u i (r + 1)
      have hw_mem : w ∈ Ψ.range :=
        Ψ.range.sum_mem fun i _ ↦ Ψ.range.nsmul_mem (hu_mem_range i (r + 1)) _
      have hpr_w : (p ^ r) • w = (p ^ r) • x := by
        dsimp only [w]; rw [Finset.smul_sum]
        have hterm : ∀ i ∈ coords.support,
            (p ^ r) • ((coords i).val • u i (r + 1)) = (coords i).val • (b i).val := fun i _ ↦ by
          rw [smul_comm, add_comm r 1, (hu i).pow_smul_add 1 r, hu1 i]
        rw [Finset.sum_congr rfl hterm]
        have hlin := congrArg Subtype.val (b.linearCombination_repr ⟨(p ^ r) • x, hpr_mem⟩)
        rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_pSocle_sum] at hlin
        exact (Finset.sum_congr rfl fun i _ ↦ coe_zmod_smul_pSocle (coords i) (b i)).symm.trans hlin
      exact (add_sub_cancel w x ▸ Ψ.range.add_mem hw_mem
        (ih (x - w) (by rw [smul_sub, hpr_w, sub_self])))

/-- Summation isomorphism $\Psi_b : \bigoplus_{i \in \iota} \mathbb{Z}(p^\infty) \simeq^+ P$ for a
$p$-primary group $P$ ($p$ prime), a $(\mathbb{Z}/p\mathbb{Z})$-basis `b` of $P[p]$, and compatible
$p$-divisible towers $u_i$ lifting $b_i$. -/
noncomputable def pruferDirectSumEquivOfBasis {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    (hP : IsAddPGroup p P) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι (ZMod p) (pSocle P p))
    {u : ι → ℕ → P} (hu : ∀ i, IsPDivisibleTower p (u i)) (hu1 : ∀ i, u i 1 = (b i).val) :
    (⨁ _ : ι, Rat.PruferGroup p) ≃+ P :=
  AddEquiv.ofBijective (DirectSum.toAddMonoid fun i ↦ Rat.pruferTowerHom hp (hu i))
    (bijective_toAddMonoid_pruferTowerHom hp hP b hu hu1)

/-- The underlying additive homomorphism of `AddCommGroup.pruferDirectSumEquivOfBasis` is the
direct-sum map induced by the Prüfer tower homomorphisms. -/
lemma pruferDirectSumEquivOfBasis_def {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    (hP : IsAddPGroup p P) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι (ZMod p) (pSocle P p))
    {u : ι → ℕ → P} (hu : ∀ i, IsPDivisibleTower p (u i)) (hu1 : ∀ i, u i 1 = (b i).val) :
    (pruferDirectSumEquivOfBasis hp hP b hu hu1 : (⨁ _ : ι, Rat.PruferGroup p) →+ P) =
      DirectSum.toAddMonoid fun i ↦ Rat.pruferTowerHom hp (hu i) := rfl

/-- Evaluation of `AddCommGroup.pruferDirectSumEquivOfBasis` on a single-coordinate element
`DirectSum.of`. -/
@[simp, grind =]
theorem pruferDirectSumEquivOfBasis_of {p : ℕ} (hp : p.Prime) {P : Type*} [AddCommGroup P]
    (hP : IsAddPGroup p P) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι (ZMod p) (pSocle P p))
    {u : ι → ℕ → P} (hu : ∀ i, IsPDivisibleTower p (u i)) (hu1 : ∀ i, u i 1 = (b i).val)
    (i : ι) (z : Rat.PruferGroup p) :
    pruferDirectSumEquivOfBasis hp hP b hu hu1
      (DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) i z) = Rat.pruferTowerHom hp (hu i) z :=
  DirectSum.toAddMonoid_of (fun j ↦ Rat.pruferTowerHom hp (hu j)) i z

/-- Canonical additive isomorphism
$\bigoplus_{i \in \kappa_p} \mathbb{Z}(p^\infty) \simeq^+ P$ for any $p$-divisible $p$-primary
additive commutative group $P$ ($p$ prime), indexed by `AddCommGroup.HomocyclicSocleIndex P p`. -/
noncomputable def divisiblePGroupEquiv {p : ℕ} [Fact p.Prime] (P : Type*) [AddCommGroup P]
    (hP : IsAddPGroup p P) (hdiv : ∀ x : P, ∃ y : P, p • y = x) :
    (⨁ _ : HomocyclicSocleIndex P p, Rat.PruferGroup p) ≃+ P := by
  classical
  have hp : p.Prime := Fact.out
  let b := Module.Basis.ofVectorSpace (ZMod p) (pSocle P p)
  choose u hu hu1 using fun i : HomocyclicSocleIndex P p ↦
    exists_isPDivisibleTower hdiv (b i).property
  exact pruferDirectSumEquivOfBasis hp hP b hu hu1
end PSocleBasis
end AddCommGroup
end PruferTowersAndPGroups

/-! ### Global Structure Theorem for Divisible Abelian Groups -/

section GlobalDivisibleStructure
namespace AddCommGroup
open PaperLib.AddCommGroup PaperLib.AddSubgroup

/-- Canonical decomposition of the torsion subgroup $T(D)$ of any divisible additive commutative
group $D$ into Prüfer $p$-groups:
$T(D) \simeq^+ \bigoplus_{p \in \mathbb{P}} \bigoplus_{i \in \kappa_p} \mathbb{Z}(p^\infty)$. -/
noncomputable def divisibleTorsionEquiv (D : Type*) [AddCommGroup D] [IsDivisible D] :
    torsion D ≃+
      (⨁ p : Nat.Primes, ⨁ _ : HomocyclicSocleIndex (primaryComponent D p.val) p.val,
        Rat.PruferGroup p.val) :=
  (primaryDirectSumEquivTorsion D).symm.trans <|
    DFinsupp.mapRange.addEquiv fun p : Nat.Primes ↦
      (divisiblePGroupEquiv (primaryComponent D p.val) (isAddPGroup_primaryComponent D p.val)
        (exists_smul_eq_primaryComponent D p.property.pos)).symm

/-- **Structure theorem for divisible abelian groups**: every divisible additive commutative group
$D$ (`[PaperLib.AddCommGroup.IsDivisible D]`, automatically covering `[IsDivisibleBy D ℕ]`)
decomposes canonically as
$D \simeq^+ (\bigoplus_{p \in \mathbb{P}} \bigoplus_{i \in \kappa_p} \mathbb{Z}(p^\infty)) \times
(\bigoplus_{j \in \kappa_0} \mathbb{Q})$, where $\kappa_p$ indexes a
$(\mathbb{Z}/p\mathbb{Z})$-basis of $D[p^\infty][p]$ and $\kappa_0$ indexes a $\mathbb{Q}$-basis of
$D / T(D)$. -/
noncomputable def divisibleStructureEquiv (D : Type*) [AddCommGroup D] [IsDivisible D] :
    D ≃+
      (⨁ p : Nat.Primes, ⨁ _ : HomocyclicSocleIndex (primaryComponent D p.val) p.val,
        Rat.PruferGroup p.val) ×
        (⨁ _ : DivisibleTorsionFreeRatIndex (D ⧸ torsion D), ℚ) :=
  ((torsion D).divisibleProdQuotientEquiv).trans <|
    AddEquiv.prodCongr (divisibleTorsionEquiv D)
      (divisibleTorsionFreeEquivRatDirectSum (D ⧸ torsion D))

/-- Definitional unfolding of `AddCommGroup.divisibleStructureEquiv`. -/
lemma divisibleStructureEquiv_def (D : Type*) [AddCommGroup D] [IsDivisible D] :
    divisibleStructureEquiv D =
      ((torsion D).divisibleProdQuotientEquiv).trans
        (AddEquiv.prodCongr (divisibleTorsionEquiv D)
          (divisibleTorsionFreeEquivRatDirectSum (D ⧸ torsion D))) := rfl

/-- The first (torsion) component of `AddCommGroup.divisibleStructureEquiv D x`. -/
@[simp, grind =]
theorem divisibleStructureEquiv_fst_apply (D : Type*) [AddCommGroup D] [IsDivisible D] (x : D) :
    (divisibleStructureEquiv D x).1 =
      divisibleTorsionEquiv D ((torsion D).divisibleRetraction x) := rfl

/-- The second (torsion-free) component of `AddCommGroup.divisibleStructureEquiv D x`. -/
@[simp, grind =]
theorem divisibleStructureEquiv_snd_apply (D : Type*) [AddCommGroup D] [IsDivisible D] (x : D) :
    (divisibleStructureEquiv D x).2 =
      divisibleTorsionFreeEquivRatDirectSum (D ⧸ torsion D) (QuotientAddGroup.mk x) := rfl

/-- Dot-notation projection for `AddCommGroup.divisibleStructureEquiv` from an explicit
`PaperLib.AddCommGroup.IsDivisible D` proof. -/
noncomputable def IsDivisible.structureEquiv {D : Type*} [AddCommGroup D] (hD : IsDivisible D) :
    D ≃+
      (⨁ p : Nat.Primes, ⨁ _ : HomocyclicSocleIndex (primaryComponent D p.val) p.val,
        Rat.PruferGroup p.val) ×
        (⨁ _ : DivisibleTorsionFreeRatIndex (D ⧸ torsion D), ℚ) :=
  @divisibleStructureEquiv D _ hD
end AddCommGroup
end GlobalDivisibleStructure

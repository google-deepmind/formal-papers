module

public import PaperLib.GroupTheory.ExteriorPower.Wedge2
public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.FiniteAbelian.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.GroupTheory.SpecificGroups.Cyclic.ElementaryDivisors
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Miller's Isomorphism and Schur Multipliers of Commutative Groups

For any multiplicative commutative group $A$, C. Miller (1952) proved that the homological Schur
multiplier $M(A) = H_2(A, \mathbb{Z})$ (`Group.SchurMultiplier A`) is canonically isomorphic to the
multiplicative second exterior power $\Lambda^2 A$ (`Wedge2 A`), characteristic-free (including at
$p = 2$ and for infinite commutative groups). We establish:

1. **Miller's characteristic-free isomorphism** (`Wedge2.toSchurMultiplier`,
   `Wedge2.schurMultiplierAddEquiv`, `Group.SchurMultiplier.subsingleton_of_isCyclic`): the
   antisymmetrized $2$-cycle $[a \mid b] - [b \mid a]$ (`Wedge2.antisymCycle`) induces an additive
   bijection $\Lambda^2 A \xrightarrow{\sim} M(A)$ via projective $\mathbb{Z}$-module splitting of
   $\mathrm{im}(\partial_2)$ (`Submodule.free_of_isPrincipalIdealRing`) on $F(A) / [F(A), R]$ and an
   upper-triangular Heisenberg central extension (`TauCeti.FactorSet.ofBimultiplicative`), yielding
   cyclic vanishing $M(G) = 0$.
2. **Direct product and cyclic product decompositions** (`Wedge2.prodAddEquiv`,
   `Group.SchurMultiplier.prodAddEquiv`, `ZMod.tensorProductAddEquivGcd`,
   `Wedge2.piMultiplicativeZModAddEquiv`, `Group.SchurMultiplier.piMultiplicativeZModAddEquiv`):
   Künneth–Miller decompositions for $A \times B$, $\mathbb{Z}/m\mathbb{Z} \otimes_{\mathbb{Z}}
   \mathbb{Z}/n\mathbb{Z} \simeq+ \mathbb{Z}/\gcd(m, n)\mathbb{Z}$ for all $m, n \in \mathbb{N}$,
   and $M\bigl(\prod_{i < d} \mathbb{Z}/m_i\mathbb{Z}\bigr) \simeq+ \prod_{i < d}
   (\mathbb{Z}/m_i\mathbb{Z})^i$ when $m_j \mid m_i$ ($i \le j$).
3. **Schur multipliers of finite abelian $p$-groups and refined exponent bounds**
   (`IsPGroup.existsUnique_antitone_exponents_pi_multiplicative_zmod`, `IsPGroup.abelianExponents`,
   `two_mul_sum_fin_mul_le_of_antitone`, `IsPGroup.natCard_schurMultiplier_le_rpow_refined`,
   `IsPGroup.exists_natCard_schurMultiplier_eq_pow_and_two_mul_le`,
   `IsPGroup.natCard_schurMultiplier_le_rpow_rank_mul`,
   `IsPGroup.nonempty_schurMultiplier_addEquiv_elementaryAbelian`,
   `IsPGroup.natCard_schurMultiplier_elementaryAbelian`): unique antitone invariant-factor
   decomposition, exact order $|M(G)| = p^{\sum_{i < d} i \alpha_i}$, refined pairing bound
   $2 \sum_{i < d} i \alpha_i \le (d - 1)(n - (\alpha_0 - \alpha_{d - 1}))$, rank-order bound
   $|M(G)| \le p^{(d - 1)n / 2}$, and elementary abelian exact structure
   $M((\mathbb{Z}/p\mathbb{Z})^d) \simeq+ (\mathbb{Z}/p\mathbb{Z})^{d(d - 1)/2}$.
4. **Non-vacuity witnesses** (`schurMultiplierZModFourProdTwoAddEquiv`,
   `nontrivial_schurMultiplier_zmod_four_prod_two`, `subsingleton_schurMultiplier_zmod_four`):
   $M(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) \simeq+ \mathbb{Z}/2\mathbb{Z}$ and
   $M(\mathbb{Z}/4\mathbb{Z}) = 0$.

## Main declarations

* `Wedge2.antisymChain`, `Wedge2.antisymCycle`, `Wedge2.toSchurMultiplier`,
  `Wedge2.bijective_toSchurMultiplier`, `Wedge2.schurMultiplierAddEquiv`.
* `Group.SchurMultiplier.subsingleton_of_isCyclic`,
  `Group.SchurMultiplier.instSubsingletonOfIsCyclic`.
* `Wedge2.prodAddEquiv`, `Group.SchurMultiplier.prodAddEquiv`, `ZMod.tensorProductAddEquivGcd`,
  `Wedge2.piMultiplicativeZModAddEquiv`, `Wedge2.natCard_piMultiplicativeZMod`,
  `Group.SchurMultiplier.piMultiplicativeZModAddEquiv`,
  `Group.SchurMultiplier.natCard_piMultiplicativeZMod`.
* `IsPGroup.eq_of_antitone_pi_zmod_pow_addEquiv`,
  `IsPGroup.eq_of_antitone_pi_multiplicative_zmod_pow_mulEquiv`,
  `IsPGroup.existsUnique_antitone_exponents_pi_multiplicative_zmod`, `IsPGroup.abelianExponents`,
  `IsPGroup.nonempty_schurMultiplier_addEquiv_pi_abelianExponents`,
  `IsPGroup.natCard_schurMultiplier_eq_pow_sum_abelianExponents`.
* `two_mul_sum_fin_mul_le_of_antitone`, `IsPGroup.two_mul_sum_abelianExponents_le`,
  `IsPGroup.natCard_schurMultiplier_le_rpow_refined`,
  `IsPGroup.exists_natCard_schurMultiplier_eq_pow_and_two_mul_le`,
  `IsPGroup.natCard_schurMultiplier_le_rpow_rank_mul`,
  `IsPGroup.natCard_schurMultiplier_le_rpow_rank_mul_of_nontrivial`,
  `IsPGroup.rank_eq_of_natCard_eq_pow_of_pow_eq_one`,
  `IsPGroup.nonempty_schurMultiplier_addEquiv_elementaryAbelian`,
  `IsPGroup.natCard_schurMultiplier_elementaryAbelian`.
* `schurMultiplierZModFourProdTwoAddEquiv`, `natCard_schurMultiplier_zmod_four_prod_two`,
  `nontrivial_schurMultiplier_zmod_four_prod_two`, `subsingleton_schurMultiplier_zmod_four`,
  `natCard_schurMultiplier_zmod_four`.
-/

public section

open Subgroup
open scoped commutatorElement TensorProduct

universe u v

/-! ## 1. Miller's Characteristic-Free Isomorphism `Group.SchurMultiplier A ≃+ Wedge2 A` -/

namespace Wedge2

section AntisymChain

variable {A : Type u}

/-- The antisymmetrized $2$-chain $[a \mid b] - [b \mid a] \in C_2(A)$ of two elements of a
type $A$. -/
noncomputable def antisymChain (a b : A) : A × A →₀ ℤ :=
  Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1

/-- Definitional expansion of `Wedge2.antisymChain`. -/
lemma antisymChain_def (a b : A) :
    antisymChain a b = Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1 := by rfl

end AntisymChain

section Antisymmetrization

variable {A : Type u} [CommGroup A]

@[simp, grind =]
theorem barD₂_antisymChain (a b : A) : Group.barD₂ A (antisymChain a b) = 0 := by
  rw [antisymChain_def, map_sub, Group.barD₂_single, Group.barD₂_single, mul_comm a b]; abel

/-- The antisymmetrized $2$-cycle $[a \mid b] - [b \mid a] \in \ker(\partial_2)$ of two elements of
a commutative group $A$. -/
noncomputable def antisymCycle (a b : A) : ↥(LinearMap.ker (Group.barD₂ A)) :=
  ⟨antisymChain a b, LinearMap.mem_ker.mpr (barD₂_antisymChain a b)⟩

/-- Definitional expansion of `Wedge2.antisymCycle`. -/
lemma antisymCycle_def (a b : A) :
    antisymCycle a b = ⟨antisymChain a b, LinearMap.mem_ker.mpr (barD₂_antisymChain a b)⟩ := by rfl

@[simp, grind =]
theorem coe_antisymCycle (a b : A) :
    (antisymCycle a b : A × A →₀ ℤ) = Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1 := by rfl

private theorem shuffle_left_eq_barD₃ (a b c : A) :
    antisymChain (a * b) c - (antisymChain a c + antisymChain b c) =
      Group.barD₃ A (-(Finsupp.single (a, b, c) 1 - Finsupp.single (a, c, b) 1 +
        Finsupp.single (c, a, b) 1)) := by
  rw [map_neg, map_add, map_sub, Group.barD₃_single, Group.barD₃_single, Group.barD₃_single]
  simp only [antisymChain_def, mul_comm c a, mul_comm c b]; abel

/-- Sending $(a, b) \in A \times A$ to the homology class of $[a \mid b] - [b \mid a]$ in $M(A)$ is
an alternating multiplicatively bilinear map. -/
theorem isAlternatingMulBilinear_mk_antisymCycle :
    IsAlternatingMulBilinear (fun a b : A ↦ Group.SchurMultiplier.mk (antisymCycle a b)) := by
  have hleft (x y z : A) : Group.SchurMultiplier.mk (antisymCycle (x * y) z) =
      Group.SchurMultiplier.mk (antisymCycle x z) +
        Group.SchurMultiplier.mk (antisymCycle y z) := by
    rw [← map_add, Group.SchurMultiplier.mk_eq_mk_iff, Submodule.coe_add]
    exact ⟨-(Finsupp.single (x, y, z) 1 - Finsupp.single (x, z, y) 1 + Finsupp.single (z, x, y) 1),
      (shuffle_left_eq_barD₃ x y z).symm⟩
  have hswap (x y : A) : Group.SchurMultiplier.mk (antisymCycle x y) =
      -Group.SchurMultiplier.mk (antisymCycle y x) := by
    rw [← map_neg]; congr 1; apply Subtype.ext
    simp only [Submodule.coe_neg, coe_antisymCycle]; abel
  refine ⟨hleft, fun a b c ↦ ?_, fun a ↦ ?_⟩
  · dsimp only; rw [hswap a (b * c), hleft b c a, hswap a b, hswap a c, neg_add_rev, add_comm]
  · dsimp only; rw [Group.SchurMultiplier.mk_eq_zero_iff, coe_antisymCycle, sub_self]
    exact zero_mem _

variable (A) in
/-- Canonical antisymmetrization homomorphism $\Lambda^2 A \to+ M(A)$ sending a pure wedge
$a \wedge b$ to the homology class of $[a \mid b] - [b \mid a] \in \ker(\partial_2)$. -/
noncomputable def toSchurMultiplier : Wedge2 A →+ Group.SchurMultiplier A :=
  Wedge2.lift (fun a b ↦ Group.SchurMultiplier.mk (antisymCycle a b))
    isAlternatingMulBilinear_mk_antisymCycle

variable (A) in
/-- Definitional expansion of `Wedge2.toSchurMultiplier`. -/
lemma toSchurMultiplier_def :
    toSchurMultiplier A =
      Wedge2.lift (fun a b ↦ Group.SchurMultiplier.mk (antisymCycle a b))
        isAlternatingMulBilinear_mk_antisymCycle := by rfl

@[simp, grind =]
theorem toSchurMultiplier_wedge2 (a b : A) :
    toSchurMultiplier A (wedge2 a b) = Group.SchurMultiplier.mk (antisymCycle a b) :=
  Wedge2.lift_wedge2 _ _ a b

end Antisymmetrization

section MillerProof

attribute [local instance] TauCeti.trivialMulDistribMulAction

private theorem exists_barD₂_range_retraction (G : Type u) [Group G] :
    ∃ (πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G),
      (∀ z : ↥(LinearMap.ker (Group.barD₂ G)), πRetr z.val = Group.SchurMultiplier.mk z) ∧
      (∀ y : G × G × G →₀ ℤ, πRetr (Group.barD₃ G y) = 0) ∧
      πRetr (Finsupp.single (1, 1) 1) = 0 := by
  let R₂ := LinearMap.range (Group.barD₂ G)
  have : Module.Free ℤ ↥R₂ := R₂.free_of_isPrincipalIdealRing
  obtain ⟨σ₀, hσ₀⟩ := (Module.Projective.iff_split_of_projective (Group.barD₂ G).rangeRestrict
    (LinearMap.surjective_rangeRestrict (Group.barD₂ G))).mp Module.Projective.of_free
  have hbarD₂_σ₀ (x : R₂) : Group.barD₂ G (σ₀ x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ₀ x)
  have hone_mem : Finsupp.single (1 : G) (1 : ℤ) ∈ R₂ := ⟨Finsupp.single (1, 1) 1, by simp⟩
  let z₀ : G × G →₀ ℤ := Finsupp.single (1, 1) 1 - σ₀ ⟨Finsupp.single 1 1, hone_mem⟩
  have hz₀ : Group.barD₂ G z₀ = 0 := by simp [z₀, hbarD₂_σ₀]
  let σ : R₂ →ₗ[ℤ] (G × G →₀ ℤ) :=
    σ₀ + (LinearMap.toSpanSingleton ℤ (G × G →₀ ℤ) z₀).comp
      ((FunLike.evalLinearMap ℤ (G →₀ ℤ) (1 : G)).comp R₂.subtype)
  have hbarD₂_σ (x : R₂) : Group.barD₂ G (σ x) = x.val := by simp [σ, hbarD₂_σ₀, hz₀]
  have hmem (w : G × G →₀ ℤ) :
      w - σ ((Group.barD₂ G).rangeRestrict w) ∈ LinearMap.ker (Group.barD₂ G) := by
    rw [LinearMap.mem_ker, map_sub, hbarD₂_σ]; exact sub_self _
  refine ⟨Group.SchurMultiplier.mk.comp
    ((LinearMap.id - σ.comp (Group.barD₂ G).rangeRestrict).codRestrict
      (LinearMap.ker (Group.barD₂ G)) hmem), fun z ↦ ?_, fun y ↦ ?_, ?_⟩
  · refine congrArg Group.SchurMultiplier.mk (Subtype.ext ?_)
    change z.val - σ ((Group.barD₂ G).rangeRestrict z.val) = z.val
    rw [show (Group.barD₂ G).rangeRestrict z.val = 0 from
      Subtype.ext (LinearMap.mem_ker.mp z.property), map_zero, sub_zero]
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    change Group.barD₃ G y - σ ((Group.barD₂ G).rangeRestrict (Group.barD₃ G y)) ∈ _
    rw [show (Group.barD₂ G).rangeRestrict (Group.barD₃ G y) = 0 from
      Subtype.ext (Group.barD₂_barD₃ y), map_zero, sub_zero]; exact ⟨y, rfl⟩
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    change Finsupp.single ((1 : G), (1 : G)) 1 -
      σ ((Group.barD₂ G).rangeRestrict (Finsupp.single (1, 1) 1)) ∈ _
    rw [show (Group.barD₂ G).rangeRestrict (Finsupp.single (1, 1) 1) =
      ⟨Finsupp.single 1 1, hone_mem⟩ by apply Subtype.ext; simp]
    simp [σ, z₀]

private theorem exists_centralExtension_injective_schurTransgression (G : Type u) [Group G] :
    ∃ (E : Type u) (_ : Group E) (p : E →* G) (hp : p.IsCentralExtension),
      Function.Injective hp.schurTransgression := by
  obtain ⟨πRetr, hretr_cycle, hretr_barD₃, hretr_one_one⟩ := exists_barD₂_range_retraction G
  let M : Type u := Multiplicative (Group.SchurMultiplier G)
  let α₀ : TauCeti.FactorSet G M :=
    { toFun p := Multiplicative.ofAdd (πRetr (Finsupp.single p 1))
      isMulCocycle₂' g h j := by
        rw [TauCeti.trivialMulDistribMulAction_smul]; apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        have h0 := hretr_barD₃ (Finsupp.single (g, h, j) 1)
        rw [Group.barD₃_single, map_sub, map_add, map_sub] at h0
        exact sub_eq_zero.mp (by rw [← neg_zero, ← h0]; abel)
      map_one_one' := by
        change Multiplicative.ofAdd (πRetr (Finsupp.single (1, 1) 1)) = 1
        rw [hretr_one_one, ofAdd_zero] }
  let pHom : α₀.Extension →* G := TauCeti.FactorSet.rightHom α₀
  have hpHom : pHom.IsCentralExtension := ⟨TauCeti.FactorSet.rightHom_surjective α₀, by
    rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
    exact α₀.range_inl_le_center_iff.mpr TauCeti.trivialMulDistribMulAction_smul⟩
  refine ⟨α₀.Extension, inferInstance, pHom, hpHom, ?_⟩
  let s₀ : G → α₀.Extension := fun g ↦ α₀.canonicalSection g
  have hs₀ : ∀ g, pHom (s₀ g) = g := fun g ↦ by simp [pHom, s₀]
  have hτ_hom (x : M) : (hpHom.schurTransgression x : α₀.Extension) =
      TauCeti.FactorSet.inl α₀ x := by
    obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
    rw [show x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) from
      Multiplicative.toAdd.injective (by simpa using hz.symm),
      hpHom.schurTransgression_ofAdd_mk hs₀ z]
    let : CommGroup ↥pHom.ker := MonoidHom.IsCentralExtension.kerCommGroup hpHom
    let inlMul : M →* ↥pHom.ker := (TauCeti.FactorSet.inl α₀).codRestrict pHom.ker fun m ↦ by
      rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]; exact ⟨m, rfl⟩
    let inlAdd : Group.SchurMultiplier G →+ Additive ↥pHom.ker :=
      { toFun a := Additive.ofMul (inlMul (Multiplicative.ofAdd a))
        map_zero' := by change Additive.ofMul (inlMul 1) = 0; rw [map_one, ofMul_one]
        map_add' a b := by
          change Additive.ofMul (inlMul (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _
          rw [map_mul, ofMul_mul] }
    have hchain : hpHom.sectionChainMap s₀ hs₀ = inlAdd.comp πRetr.toAddMonoidHom := by
      refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
      change hpHom.sectionChainMap s₀ hs₀ (Finsupp.single (g₁, g₂) 1) = _
      rw [MonoidHom.IsCentralExtension.sectionChainMap_single_one]
      apply Additive.toMul.injective; apply Subtype.ext
      rw [toMul_ofMul, MonoidHom.IsCentralExtension.coe_sectionFactor]
      have hsec := congrArg (· * (α₀.canonicalSection (g₁ * g₂))⁻¹) (α₀.canonicalSection_mul g₁ g₂)
      rwa [mul_inv_cancel_right] at hsec
    rw [DFunLike.congr_fun hchain z.val]
    change ((Additive.toMul (inlAdd (πRetr z.val)) : ↥pHom.ker) : α₀.Extension) = _
    rw [hretr_cycle z]; rfl
  exact fun x₁ x₂ h12 ↦ TauCeti.FactorSet.inl_injective α₀ (by rw [← hτ_hom x₁, ← hτ_hom x₂, h12])

private theorem schurTransgression_mem_commutator {A : Type u} [CommGroup A]
    {E : Type v} [Group E] {p : E →* A} (hp : p.IsCentralExtension)
    (m : Multiplicative (Group.SchurMultiplier A)) :
    (hp.schurTransgression m : E) ∈ commutator E := by
  rw [← Group.Abelianization.ker_of]
  change (Group.Abelianization.of : E →* Group.Abelianization E) (hp.schurTransgression m : E) = 1
  obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd m)
  rw [show m = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) from
    Multiplicative.toAdd.injective (by simpa using hz.symm)]
  let s : A → E := Function.surjInv hp.surjective
  have hs : ∀ a, p (s a) = a := Function.surjInv_eq hp.surjective
  rw [hp.schurTransgression_ofAdd_mk hs z]
  let : CommGroup ↥p.ker := MonoidHom.IsCentralExtension.kerCommGroup hp
  let abKer : Additive ↥p.ker →+ Additive (Group.Abelianization E) :=
    { toFun k := Additive.ofMul (Group.Abelianization.of ((Additive.toMul k : ↥p.ker) : E))
      map_zero' := by rw [toMul_zero, OneMemClass.coe_one, map_one, ofMul_one]
      map_add' k₁ k₂ := by rw [toMul_add, Subgroup.coe_mul, map_mul, ofMul_mul] }
  let γ : (A →₀ ℤ) →+ Additive (Group.Abelianization E) :=
    Finsupp.liftAddHom fun a : A ↦
      zmultiplesHom (Additive (Group.Abelianization E))
        (Additive.ofMul (Group.Abelianization.of (s a)))
  have hchain : abKer.comp (hp.sectionChainMap s hs) = γ.comp (Group.barD₂ A).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun ⟨a₁, a₂⟩ ↦ AddMonoidHom.ext_int ?_
    change abKer (hp.sectionChainMap s hs (Finsupp.single (a₁, a₂) 1)) =
      γ (Group.barD₂ A (Finsupp.single (a₁, a₂) 1))
    rw [MonoidHom.IsCentralExtension.sectionChainMap_single_one, Group.barD₂_single,
      map_add, map_sub]
    have hγ (a : A) : γ (Finsupp.single a 1) = Additive.ofMul (Group.Abelianization.of (s a)) := by
      simp [γ]
    rw [hγ a₂, hγ (a₁ * a₂), hγ a₁]
    have hab : abKer (Additive.ofMul (MonoidHom.IsCentralExtension.sectionFactor s hs a₁ a₂)) =
        Additive.ofMul (Group.Abelianization.of (s a₁ * s a₂ * (s (a₁ * a₂))⁻¹)) := by
      change Additive.ofMul (Group.Abelianization.of ((Additive.toMul (Additive.ofMul
        (MonoidHom.IsCentralExtension.sectionFactor s hs a₁ a₂)) : ↥p.ker) : E)) = _
      rw [toMul_ofMul, MonoidHom.IsCentralExtension.coe_sectionFactor]
    rw [hab, map_mul (Group.Abelianization.of), map_mul (Group.Abelianization.of),
      map_inv (Group.Abelianization.of), ofMul_mul, ofMul_mul, ofMul_inv]; abel
  exact Additive.ofMul.injective
    (by simpa [abKer, LinearMap.mem_ker.mp z.property] using DFunLike.congr_fun hchain z.val)

private noncomputable def upperTriangularForm (A : Type u) [CommGroup A] (lo : LinearOrder A) :
    (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] Wedge2 A := by
  let _ := lo; classical
  exact Finsupp.lsum ℤ fun a : A ↦
    LinearMap.lsmul ℤ ((A →₀ ℤ) →ₗ[ℤ] Wedge2 A) |>.flip
      (Finsupp.lsum ℤ fun b : A ↦
        LinearMap.toSpanSingleton ℤ (Wedge2 A) (if a < b then wedge2 a b else 0))

private theorem upperTriangularForm_single_single {A : Type u} [CommGroup A] (lo : LinearOrder A)
    (a b : A) (m n : ℤ) :
    let _ := lo
    have := Classical.propDecidable
    upperTriangularForm A lo (Finsupp.single a m) (Finsupp.single b n) =
      (m * n) • (if a < b then wedge2 a b else 0) := by
  let _ := lo
  classical
  simp [upperTriangularForm, mul_smul]

private theorem upperTriangularForm_sub_swap {A : Type u} [CommGroup A] (lo : LinearOrder A) :
    let πLin : (A →₀ ℤ) →ₗ[ℤ] Additive A :=
      (Finsupp.liftAddHom fun a : A ↦ zmultiplesHom (Additive A) (Additive.ofMul a)).toIntLinearMap
    ∀ u v : A →₀ ℤ,
      upperTriangularForm A lo u v - upperTriangularForm A lo v u =
        wedge2 (Additive.toMul (πLin u)) (Additive.toMul (πLin v)) := by
  let _ := lo
  classical
  intro πLin
  let lhs : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] Wedge2 A :=
    upperTriangularForm A lo - (upperTriangularForm A lo).flip
  let rhs : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] Wedge2 A :=
    { toFun u :=
        { toFun v := wedge2 (Additive.toMul (πLin u)) (Additive.toMul (πLin v))
          map_add' v₁ v₂ := by rw [map_add, toMul_add, wedge2_mul_right]
          map_smul' c v := by simp [toMul_zsmul, wedge2_zpow_right] }
      map_add' u₁ u₂ := by
        ext v; change wedge2 (Additive.toMul (πLin (u₁ + u₂))) _ = _
        rw [map_add, toMul_add, wedge2_mul_left]; rfl
      map_smul' c u := by
        ext v; change wedge2 (Additive.toMul (πLin (c • u))) _ = _
        simp [toMul_zsmul, wedge2_zpow_left] }
  have heq : lhs = rhs := Finsupp.lhom_ext fun a m ↦ Finsupp.lhom_ext fun b n ↦ by
    change upperTriangularForm A lo (Finsupp.single a m) (Finsupp.single b n) -
        upperTriangularForm A lo (Finsupp.single b n) (Finsupp.single a m) =
      wedge2 (Additive.toMul (πLin (Finsupp.single a m)))
        (Additive.toMul (πLin (Finsupp.single b n)))
    rw [upperTriangularForm_single_single, upperTriangularForm_single_single]
    have hπ (x : A) (k : ℤ) : Additive.toMul (πLin (Finsupp.single x k)) = x ^ k := by simp [πLin]
    rw [hπ a m, hπ b n, wedge2_zpow_left, wedge2_zpow_right, smul_smul, mul_comm n m]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, asymm hab]
    · simp
    · simp [hba, asymm hba, wedge2_swap a b]
  exact fun u v ↦ DFunLike.congr_fun (DFunLike.congr_fun heq u) v

private theorem exists_heisenberg_commutator_hom (A : Type u) [CommGroup A] :
    let N : Subgroup (FreeGroup A) := ⁅(⊤ : Subgroup (FreeGroup A)), FreeGroup.prod.ker⁆
    let q₀ : FreeGroup A →* FreeGroup A ⧸ N := QuotientGroup.mk' N
    ∃ φComm : ↥(commutator (FreeGroup A ⧸ N)) →* Multiplicative (Wedge2 A),
      ∀ a b : A,
        φComm ⟨⁅q₀ (FreeGroup.of a), q₀ (FreeGroup.of b)⁆,
          commutator_mem_commutator (mem_top _) (mem_top _)⟩ =
          Multiplicative.ofAdd (wedge2 a b) := by
  classical
  intro N q₀
  let lo : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let β := upperTriangularForm A lo
  let U := Multiplicative (A →₀ ℤ)
  let W := Multiplicative (Wedge2 A)
  let βMul : U →* U →* W :=
    { toFun u :=
        { toFun v := Multiplicative.ofAdd (β (Multiplicative.toAdd u) (Multiplicative.toAdd v))
          map_one' := by simp
          map_mul' v₁ v₂ := by rw [toAdd_mul, map_add, ofAdd_add] }
      map_one' := by ext v; simp
      map_mul' u₁ u₂ := MonoidHom.ext fun v ↦ by
        change Multiplicative.ofAdd (β (Multiplicative.toAdd (u₁ * u₂)) _) = _
        rw [toAdd_mul, map_add, LinearMap.add_apply, ofAdd_add]; rfl }
  let αH : TauCeti.FactorSet U W :=
    TauCeti.FactorSet.ofBimultiplicative βMul TauCeti.trivialMulDistribMulAction_smul
  let liftFree : FreeGroup A →* αH.Extension :=
    FreeGroup.lift fun a ↦ αH.canonicalSection (Multiplicative.ofAdd (Finsupp.single a 1))
  let πLin : (A →₀ ℤ) →ₗ[ℤ] Additive A :=
    (Finsupp.liftAddHom fun a : A ↦ zmultiplesHom (Additive A) (Additive.ofMul a)).toIntLinearMap
  have hπ_right (f : FreeGroup A) :
      Additive.toMul (πLin (Multiplicative.toAdd (liftFree f).right)) = FreeGroup.prod f := by
    let evalU : U →* A :=
      { toFun u := Additive.toMul (πLin (Multiplicative.toAdd u))
        map_one' := by rw [toAdd_one, map_zero, toMul_zero]
        map_mul' u₁ u₂ := by rw [toAdd_mul, map_add, toMul_add] }
    have hhom : evalU.comp ((TauCeti.FactorSet.rightHom αH).comp liftFree) = FreeGroup.prod := by
      ext a; simp [evalU, liftFree, πLin]
    simpa [evalU] using DFunLike.congr_fun hhom f
  have hcomm_H (f g : FreeGroup A) :
      liftFree ⁅f, g⁆ = TauCeti.FactorSet.inl αH
        (Multiplicative.ofAdd (wedge2 (FreeGroup.prod f) (FreeGroup.prod g))) := by
    rw [map_commutatorElement, αH.commutatorElement_eq_inl TauCeti.trivialMulDistribMulAction_smul]
    congr 1; apply Multiplicative.toAdd.injective; rw [toAdd_div, toAdd_ofAdd]
    have hα (x y : U) : Multiplicative.toAdd (αH (x, y)) =
        β (Multiplicative.toAdd x) (Multiplicative.toAdd y) := by simp [αH, βMul]
    rw [hα, hα, upperTriangularForm_sub_swap lo, hπ_right f, hπ_right g]
  have hN_ker : N ≤ liftFree.ker := by
    rw [commutator_le]; intro f _ r hr
    rw [MonoidHom.mem_ker, hcomm_H f r, MonoidHom.mem_ker.mp hr, wedge2_one_right, ofAdd_zero,
      map_one]
  let Ψ₀ : FreeGroup A ⧸ N →* αH.Extension := QuotientGroup.lift N liftFree hN_ker
  have hΨ₀_comm_right (c : FreeGroup A ⧸ N) (hc : c ∈ commutator (FreeGroup A ⧸ N)) :
      (Ψ₀ c).right = 1 := by
    simpa using Group.Abelianization.commutator_le_ker ((TauCeti.FactorSet.rightHom αH).comp Ψ₀) hc
  refine ⟨{
    toFun c := (Ψ₀ c.val).left, map_one' := by simp,
    map_mul' c₁ c₂ := by
      simp [hΨ₀_comm_right c₂.val c₂.property, TauCeti.trivialMulDistribMulAction_smul] },
    fun a b ↦ ?_⟩
  change (Ψ₀ ⁅q₀ (FreeGroup.of a), q₀ (FreeGroup.of b)⁆).left = _
  rw [← map_commutatorElement q₀]; change (liftFree ⁅FreeGroup.of a, FreeGroup.of b⁆).left = _
  rw [hcomm_H, FreeGroup.prod.of, FreeGroup.prod.of]; simp

/-- For any commutative group $A$, the canonical antisymmetrization homomorphism
`Wedge2.toSchurMultiplier A : Wedge2 A →+ Group.SchurMultiplier A` is bijective. -/
theorem bijective_toSchurMultiplier (A : Type u) [CommGroup A] :
    Function.Bijective (toSchurMultiplier A) := by
  let π : FreeGroup A →* A := FreeGroup.prod
  let N : Subgroup (FreeGroup A) := ⁅(⊤ : Subgroup (FreeGroup A)), π.ker⁆
  let E₀ : Type u := FreeGroup A ⧸ N
  let q₀ : FreeGroup A →* E₀ := QuotientGroup.mk' N
  let p₀ : E₀ →* A := QuotientGroup.lift N π (commutator_le_right _ _)
  have hp₀_of (a : A) : p₀ (q₀ (FreeGroup.of a)) = a := FreeGroup.prod.of
  have hp₀_cen : p₀.ker ≤ center E₀ := fun x hx ↦ by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine mem_center_iff.mpr fun y ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact QuotientGroup.commute_mk_iff.mpr (commutator_mem_commutator (mem_top g) hx)
  have hp₀ : p₀.IsCentralExtension := ⟨fun a ↦ ⟨q₀ (FreeGroup.of a), hp₀_of a⟩, hp₀_cen⟩
  have hτ_inj : Function.Injective hp₀.schurTransgression := by
    obtain ⟨E₁, _, p₁, hp₁, hτ₁_inj⟩ := exists_centralExtension_injective_schurTransgression A
    let ψFree : FreeGroup A →* E₁ := FreeGroup.lift fun a ↦ (hp₁.surjective a).choose
    have hψFree : p₁.comp ψFree = π := by ext a; simp [ψFree, π, (hp₁.surjective a).choose_spec]
    have hkill : N ≤ ψFree.ker := by
      dsimp only [N]; rw [← hψFree]
      exact MonoidHom.commutator_top_ker_comp_le_ker hp₁.ker_le_center ψFree
    let ψ : E₀ →* E₁ := QuotientGroup.lift N ψFree hkill
    have hψ : p₁.comp ψ = p₀ := QuotientGroup.monoidHom_ext _ hψFree
    exact fun x₁ x₂ h12 ↦ hτ₁_inj (Subtype.ext (by
      rw [← hp₀.map_schurTransgression hp₁ hψ x₁, ← hp₀.map_schurTransgression hp₁ hψ x₂, h12]))
  let s₀ : A → E₀ := fun a ↦ q₀ (FreeGroup.of a)
  have hs₀ (a : A) : p₀ (s₀ a) = a := hp₀_of a
  have hτ_wedge (a b : A) :
      (hp₀.schurTransgression (Multiplicative.ofAdd (toSchurMultiplier A (wedge2 a b))) : E₀) =
        ⁅s₀ a, s₀ b⁆ := by
    rw [toSchurMultiplier_wedge2, hp₀.schurTransgression_ofAdd_mk hs₀ (antisymCycle a b)]
    let : CommGroup ↥p₀.ker := MonoidHom.IsCentralExtension.kerCommGroup hp₀
    rw [coe_antisymCycle, map_sub, toMul_sub, Subgroup.coe_div,
      MonoidHom.IsCentralExtension.coe_toMul_sectionChainMap_single,
      MonoidHom.IsCentralExtension.coe_toMul_sectionChainMap_single,
      zpow_one, zpow_one, mul_comm b a]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, commutatorElement_def]; group
  obtain ⟨φComm, hφComm⟩ := exists_heisenberg_commutator_hom A
  let τToComm : Multiplicative (Group.SchurMultiplier A) →* ↥(commutator E₀) :=
    (p₀.ker.subtype.comp hp₀.schurTransgression).codRestrict (commutator E₀)
      (schurTransgression_mem_commutator hp₀)
  let τComm : Wedge2 A →+ Wedge2 A :=
    (AddMonoidHom.toMultiplicative.symm (φComm.comp τToComm)).comp (toSchurMultiplier A)
  have hτComm_id : τComm = AddMonoidHom.id (Wedge2 A) := by
    ext a b
    have hsub : τToComm (Multiplicative.ofAdd (toSchurMultiplier A (wedge2 a b))) =
        ⟨⁅s₀ a, s₀ b⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩ :=
      Subtype.ext (hτ_wedge a b)
    change Multiplicative.toAdd (φComm (τToComm
      (Multiplicative.ofAdd (toSchurMultiplier A (wedge2 a b))))) = wedge2 a b
    rw [hsub, hφComm a b, toAdd_ofAdd]
  have hinj : Function.Injective (toSchurMultiplier A) := fun w₁ w₂ hw ↦ by
    have h : τComm w₁ = τComm w₂ :=
      congrArg (AddMonoidHom.toMultiplicative.symm (φComm.comp τToComm)) hw
    simpa [hτComm_id] using h
  let ImW : Subgroup E₀ :=
    (hp₀.schurTransgression.comp
      (AddMonoidHom.toMultiplicative (toSchurMultiplier A))).range.map p₀.ker.subtype
  have hcomm_le_ImW : commutator E₀ ≤ ImW := by
    rw [commutator_eq_closure, closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp₀.ker_le_center
      (hs₀ (p₀ x)).symm (hs₀ (p₀ y)).symm, ← hτ_wedge (p₀ x) (p₀ y)]
    exact ⟨_, ⟨Multiplicative.ofAdd (wedge2 (p₀ x) (p₀ y)), rfl⟩, rfl⟩
  refine ⟨hinj, fun m ↦ ?_⟩
  obtain ⟨k, ⟨wMul, hwMul⟩, hk_eq⟩ :=
    hcomm_le_ImW (schurTransgression_mem_commutator hp₀ (Multiplicative.ofAdd m))
  refine ⟨Multiplicative.toAdd wMul, Multiplicative.ofAdd.injective (hτ_inj ?_)⟩
  exact Subtype.ext (by rw [← hk_eq, ← hwMul]; rfl)

/-- **Miller's Theorem (1952)**: for every commutative group $A$, the homological Schur multiplier
`Group.SchurMultiplier A` is canonically additively isomorphic to the multiplicative second exterior
power `Wedge2 A`, with inverse `Wedge2.toSchurMultiplier A`. -/
noncomputable def schurMultiplierAddEquiv (A : Type u) [CommGroup A] :
    Group.SchurMultiplier A ≃+ Wedge2 A :=
  (AddEquiv.ofBijective (toSchurMultiplier A) (bijective_toSchurMultiplier A)).symm

/-- Definitional inverse characterization of `Wedge2.schurMultiplierAddEquiv`. -/
lemma schurMultiplierAddEquiv_symm_def (A : Type u) [CommGroup A] :
    (schurMultiplierAddEquiv A).symm =
      AddEquiv.ofBijective (toSchurMultiplier A) (bijective_toSchurMultiplier A) := by rfl

@[simp, grind =]
theorem schurMultiplierAddEquiv_symm_apply {A : Type u} [CommGroup A] (w : Wedge2 A) :
    (schurMultiplierAddEquiv A).symm w = toSchurMultiplier A w := by rfl

@[grind =]
theorem schurMultiplierAddEquiv_symm_toAddMonoidHom (A : Type u) [CommGroup A] :
    (schurMultiplierAddEquiv A).symm.toAddMonoidHom = toSchurMultiplier A := by
  ext a b; exact schurMultiplierAddEquiv_symm_apply (wedge2 a b)

@[simp, grind =]
theorem schurMultiplierAddEquiv_toSchurMultiplier {A : Type u} [CommGroup A] (w : Wedge2 A) :
    schurMultiplierAddEquiv A (toSchurMultiplier A w) = w :=
  (schurMultiplierAddEquiv A).apply_symm_apply w

@[simp, grind =]
theorem schurMultiplierAddEquiv_mk_antisymCycle {A : Type u} [CommGroup A] (a b : A) :
    schurMultiplierAddEquiv A (Group.SchurMultiplier.mk (antisymCycle a b)) = wedge2 a b := by
  rw [← toSchurMultiplier_wedge2, schurMultiplierAddEquiv_toSchurMultiplier]

@[simp, grind =]
theorem schurMultiplierAddEquiv_mk_sub_single {A : Type u} [CommGroup A] (a b : A)
    (h : Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1 ∈ LinearMap.ker (Group.barD₂ A)) :
    schurMultiplierAddEquiv A
      (Group.SchurMultiplier.mk ⟨Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1, h⟩) =
      wedge2 a b :=
  schurMultiplierAddEquiv_mk_antisymCycle a b

end MillerProof

end Wedge2

namespace Group.SchurMultiplier

/-- **Cyclic vanishing of the Schur multiplier**: for every cyclic group $G$ (finite or infinite),
`Group.SchurMultiplier G` is trivial (`Subsingleton`). -/
theorem subsingleton_of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    Subsingleton (Group.SchurMultiplier G) := by
  let _ : CommGroup G := IsCyclic.commGroup
  have : Subsingleton (Wedge2 G) := Wedge2.subsingleton_of_isCyclic
  exact (Wedge2.schurMultiplierAddEquiv G).toEquiv.subsingleton

/-- Typeclass instance for triviality of `Group.SchurMultiplier G` when $G$ is cyclic. -/
instance instSubsingletonOfIsCyclic (G : Type u) [Group G] [IsCyclic G] :
    Subsingleton (Group.SchurMultiplier G) := subsingleton_of_isCyclic G

end Group.SchurMultiplier

/-! ## 2. Direct Product Decompositions of `Wedge2` and `Group.SchurMultiplier` -/

namespace Wedge2

section ProdDecomposition

variable (A : Type u) (B : Type v) [CommGroup A] [CommGroup B]

private def prodBilinear (p q : A × B) :
    (Wedge2 A × Wedge2 B) × TensorProduct ℤ (Additive A) (Additive B) :=
  ((wedge2 p.1 q.1, wedge2 p.2 q.2),
    Additive.ofMul p.1 ⊗ₜ[ℤ] Additive.ofMul q.2 -
      Additive.ofMul q.1 ⊗ₜ[ℤ] Additive.ofMul p.2)

private theorem isAlternatingMulBilinear_prodBilinear :
    IsAlternatingMulBilinear (prodBilinear A B) := by
  refine ⟨fun p₁ p₂ q ↦ ?_, fun p q₁ q₂ ↦ ?_, fun p ↦ ?_⟩
  · refine Prod.ext (Prod.ext (by simp [prodBilinear, wedge2_mul_left])
      (by simp [prodBilinear, wedge2_mul_left])) ?_
    dsimp only [prodBilinear, Prod.snd_add, Prod.fst_mul, Prod.snd_mul]
    rw [ofMul_mul, ofMul_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  · refine Prod.ext (Prod.ext (by simp [prodBilinear, wedge2_mul_right])
      (by simp [prodBilinear, wedge2_mul_right])) ?_
    dsimp only [prodBilinear, Prod.snd_add, Prod.fst_mul, Prod.snd_mul]
    rw [ofMul_mul, ofMul_mul, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
  · ext <;> simp [prodBilinear]

private noncomputable def prodInvHom :
    ((Wedge2 A × Wedge2 B) × TensorProduct ℤ (Additive A) (Additive B)) →+ Wedge2 (A × B) :=
  let fL : (Wedge2 A × Wedge2 B) →+ Wedge2 (A × B) :=
    (Wedge2.map (MonoidHom.inl A B)).coprod (Wedge2.map (MonoidHom.inr A B))
  let tBil : Additive A →ₗ[ℤ] Additive B →ₗ[ℤ] Wedge2 (A × B) :=
    LinearMap.mk₂ ℤ (fun a b ↦ wedge2 (Additive.toMul a, (1 : B)) ((1 : A), Additive.toMul b))
      (fun a₁ a₂ b ↦ by rw [show (Additive.toMul (a₁ + a₂), (1 : B)) = (Additive.toMul a₁, 1) *
        (Additive.toMul a₂, 1) by ext <;> simp [toMul_add], wedge2_mul_left])
      (fun c a b ↦ by rw [show (Additive.toMul (c • a), (1 : B)) = (Additive.toMul a, 1) ^ c by
        ext <;> simp [toMul_zsmul], wedge2_zpow_left])
      (fun a b₁ b₂ ↦ by rw [show ((1 : A), Additive.toMul (b₁ + b₂)) = (1, Additive.toMul b₁) *
        (1, Additive.toMul b₂) by ext <;> simp [toMul_add], wedge2_mul_right])
      (fun c a b ↦ by rw [show ((1 : A), Additive.toMul (c • b)) = (1, Additive.toMul b) ^ c by
        ext <;> simp [toMul_zsmul], wedge2_zpow_right])
  fL.coprod (TensorProduct.lift tBil).toAddMonoidHom

/-- **Direct product decomposition of the multiplicative second exterior power**: for commutative
groups $A$ and $B$,
$\Lambda^2(A \times B) \simeq+ (\Lambda^2 A \times \Lambda^2 B) \times
(\mathrm{Additive}(A) \otimes_{\mathbb{Z}} \mathrm{Additive}(B))$. -/
noncomputable def prodAddEquiv :
    Wedge2 (A × B) ≃+ (Wedge2 A × Wedge2 B) × TensorProduct ℤ (Additive A) (Additive B) :=
  AddMonoidHom.toAddEquiv
    (Wedge2.lift (prodBilinear A B) (isAlternatingMulBilinear_prodBilinear A B))
    (prodInvHom A B)
    (Wedge2.hom_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
      have hp : ((a₁, b₁) : A × B) = (a₁, 1) * (1, b₁) := by ext <;> simp
      have hq : ((a₂, b₂) : A × B) = (a₂, 1) * (1, b₂) := by ext <;> simp
      change prodInvHom A B (prodBilinear A B (a₁, b₁) (a₂, b₂)) = wedge2 (a₁, b₁) (a₂, b₂)
      simp only [prodBilinear, prodInvHom, AddMonoidHom.coprod_apply, Wedge2.map_wedge2,
        MonoidHom.inl_apply, MonoidHom.inr_apply, map_sub, LinearMap.toAddMonoidHom_coe,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, toMul_ofMul]
      rw [hp, hq, wedge2_mul_left, wedge2_mul_right, wedge2_mul_right,
        wedge2_swap (1, b₁) (a₂, 1)]; abel)
    (by
      let Target := (Wedge2 A × Wedge2 B) × TensorProduct ℤ (Additive A) (Additive B)
      let fwd := Wedge2.lift (prodBilinear A B) (isAlternatingMulBilinear_prodBilinear A B)
      let compHom : Target →+ Target := fwd.comp (prodInvHom A B)
      let inA : Wedge2 A →+ Target :=
        (AddMonoidHom.inl _ _).comp (AddMonoidHom.inl (Wedge2 A) (Wedge2 B))
      let inB : Wedge2 B →+ Target :=
        (AddMonoidHom.inl _ _).comp (AddMonoidHom.inr (Wedge2 A) (Wedge2 B))
      let inT : TensorProduct ℤ (Additive A) (Additive B) →ₗ[ℤ] Target :=
        (AddMonoidHom.inr _ _).toIntLinearMap
      have hA : compHom.comp inA = inA := Wedge2.hom_ext fun a₁ a₂ ↦ by
        change fwd (prodInvHom A B ((wedge2 a₁ a₂, 0), 0)) = ((wedge2 a₁ a₂, 0), 0)
        simp [fwd, prodInvHom, prodBilinear]
      have hB : compHom.comp inB = inB := Wedge2.hom_ext fun b₁ b₂ ↦ by
        change fwd (prodInvHom A B ((0, wedge2 b₁ b₂), 0)) = ((0, wedge2 b₁ b₂), 0)
        simp [fwd, prodInvHom, prodBilinear]
      have hT : compHom.toIntLinearMap.comp inT = inT := TensorProduct.ext' fun a b ↦ by
        change fwd (prodInvHom A B ((0, 0), a ⊗ₜ[ℤ] b)) = ((0, 0), a ⊗ₜ[ℤ] b)
        simp [fwd, prodInvHom, prodBilinear]
      refine AddMonoidHom.ext fun ⟨⟨wA, wB⟩, t⟩ ↦ ?_
      have hsplit : ((wA, wB), t) = inA wA + inB wB + inT t :=
        Prod.ext (Prod.ext (by change wA = wA + 0 + 0; simp) (by change wB = 0 + wB + 0; simp))
          (by change t = 0 + 0 + t; simp)
      rw [hsplit, map_add, map_add, AddMonoidHom.id_apply]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (DFunLike.congr_fun hA wA)
        (DFunLike.congr_fun hB wB)) (DFunLike.congr_fun hT t))

variable {A B}

@[simp, grind =]
theorem prodAddEquiv_wedge2 (p q : A × B) :
    prodAddEquiv A B (wedge2 p q) =
      ((wedge2 p.1 q.1, wedge2 p.2 q.2),
        Additive.ofMul p.1 ⊗ₜ[ℤ] Additive.ofMul q.2 -
          Additive.ofMul q.1 ⊗ₜ[ℤ] Additive.ofMul p.2) := by rfl

@[simp, grind =]
theorem prodAddEquiv_symm_inl_inl (x : Wedge2 A) :
    (prodAddEquiv A B).symm ((x, 0), 0) = Wedge2.map (MonoidHom.inl A B) x := by
  change prodInvHom A B ((x, 0), 0) = _; simp [prodInvHom]

@[simp, grind =]
theorem prodAddEquiv_symm_inl_inr (y : Wedge2 B) :
    (prodAddEquiv A B).symm ((0, y), 0) = Wedge2.map (MonoidHom.inr A B) y := by
  change prodInvHom A B ((0, y), 0) = _; simp [prodInvHom]

@[simp, grind =]
theorem prodAddEquiv_symm_inr_tmul (a : Additive A) (b : Additive B) :
    (prodAddEquiv A B).symm ((0, 0), a ⊗ₜ[ℤ] b) =
      wedge2 (Additive.toMul a, 1) (1, Additive.toMul b) := by
  change prodInvHom A B ((0, 0), a ⊗ₜ[ℤ] b) = _; simp [prodInvHom]

end ProdDecomposition

end Wedge2

namespace Group.SchurMultiplier

/-- **Künneth–Miller direct product decomposition of the Schur multiplier**: for commutative
groups $A$ and $B$,
$M(A \times B) \simeq+ (M(A) \times M(B)) \times
(\mathrm{Additive}(A) \otimes_{\mathbb{Z}} \mathrm{Additive}(B))$. -/
noncomputable def prodAddEquiv (A : Type u) (B : Type v) [CommGroup A] [CommGroup B] :
    Group.SchurMultiplier (A × B) ≃+
      (Group.SchurMultiplier A × Group.SchurMultiplier B) ×
        TensorProduct ℤ (Additive A) (Additive B) :=
  (Wedge2.schurMultiplierAddEquiv (A × B)).trans <|
    (Wedge2.prodAddEquiv A B).trans <|
      (((Wedge2.schurMultiplierAddEquiv A).symm.prodCongr
        (Wedge2.schurMultiplierAddEquiv B).symm).prodCongr (AddEquiv.refl _))

/-- Definitional expansion of `Group.SchurMultiplier.prodAddEquiv`. -/
lemma prodAddEquiv_def (A : Type u) (B : Type v) [CommGroup A] [CommGroup B] :
    prodAddEquiv A B =
      (Wedge2.schurMultiplierAddEquiv (A × B)).trans
        ((Wedge2.prodAddEquiv A B).trans
          (((Wedge2.schurMultiplierAddEquiv A).symm.prodCongr
            (Wedge2.schurMultiplierAddEquiv B).symm).prodCongr (AddEquiv.refl _))) := by rfl

@[grind =]
theorem prodAddEquiv_toSchurMultiplier_wedge2 {A : Type u} {B : Type v}
    [CommGroup A] [CommGroup B] (p q : A × B) :
    prodAddEquiv A B (Wedge2.toSchurMultiplier (A × B) (wedge2 p q)) =
      ((Wedge2.toSchurMultiplier A (wedge2 p.1 q.1),
          Wedge2.toSchurMultiplier B (wedge2 p.2 q.2)),
        Additive.ofMul p.1 ⊗ₜ[ℤ] Additive.ofMul q.2 -
          Additive.ofMul q.1 ⊗ₜ[ℤ] Additive.ofMul p.2) := by
  simp only [prodAddEquiv_def, AddEquiv.trans_apply, Wedge2.prodAddEquiv_wedge2,
    Wedge2.schurMultiplierAddEquiv_toSchurMultiplier]
  change (((Wedge2.schurMultiplierAddEquiv A).symm (wedge2 p.1 q.1),
      (Wedge2.schurMultiplierAddEquiv B).symm (wedge2 p.2 q.2)), _) = _
  simp

end Group.SchurMultiplier

namespace ZMod

private noncomputable def zmultiplesOneTmulOne (m n : ℕ) :
    { f : ℤ →+ TensorProduct ℤ (ZMod m) (ZMod n) // f (Nat.gcd m n) = 0 } :=
  ⟨zmultiplesHom (TensorProduct ℤ (ZMod m) (ZMod n)) ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)), by
    rw [zmultiplesHom_apply]
    have hm0 : (m : ℤ) • (1 : ZMod m) = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
    have hn0 : (n : ℤ) • (1 : ZMod n) = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
    rw [Nat.gcd_eq_gcd_ab m n, add_smul, mul_comm (m : ℤ), mul_smul, TensorProduct.smul_tmul',
      hm0, TensorProduct.zero_tmul, smul_zero, zero_add, mul_comm (n : ℤ), mul_smul,
      ← TensorProduct.tmul_smul, hn0, TensorProduct.tmul_zero, smul_zero]⟩

/-- **Integral tensor product of cyclic modules**: for all natural numbers $m, n \in \mathbb{N}$
(including $0$), $\mathbb{Z}/m\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z}/n\mathbb{Z} \simeq+
\mathbb{Z}/\gcd(m, n)\mathbb{Z}$ sending $x \otimes y \mapsto \overline{x}\overline{y}$. -/
noncomputable def tensorProductAddEquivGcd (m n : ℕ) :
    TensorProduct ℤ (ZMod m) (ZMod n) ≃+ ZMod (Nat.gcd m n) :=
  let g := Nat.gcd m n
  let castL : ZMod m →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod g)
  let castR : ZMod n →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g)
  let bil : ZMod m →ₗ[ℤ] ZMod n →ₗ[ℤ] ZMod g :=
    LinearMap.mk₂ ℤ (fun x y ↦ castL x * castR y)
      (fun _ _ _ ↦ by rw [map_add, right_distrib])
      (fun _ _ _ ↦ by simp [zsmul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, left_distrib])
      (fun _ _ _ ↦ by simp [zsmul_eq_mul, mul_left_comm])
  let fwd : TensorProduct ℤ (ZMod m) (ZMod n) →+ ZMod g := (TensorProduct.lift bil).toAddMonoidHom
  let inv : ZMod g →+ TensorProduct ℤ (ZMod m) (ZMod n) := ZMod.lift g (zmultiplesOneTmulOne m n)
  AddMonoidHom.toAddEquiv fwd inv
    (by
      have hlin : (inv.comp fwd).toIntLinearMap = LinearMap.id :=
        TensorProduct.ext' fun x y ↦ by
          obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
          obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
          change inv (castL (a : ZMod m) * castR (b : ZMod n)) =
            (a : ZMod m) ⊗ₜ[ℤ] (b : ZMod n)
          rw [show castL (a : ZMod m) * castR (b : ZMod n) = ((a * b : ℤ) : ZMod g) by
            simp [castL, castR]]
          change ZMod.lift g (zmultiplesOneTmulOne m n) ((a * b : ℤ) : ZMod g) = _
          rw [ZMod.lift_coe]; change (a * b) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = _
          rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            zsmul_eq_mul, mul_one, zsmul_eq_mul, mul_one]
      exact AddMonoidHom.ext fun z ↦ DFunLike.congr_fun hlin z)
    (AddMonoidHom.ext fun y ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
      change fwd (ZMod.lift g (zmultiplesOneTmulOne m n) (k : ZMod g)) = (k : ZMod g)
      rw [ZMod.lift_coe]; change fwd (k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n))) = _
      rw [map_zsmul]; change k • (castL 1 * castR 1) = (k : ZMod g); simp [zsmul_eq_mul])

@[simp, grind =]
theorem tensorProductAddEquivGcd_tmul (m n : ℕ) (x : ZMod m) (y : ZMod n) :
    tensorProductAddEquivGcd m n (x ⊗ₜ[ℤ] y) =
      ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) x *
        ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) y := by
  rfl

@[simp, grind =]
theorem tensorProductAddEquivGcd_symm_intCast (m n : ℕ) (k : ℤ) :
    (tensorProductAddEquivGcd m n).symm (k : ZMod (Nat.gcd m n)) =
      k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) := by
  change ZMod.lift (Nat.gcd m n) (zmultiplesOneTmulOne m n) (k : ZMod (Nat.gcd m n)) = _
  simp [zmultiplesOneTmulOne]

@[simp, grind =]
theorem tensorProductAddEquivGcd_symm_one (m n : ℕ) :
    (tensorProductAddEquivGcd m n).symm 1 = (1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n) := by
  simpa using tensorProductAddEquivGcd_symm_intCast m n 1

end ZMod

namespace Wedge2

section CyclicProductDecomposition

private def snocMulEquiv {d : ℕ} (M : Fin (d + 1) → Type u) [∀ i, CommGroup (M i)] :
    (∀ i : Fin (d + 1), M i) ≃* (∀ i : Fin d, M i.castSucc) × M (Fin.last d) where
  toFun f := (Fin.init f, f (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := Prod.ext (Fin.init_snoc p.2 p.1) (Fin.snoc_last p.2 p.1)
  map_mul' _ _ := rfl

private def piSnocAddEquiv {d : ℕ} (N : Fin (d + 1) → Type u) [∀ i, AddCommGroup (N i)] :
    ((∀ i : Fin d, N i.castSucc) × N (Fin.last d)) ≃+ (∀ i : Fin (d + 1), N i) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last d))
  left_inv p := Prod.ext (Fin.init_snoc p.2 p.1) (Fin.snoc_last p.2 p.1)
  right_inv := Fin.snoc_init_self
  map_add' _ _ := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- **Iterated exterior square of a divisibility-ordered product of cyclic groups**: if
$m : \mathrm{Fin}\, d \to \mathbb{N}$ satisfies $m(j) \mid m(i)$ whenever $i \le j$, then
$\Lambda^2\bigl(\prod_{i : \mathrm{Fin}\, d}
\mathrm{Multiplicative}(\mathbb{Z}/m(i)\mathbb{Z})\bigr)
\simeq+ \prod_{i : \mathrm{Fin}\, d} (\mathrm{Fin}\, i \to \mathbb{Z}/m(i)\mathbb{Z})$. -/
noncomputable def piMultiplicativeZModAddEquiv :
    ∀ {d : ℕ} (m : Fin d → ℕ),
      (∀ i j : Fin d, i ≤ j → m j ∣ m i) →
      Wedge2 (∀ i : Fin d, Multiplicative (ZMod (m i))) ≃+
        (∀ i : Fin d, Fin i.val → ZMod (m i))
  | 0, m, _ =>
      have : Subsingleton (Wedge2 (∀ i : Fin 0, Multiplicative (ZMod (m i)))) :=
        Wedge2.subsingleton_of_isCyclic
      { toFun := fun _ ↦ isEmptyElim, invFun := fun _ ↦ 0,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ funext isEmptyElim,
        map_add' := fun _ _ ↦ funext isEmptyElim }
  | d + 1, m, hdvd =>
      let mInit : Fin d → ℕ := fun i ↦ m i.castSucc
      have hdvdInit : ∀ i j : Fin d, i ≤ j → mInit j ∣ mInit i := fun i j hij ↦
        hdvd i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
      let ih := piMultiplicativeZModAddEquiv mInit hdvdInit
      have : Subsingleton (Wedge2 (Multiplicative (ZMod (m (Fin.last d))))) :=
        Wedge2.subsingleton_of_isCyclic
      let dropRight :
          (Wedge2 (∀ i : Fin d, Multiplicative (ZMod (mInit i))) ×
            Wedge2 (Multiplicative (ZMod (m (Fin.last d))))) ≃+
            Wedge2 (∀ i : Fin d, Multiplicative (ZMod (mInit i))) :=
        { toFun := Prod.fst, invFun := fun w ↦ (w, 0),
          left_inv := fun ⟨_, z⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 z),
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      let addL :
          Additive (∀ i : Fin d, Multiplicative (ZMod (mInit i))) ≃ₗ[ℤ]
            (∀ i : Fin d, ZMod (mInit i)) :=
        ((AddEquiv.piAdditive _).trans
          (AddEquiv.piCongrRight fun i ↦ AddEquiv.additiveMultiplicative (ZMod (mInit i)))
        ).toIntLinearEquiv
      let addR : Additive (Multiplicative (ZMod (m (Fin.last d)))) ≃ₗ[ℤ] ZMod (m (Fin.last d)) :=
        (AddEquiv.additiveMultiplicative (ZMod (m (Fin.last d)))).toIntLinearEquiv
      let tensorEquiv :
          TensorProduct ℤ
              (Additive (∀ i : Fin d, Multiplicative (ZMod (mInit i))))
              (Additive (Multiplicative (ZMod (m (Fin.last d))))) ≃+
            (Fin (Fin.last d).val → ZMod (m (Fin.last d))) :=
        (TensorProduct.congr addL addR).toAddEquiv.trans <|
          (TensorProduct.piLeft ℤ (ZMod (m (Fin.last d)))
              (fun i : Fin d ↦ ZMod (mInit i))).toAddEquiv.trans <|
            AddEquiv.piCongrRight fun i ↦
              (ZMod.tensorProductAddEquivGcd (mInit i) (m (Fin.last d))).trans
                (ZMod.ringEquivCongr (Nat.gcd_eq_right
                  (hdvd i.castSucc (Fin.last d) (Fin.le_last i.castSucc)))).toAddEquiv
      (Wedge2.mapEquiv (snocMulEquiv fun i ↦ Multiplicative (ZMod (m i)))).trans <|
        (Wedge2.prodAddEquiv _ _).trans <|
          ((dropRight.trans ih).prodCongr tensorEquiv).trans
            (piSnocAddEquiv fun i : Fin (d + 1) ↦ Fin i.val → ZMod (m i))

/-- Cardinality of $\Lambda^2\bigl(\prod_{i : \mathrm{Fin}\, d}
\mathrm{Multiplicative}(\mathbb{Z}/m(i)\mathbb{Z})\bigr)$ for positive divisibility-ordered moduli
$m(j) \mid m(i)$ ($i \le j$): $\prod_{i : \mathrm{Fin}\, d} m(i)^i$. -/
theorem natCard_piMultiplicativeZMod {d : ℕ} {m : Fin d → ℕ}
    (hdvd : ∀ i j : Fin d, i ≤ j → m j ∣ m i) (hpos : ∀ i : Fin d, 0 < m i) :
    Nat.card (Wedge2 (∀ i : Fin d, Multiplicative (ZMod (m i)))) = ∏ i : Fin d, m i ^ i.val := by
  have : ∀ i : Fin d, NeZero (m i) := fun i ↦ ⟨(hpos i).ne'⟩
  rw [Nat.card_congr (piMultiplicativeZModAddEquiv m hdvd).toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

end CyclicProductDecomposition

end Wedge2

namespace Group.SchurMultiplier

/-- **Schur multiplier of a divisibility-ordered product of finite cyclic groups**: if
$m : \mathrm{Fin}\, d \to \mathbb{N}$ satisfies $m(j) \mid m(i)$ whenever $i \le j$, then
$M\bigl(\prod_{i : \mathrm{Fin}\, d} \mathrm{Multiplicative}(\mathbb{Z}/m(i)\mathbb{Z})\bigr)
\simeq+ \prod_{i : \mathrm{Fin}\, d} (\mathrm{Fin}\, i \to \mathbb{Z}/m(i)\mathbb{Z})$. -/
noncomputable def piMultiplicativeZModAddEquiv {d : ℕ} (m : Fin d → ℕ)
    (hdvd : ∀ i j : Fin d, i ≤ j → m j ∣ m i) :
    Group.SchurMultiplier (∀ i : Fin d, Multiplicative (ZMod (m i))) ≃+
      (∀ i : Fin d, Fin i.val → ZMod (m i)) :=
  (Wedge2.schurMultiplierAddEquiv _).trans (Wedge2.piMultiplicativeZModAddEquiv m hdvd)

/-- Definitional expansion of `Group.SchurMultiplier.piMultiplicativeZModAddEquiv`. -/
lemma piMultiplicativeZModAddEquiv_def {d : ℕ} (m : Fin d → ℕ)
    (hdvd : ∀ i j : Fin d, i ≤ j → m j ∣ m i) :
    piMultiplicativeZModAddEquiv m hdvd =
      (Wedge2.schurMultiplierAddEquiv _).trans
        (Wedge2.piMultiplicativeZModAddEquiv m hdvd) := by rfl

/-- Cardinality of the Schur multiplier of $\prod_{i : \mathrm{Fin}\, d}
\mathrm{Multiplicative}(\mathbb{Z}/m(i)\mathbb{Z})$ for positive divisibility-ordered moduli
$m(j) \mid m(i)$ ($i \le j$): $\prod_{i : \mathrm{Fin}\, d} m(i)^i$. -/
theorem natCard_piMultiplicativeZMod {d : ℕ} {m : Fin d → ℕ}
    (hdvd : ∀ i j : Fin d, i ≤ j → m j ∣ m i) (hpos : ∀ i : Fin d, 0 < m i) :
    Nat.card (Group.SchurMultiplier (∀ i : Fin d, Multiplicative (ZMod (m i)))) =
      ∏ i : Fin d, m i ^ i.val := by
  rw [Nat.card_congr (Wedge2.schurMultiplierAddEquiv _).toEquiv]
  exact Wedge2.natCard_piMultiplicativeZMod hdvd hpos

end Group.SchurMultiplier

/-! ## 3. Schur Multipliers of Finite Abelian $p$-Groups and Rai's Exponent Bound -/

namespace IsPGroup

section AbelianInvariantFactors

variable {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

/-- Uniqueness of antitone positive exponent tuples for products of cyclic $p$-groups: if two
antitone positive exponent tuples $\alpha, \beta : \mathrm{Fin}\, d \to \mathbb{N}$ yield
isomorphic products $\prod_i \mathbb{Z}/p^{\alpha_i}\mathbb{Z}$, then $\alpha = \beta$. -/
theorem eq_of_antitone_pi_zmod_pow_addEquiv {d : ℕ} {α β : Fin d → ℕ}
    (hα_anti : Antitone α) (hβ_anti : Antitone β) (hα_pos : ∀ i, 1 ≤ α i) (hβ_pos : ∀ i, 1 ≤ β i)
    (f : (∀ i : Fin d, ZMod (p ^ α i)) ≃+ (∀ i : Fin d, ZMod (p ^ β i))) : α = β := by
  obtain ⟨σ, hσ⟩ := ZMod.exists_equiv_exponents_of_pi_pow_addEquiv (Fact.out : p.Prime).one_lt
    α β hα_pos hβ_pos f
  have hcomp : α = β ∘ σ := funext hσ
  exact hcomp.trans (Tuple.unique_antitone (f := β) (σ := σ) (τ := Equiv.refl (Fin d))
    (hcomp ▸ hα_anti) hβ_anti)

/-- Multiplicative uniqueness of antitone positive exponent tuples for products of cyclic
$p$-groups. -/
theorem eq_of_antitone_pi_multiplicative_zmod_pow_mulEquiv {d : ℕ} {α β : Fin d → ℕ}
    (hα_anti : Antitone α) (hβ_anti : Antitone β) (hα_pos : ∀ i, 1 ≤ α i) (hβ_pos : ∀ i, 1 ≤ β i)
    (e : (∀ i : Fin d, Multiplicative (ZMod (p ^ α i))) ≃*
      (∀ i : Fin d, Multiplicative (ZMod (p ^ β i)))) : α = β := by
  let toZMod (γ : Fin d → ℕ) :
      Additive (∀ i : Fin d, Multiplicative (ZMod (p ^ γ i))) ≃+ (∀ i : Fin d, ZMod (p ^ γ i)) :=
    (AddEquiv.piAdditive _).trans
      (AddEquiv.piCongrRight fun i ↦ AddEquiv.additiveMultiplicative (ZMod (p ^ γ i)))
  exact eq_of_antitone_pi_zmod_pow_addEquiv (p := p) hα_anti hβ_anti hα_pos hβ_pos
    ((toZMod α).symm.trans (e.toAdditive.trans (toZMod β)))

private noncomputable def mulEquivPiCongrLeft {ι ι' : Type*} (M : ι → Type*) [∀ i, CommGroup (M i)]
    (e : ι' ≃ ι) : (∀ i', M (e i')) ≃* (∀ i, M i) :=
  MulEquiv.toAdditive.symm (((AddEquiv.piAdditive _).toIntLinearEquiv.trans
    ((LinearEquiv.piCongrLeft ℤ (fun i ↦ Additive (M i)) e).trans
      (AddEquiv.piAdditive _).toIntLinearEquiv.symm)).toAddEquiv)

private theorem rank_pi_multiplicative_zmod_pow {d : ℕ} (α : Fin d → ℕ) (hα : ∀ i, 1 ≤ α i) :
    Group.rank (∀ i : Fin d, Multiplicative (ZMod (p ^ α i))) = d := by
  let P := ∀ i : Fin d, Multiplicative (ZMod (p ^ α i))
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : ∀ i : Fin d, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  have hP : IsPGroup p P := fun f ↦ ⟨∑ i : Fin d, α i, by
    ext i; change f i ^ p ^ (∑ j : Fin d, α j) = 1
    rw [← ofAdd_toAdd (f i), ← ofAdd_nsmul, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr
        (pow_dvd_pow p (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))),
      zero_mul, ofAdd_zero]⟩
  let cast i := ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp (hα i))) (ZMod p)
  let π : P →* (Fin d → Multiplicative (ZMod p)) :=
    { toFun f i := Multiplicative.ofAdd (cast i (Multiplicative.toAdd (f i)))
      map_one' := by ext i; rw [Pi.one_apply, Pi.one_apply, toAdd_one, map_zero, ofAdd_zero]
      map_mul' f g := by ext i; rw [Pi.mul_apply, toAdd_mul, map_add, ofAdd_add]; rfl }
  have hπ_surj : Function.Surjective π := fun g ↦
    ⟨fun i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (g i)).val : ZMod (p ^ α i)), by
      ext i
      have hval : cast i ((Multiplicative.toAdd (g i)).val : ZMod (p ^ α i)) =
          Multiplicative.toAdd (g i) := by rw [map_natCast, ZMod.natCast_zmod_val]
      exact congrArg Multiplicative.toAdd
        ((congrArg Multiplicative.ofAdd hval).trans (ofAdd_toAdd (g i)))⟩
  have hπ_ker : π.ker = frattini P := le_antisymm
    (by
      rw [hP.frattini_eq_top_agemo_one]; intro f hf
      have hf_mem (i : Fin d) : ∃ y : ZMod (p ^ α i), p • y = Multiplicative.toAdd (f i) := by
        have hi : cast i (Multiplicative.toAdd (f i)) = 0 :=
          Multiplicative.ofAdd.injective (congrFun hf i)
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (f i))
        rw [← hk, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
        obtain ⟨q, rfl⟩ := hi
        exact ⟨(q : ZMod (p ^ α i)), by rw [← hk, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩
      choose y hy using hf_mem
      have hprod : f = (fun i ↦ Multiplicative.ofAdd (y i)) ^ (p ^ 1) := by
        rw [pow_one]; ext i; change f i = (Multiplicative.ofAdd (y i)) ^ p
        rw [← ofAdd_nsmul, hy i, ofAdd_toAdd]
      exact hprod ▸ Subgroup.pow_mem_agemo (Subgroup.mem_top _))
    (by
      rw [hP.frattini_eq_top_agemo_one, Subgroup.agemo_le_iff]
      intro f _; rw [pow_one, MonoidHom.mem_ker, map_pow]; ext i; change (π f i) ^ p = 1
      rw [← ofAdd_toAdd (π f i), ← ofAdd_nsmul, ZModModule.char_nsmul_eq_zero, ofAdd_zero])
  exact Nat.pow_right_injective hp.two_le (by
    dsimp only
    rw [← hP.natCard_quotient_frattini_eq_pow_rank, ← hπ_ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
      Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin])

/-- **Invariant-factor decomposition of a finite abelian $p$-group**: every finite commutative
$p$-group $G$ admits a unique antitone positive exponent tuple
$\alpha : \mathrm{Fin}(\mathrm{rank}(G)) \to \mathbb{N}$ such that
$G \simeq* \prod_{i : \mathrm{Fin}(\mathrm{rank}(G))}
\mathrm{Multiplicative}(\mathbb{Z}/p^{\alpha(i)}\mathbb{Z})$. -/
theorem existsUnique_antitone_exponents_pi_multiplicative_zmod (hG : IsPGroup p G) :
    ∃! α : Fin (Group.rank G) → ℕ,
      Antitone α ∧ (∀ i, 1 ≤ α i) ∧
        Nonempty (G ≃* ∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ α i))) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨ι, hι, m, hm_gt, ⟨e₀⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hexp (i : ι) : ∃ a : ℕ, 1 ≤ a ∧ m i = p ^ a := by
    let g : G := e₀.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))
    obtain ⟨k, hk⟩ := hG g
    have : NeZero (m i) := ⟨by have := hm_gt i; omega⟩
    have hord : m i ∣ p ^ k := by
      simpa [g, orderOf_piMulSingle, ZMod.addOrderOf_one] using orderOf_dvd_of_pow_eq_one hk
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hord
    refine ⟨a, ?_, ha⟩
    by_contra ha0; have hm1 : m i = 1 := by simp [ha, show a = 0 by omega]
    have := hm_gt i; omega
  choose a₀ ha₀_pos hm_eq using hexp
  let d₀ := Fintype.card ι
  let eFin : ι ≃ Fin d₀ := Fintype.equivFin ι
  let a₁ : Fin d₀ → ℕ := a₀ ∘ eFin.symm
  let τ : Equiv.Perm (Fin d₀) := Tuple.sortDesc a₁
  let α₀ : Fin d₀ → ℕ := a₁ ∘ τ
  have hα₀_anti : Antitone α₀ := Tuple.antitone_sortDesc a₁
  have hα₀_pos : ∀ i : Fin d₀, 1 ≤ α₀ i := fun i ↦ ha₀_pos (eFin.symm (τ i))
  let e₁ : G ≃* ∀ k : Fin d₀, Multiplicative (ZMod (p ^ α₀ k)) :=
    e₀.trans <|
      (MulEquiv.piCongrRight fun i ↦
        (ZMod.ringEquivCongr (hm_eq i)).toAddEquiv.toMultiplicative).trans <|
      (mulEquivPiCongrLeft (fun i ↦ Multiplicative (ZMod (p ^ a₀ i))) eFin.symm).symm.trans
        (mulEquivPiCongrLeft (fun j ↦ Multiplicative (ZMod (p ^ a₁ j))) τ).symm
  have hrank : Group.rank G = d₀ :=
    (le_antisymm (Group.rank_le_of_surjective e₁.symm.toMonoidHom e₁.symm.surjective)
      (Group.rank_le_of_surjective e₁.toMonoidHom e₁.surjective)).trans
      (rank_pi_multiplicative_zmod_pow (p := p) α₀ hα₀_pos)
  let α : Fin (Group.rank G) → ℕ := α₀ ∘ finCongr hrank
  have hα_anti : Antitone α := fun i j hij ↦ hα₀_anti (by simpa using hij)
  have hα_pos : ∀ i : Fin (Group.rank G), 1 ≤ α i := fun i ↦ hα₀_pos (finCongr hrank i)
  let eG : G ≃* ∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ α i)) :=
    e₁.trans (mulEquivPiCongrLeft (fun k ↦ Multiplicative (ZMod (p ^ α₀ k))) (finCongr hrank)).symm
  refine ⟨α, ⟨hα_anti, hα_pos, ⟨eG⟩⟩, fun β ⟨hβ_anti, hβ_pos, ⟨eβ⟩⟩ ↦
    eq_of_antitone_pi_multiplicative_zmod_pow_mulEquiv (p := p)
      hβ_anti hα_anti hβ_pos hα_pos (eβ.symm.trans eG)⟩

/-- Canonical antitone positive invariant-factor exponent tuple
$\alpha : \mathrm{Fin}(\mathrm{rank}(G)) \to \mathbb{N}$ of a finite commutative $p$-group $G$. -/
noncomputable def abelianExponents (hG : IsPGroup p G) : Fin (Group.rank G) → ℕ :=
  (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).exists.choose

/-- Antitonicity of `IsPGroup.abelianExponents`. -/
theorem antitone_abelianExponents (hG : IsPGroup p G) : Antitone hG.abelianExponents :=
  (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).exists.choose_spec.1

/-- Positivity (`1 ≤ α i`) of `IsPGroup.abelianExponents`. -/
theorem one_le_abelianExponents (hG : IsPGroup p G) (i : Fin (Group.rank G)) :
    1 ≤ hG.abelianExponents i :=
  (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).exists.choose_spec.2.1 i

/-- Canonical isomorphism witness $G \simeq* \prod_{i : \mathrm{Fin}(\mathrm{rank}(G))}
\mathrm{Multiplicative}(\mathbb{Z}/p^{\alpha(i)}\mathbb{Z})$. -/
theorem nonempty_mulEquiv_pi_abelianExponents (hG : IsPGroup p G) :
    Nonempty (G ≃*
      ∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ hG.abelianExponents i))) :=
  (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).exists.choose_spec.2.2

/-- Uniqueness of `IsPGroup.abelianExponents`. -/
theorem eq_abelianExponents (hG : IsPGroup p G) {β : Fin (Group.rank G) → ℕ}
    (hβ_anti : Antitone β) (hβ_pos : ∀ i, 1 ≤ β i)
    (he : Nonempty (G ≃* ∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ β i)))) :
    β = hG.abelianExponents :=
  (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).unique ⟨hβ_anti, hβ_pos, he⟩
    (hG.existsUnique_antitone_exponents_pi_multiplicative_zmod).exists.choose_spec

/-- When `Nat.card G = p ^ n`, the invariant-factor exponents sum to $n$. -/
theorem sum_abelianExponents_eq (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) :
    ∑ i : Fin (Group.rank G), hG.abelianExponents i = n := by
  have hp : p.Prime := Fact.out
  obtain ⟨e⟩ := hG.nonempty_mulEquiv_pi_abelianExponents
  have : ∀ i : Fin (Group.rank G), NeZero (p ^ hG.abelianExponents i) :=
    fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Nat.pow_right_injective hp.two_le (by
    dsimp only; rw [← Finset.prod_pow_eq_pow_sum, ← hcard, Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- Existential invariant-factor decomposition of a finite commutative $p$-group of order $p^n$. -/
theorem exists_antitone_exponents_of_natCard_eq_pow (hG : IsPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) :
    ∃ α : Fin (Group.rank G) → ℕ,
      Antitone α ∧ (∀ i, 1 ≤ α i) ∧ (∑ i, α i = n) ∧
        Nonempty (G ≃* ∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ α i))) :=
  ⟨hG.abelianExponents, hG.antitone_abelianExponents, hG.one_le_abelianExponents,
    hG.sum_abelianExponents_eq hcard, hG.nonempty_mulEquiv_pi_abelianExponents⟩

/-- Decomposition of `Group.SchurMultiplier G` for a finite commutative $p$-group $G$ in terms of
its invariant-factor exponents $\alpha = \text{`hG.abelianExponents`}$:
$M(G) \simeq+ \prod_{i : \mathrm{Fin}(\mathrm{rank}(G))}
(\mathrm{Fin}\, i \to \mathbb{Z}/p^{\alpha(i)}\mathbb{Z})$. -/
theorem nonempty_schurMultiplier_addEquiv_pi_abelianExponents (hG : IsPGroup p G) :
    Nonempty (Group.SchurMultiplier G ≃+
      ∀ i : Fin (Group.rank G), Fin i.val → ZMod (p ^ hG.abelianExponents i)) := by
  obtain ⟨e⟩ := hG.nonempty_mulEquiv_pi_abelianExponents
  exact ⟨(Wedge2.schurMultiplierAddEquiv G).trans <|
    (Wedge2.mapEquiv e).trans (Wedge2.piMultiplicativeZModAddEquiv _
      fun _ _ hij ↦ pow_dvd_pow p (hG.antitone_abelianExponents hij))⟩

/-- Exact cardinality of the Schur multiplier of a finite commutative $p$-group $G$:
$|M(G)| = p^{\sum_{i : \mathrm{Fin}(\mathrm{rank}(G))} i \cdot \alpha(i)}$. -/
theorem natCard_schurMultiplier_eq_pow_sum_abelianExponents (hG : IsPGroup p G) :
    Nat.card (Group.SchurMultiplier G) =
      p ^ (∑ i : Fin (Group.rank G), i.val * hG.abelianExponents i) := by
  have hp : p.Prime := Fact.out
  obtain ⟨e⟩ := hG.nonempty_schurMultiplier_addEquiv_pi_abelianExponents
  have : ∀ i : Fin (Group.rank G), NeZero (p ^ hG.abelianExponents i) :=
    fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul, mul_comm]

end AbelianInvariantFactors

end IsPGroup

section RaiExponentInequality

private lemma two_mul_weighted_pair_le {m k a b : ℕ} (hk : 2 * k ≤ m) (hab : b ≤ a) :
    2 * (k * a + (m - k) * b) ≤ m * (a + b) := by
  have hmul := Nat.mul_le_mul_left (m - 2 * k) hab
  nlinarith [show 2 * k + (m - 2 * k) = m by omega, show 2 * (m - k) = m + (m - 2 * k) by omega]

/-- **Refined invariant-factor exponent inequality**: for any positive integer $d \ge 1$ and any
antitone tuple $\alpha : \mathrm{Fin}\, d \to \mathbb{N}$ with
$\sum_{i : \mathrm{Fin}\, d} \alpha(i) = n$,
$2 \sum_{i : \mathrm{Fin}\, d} i \cdot \alpha(i) \le
(d - 1)\bigl(n - (\alpha_0 - \alpha_{d - 1})\bigr)$. -/
theorem two_mul_sum_fin_mul_le_of_antitone {d n : ℕ} (hd : 1 ≤ d) {α : Fin d → ℕ}
    (hα : Antitone α) (hsum : ∑ i : Fin d, α i = n) :
    2 * (∑ i : Fin d, i.val * α i) ≤
      (d - 1) * (n - (α ⟨0, hd⟩ - α ⟨d - 1, by omega⟩)) := by
  let i₀ : Fin d := ⟨0, hd⟩; let iLast : Fin d := ⟨d - 1, by omega⟩; let aLast : ℕ := α iLast
  have hlast_le (i : Fin d) : aLast ≤ α i := hα (show i.val ≤ d - 1 by omega)
  let β : Fin d → ℕ := fun i ↦ α i - aLast
  have hα_eq (i : Fin d) : α i = β i + aLast := (Nat.sub_add_cancel (hlast_le i)).symm
  have hβ_anti : Antitone β := fun i j hij ↦ Nat.sub_le_sub_right (hα hij) aLast
  have hβ_last : β iLast = 0 := Nat.sub_self aLast
  have hpair_sum :
      (∑ i : Fin d, 2 * (i.val * β i + (d - 1 - i.val) * β (Fin.rev i))) =
        4 * (∑ i : Fin d, i.val * β i) := by
    have hbij : (∑ i : Fin d, (d - 1 - i.val) * β (Fin.rev i)) = ∑ j : Fin d, j.val * β j :=
      (Finset.sum_congr rfl fun i _ ↦ by
        change (d - 1 - i.val) * β (Fin.rev i) = (Fin.rev i).val * β (Fin.rev i)
        rw [Fin.val_rev]; congr 1; omega).trans
        (Equiv.sum_comp Fin.revPerm (fun j : Fin d ↦ j.val * β j))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hbij, ← two_mul]; ring
  let g : Fin d → ℕ := fun i ↦ if i.val = 0 ∨ i.val = d - 1 then 0 else β i
  have hpt (i : Fin d) :
      2 * (i.val * β i + (d - 1 - i.val) * β (Fin.rev i)) ≤ (d - 1) * (g i + g (Fin.rev i)) := by
    by_cases hi : i.val = 0 ∨ i.val = d - 1
    · rcases hi with hi0 | hi1
      · have hrev_eq : Fin.rev i = iLast := by ext; rw [Fin.val_rev]; dsimp [iLast]; omega
        rw [hi0, zero_mul, zero_add, hrev_eq, hβ_last, mul_zero, mul_zero]; exact Nat.zero_le _
      · have hi_eq : i = iLast := by ext; exact hi1
        rw [show d - 1 - i.val = 0 by omega, zero_mul, add_zero, hi_eq, hβ_last, mul_zero,
          mul_zero]
        exact Nat.zero_le _
    · have hrev_val : (Fin.rev i).val = d - 1 - i.val := by rw [Fin.val_rev]; omega
      have hrev_ni : ¬ ((Fin.rev i).val = 0 ∨ (Fin.rev i).val = d - 1) := by omega
      rw [show g i = β i from ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
        show g (Fin.rev i) = β (Fin.rev i) from ite_eq_right_iff.mpr fun h ↦ (hrev_ni h).elim]
      rcases le_total i (Fin.rev i) with hle | hge
      · exact two_mul_weighted_pair_le (by have : i.val ≤ (Fin.rev i).val := hle; omega)
          (hβ_anti hle)
      · have h := two_mul_weighted_pair_le (m := d - 1) (k := d - 1 - i.val)
          (by have : (Fin.rev i).val ≤ i.val := hge; omega) (hβ_anti hge)
        rwa [show d - 1 - (d - 1 - i.val) = i.val by omega, add_comm ((d - 1 - i.val) * _),
          add_comm (β (Fin.rev i))] at h
  have hg_sum : (∑ i : Fin d, (d - 1) * (g i + g (Fin.rev i))) =
      2 * ((d - 1) * (∑ i : Fin d, g i)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Fintype.sum_equiv Fin.revPerm (fun i ↦ g (Fin.rev i)) g (fun _ ↦ rfl), ← two_mul]; ring
  have hβ_bound : 2 * (∑ i : Fin d, i.val * β i) ≤
      (d - 1) * (∑ i ∈ Finset.univ.erase i₀, β i) := by
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [hpair_sum, hg_sum] at hsum_le
    refine (show 2 * (∑ i : Fin d, i.val * β i) ≤ (d - 1) * (∑ i : Fin d, g i) by omega).trans
      (Nat.mul_le_mul_left (d - 1) ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      show g i₀ = 0 from ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim, zero_add]
    exact Finset.sum_le_sum fun i _ ↦ by dsimp [g]; split_ifs <;> omega
  have hexp : (∑ i : Fin d, i.val * α i) =
      (∑ i : Fin d, i.val * β i) + (∑ i : Fin d, i.val) * aLast := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hα_eq i, mul_add]
  have htri : (∑ i : Fin d, i.val) * 2 = d * (d - 1) := by
    simpa using (congrArg (· * 2) (Fin.sum_univ_eq_sum_range id d)).trans
      (Finset.sum_range_id_mul_two d)
  have hconst_lhs :
      2 * (∑ i : Fin d, i.val * α i) = 2 * (∑ i : Fin d, i.val * β i) + d * (d - 1) * aLast := by
    rw [hexp, mul_add, ← mul_assoc, mul_comm 2 (∑ i : Fin d, i.val), htri]
  have hrhs_eq : n - (α i₀ - aLast) = (∑ i ∈ Finset.univ.erase i₀, β i) + d * aLast := by
    have hn_eq : n = β i₀ + (∑ i ∈ Finset.univ.erase i₀, β i) + d * aLast := by
      rw [← hsum, Finset.sum_congr rfl fun i _ ↦ hα_eq i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [hn_eq]; change (β i₀ + (∑ i ∈ Finset.univ.erase i₀, β i) + d * aLast) - β i₀ = _; omega
  rw [hconst_lhs]; change _ ≤ (d - 1) * (n - (α i₀ - aLast))
  rw [hrhs_eq, mul_add, show (d - 1) * (d * aLast) = d * (d - 1) * aLast by ring]
  exact Nat.add_le_add_right hβ_bound _

end RaiExponentInequality

namespace IsPGroup

section AbelianMultiplierBounds

variable {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

/-- **Refined exponent bound on the Schur multiplier of a finite commutative $p$-group**:
if $|G| = p^n$, $d = \mathrm{rank}(G) \ge 1$, and $\alpha = \text{`hG.abelianExponents`}$, then
$2 \sum_{i : \mathrm{Fin}\, d} i \cdot \alpha(i) \le
(d - 1)\bigl(n - (\alpha_0 - \alpha_{d - 1})\bigr)$. -/
theorem two_mul_sum_abelianExponents_le (hG : IsPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hd : 1 ≤ Group.rank G) :
    2 * (∑ i : Fin (Group.rank G), i.val * hG.abelianExponents i) ≤
      (Group.rank G - 1) *
        (n - (hG.abelianExponents ⟨0, hd⟩ -
          hG.abelianExponents ⟨Group.rank G - 1, by omega⟩)) :=
  two_mul_sum_fin_mul_le_of_antitone hd hG.antitone_abelianExponents
    (hG.sum_abelianExponents_eq hcard)

/-- **Real-power form of the refined Schur multiplier bound** for a finite commutative $p$-group
$G$ of order $p^n$ and rank $d = \mathrm{rank}(G) \ge 1$:
$|M(G)| \le p^{(d - 1)(n - (\alpha_0 - \alpha_{d - 1})) / 2}$. -/
theorem natCard_schurMultiplier_le_rpow_refined (hG : IsPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hd : 1 ≤ Group.rank G) :
    (Nat.card (Group.SchurMultiplier G) : ℝ) ≤
      (p : ℝ) ^ (((Group.rank G : ℝ) - 1) *
        ((n : ℝ) - ((hG.abelianExponents ⟨0, hd⟩ : ℝ) -
          (hG.abelianExponents ⟨Group.rank G - 1, by omega⟩ : ℝ))) / 2) := by
  have hp : p.Prime := Fact.out
  rw [hG.natCard_schurMultiplier_eq_pow_sum_abelianExponents, Nat.cast_pow, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_
  let a₀ := hG.abelianExponents ⟨0, hd⟩
  let aL := hG.abelianExponents ⟨Group.rank G - 1, by omega⟩
  have hlast_le : aL ≤ a₀ := hG.antitone_abelianExponents (show (0 : ℕ) ≤ Group.rank G - 1 by omega)
  have hdiff_le_n : a₀ - aL ≤ n := by
    have h0_le : a₀ ≤ ∑ i : Fin (Group.rank G), hG.abelianExponents i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    rw [hG.sum_abelianExponents_eq hcard] at h0_le; omega
  have hineq_real :
      ((2 * (∑ i : Fin (Group.rank G), i.val * hG.abelianExponents i) : ℕ) : ℝ) ≤
        (((Group.rank G - 1) * (n - (a₀ - aL)) : ℕ) : ℝ) := by
    exact_mod_cast hG.two_mul_sum_abelianExponents_le hcard hd
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one,
    Nat.cast_sub hdiff_le_n, Nat.cast_sub hlast_le] at hineq_real
  linarith

/-- **General rank-order exponent bound for the Schur multiplier of a finite commutative
$p$-group**: for any finite commutative $p$-group $G$ with $|G| = p^n$, there exists $m \in
\mathbb{N}$ such that $|M(G)| = p^m$ and $2 m \le (\mathrm{rank}(G) - 1) n$ (holding unconditionally
for all $n$, including the trivial group $\mathrm{rank}(G) = 0$). -/
theorem exists_natCard_schurMultiplier_eq_pow_and_two_mul_le (hG : IsPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) :
    ∃ m : ℕ, Nat.card (Group.SchurMultiplier G) = p ^ m ∧
      2 * m ≤ (Group.rank G - 1) * n := by
  refine ⟨∑ i : Fin (Group.rank G), i.val * hG.abelianExponents i,
    hG.natCard_schurMultiplier_eq_pow_sum_abelianExponents, ?_⟩
  rcases Nat.eq_zero_or_pos (Group.rank G) with hd0 | hd
  · have : IsEmpty (Fin (Group.rank G)) := by rw [hd0]; infer_instance
    simp
  · exact (hG.two_mul_sum_abelianExponents_le hcard hd).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **Real-power rank-order bound on the Schur multiplier of a finite commutative $p$-group**:
if $|G| = p^n$ and $1 \le \mathrm{rank}(G)$, then
$|M(G)| \le p^{(\mathrm{rank}(G) - 1) n / 2}$. -/
theorem natCard_schurMultiplier_le_rpow_rank_mul (hG : IsPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hd : 1 ≤ Group.rank G) :
    (Nat.card (Group.SchurMultiplier G) : ℝ) ≤
      (p : ℝ) ^ (((Group.rank G : ℝ) - 1) * (n : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm_card, hm_le⟩ := hG.exists_natCard_schurMultiplier_eq_pow_and_two_mul_le hcard
  rw [hm_card, Nat.cast_pow, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_
  have hm_real : ((2 * m : ℕ) : ℝ) ≤ (((Group.rank G - 1) * n : ℕ) : ℝ) := by exact_mod_cast hm_le
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one] at hm_real
  linarith

/-- Nontrivial variant of `IsPGroup.natCard_schurMultiplier_le_rpow_rank_mul` using
`[Nontrivial G]`. -/
theorem natCard_schurMultiplier_le_rpow_rank_mul_of_nontrivial [Nontrivial G] (hG : IsPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) :
    (Nat.card (Group.SchurMultiplier G) : ℝ) ≤
      (p : ℝ) ^ (((Group.rank G : ℝ) - 1) * (n : ℝ) / 2) :=
  hG.natCard_schurMultiplier_le_rpow_rank_mul hcard (Group.rank_pos G)

end AbelianMultiplierBounds

section ElementaryAbelian

variable {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

/-- For an elementary abelian $p$-group $G$ of order $p^d$ (meaning $x^p = 1$ for all $x \in G$),
the minimal generator rank satisfies $\mathrm{rank}(G) = d$. -/
theorem rank_eq_of_natCard_eq_pow_of_pow_eq_one (hG : IsPGroup p G) {d : ℕ}
    (hcard : Nat.card G = p ^ d) (hexp : ∀ x : G, x ^ p = 1) :
    Group.rank G = d := by
  have hp : p.Prime := Fact.out
  have hfrat : frattini G = ⊥ := hG.frattini_eq_bot_iff.mpr ⟨inferInstance, hexp⟩
  exact Nat.pow_right_injective hp.two_le (by
    dsimp only
    rw [← hG.natCard_quotient_frattini_eq_pow_rank, hfrat,
      Nat.card_congr (QuotientGroup.quotientBot (G := G)).toEquiv, hcard])

/-- For an elementary abelian $p$-group $G$ ($x^p = 1$ for all $x \in G$), every invariant-factor
exponent equals $1$. -/
theorem abelianExponents_eq_one_of_pow_eq_one (hG : IsPGroup p G)
    (hexp : ∀ x : G, x ^ p = 1) (i : Fin (Group.rank G)) :
    hG.abelianExponents i = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e⟩ := hG.nonempty_mulEquiv_pi_abelianExponents
  let g : G := e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))
  have hpow1 : (e g i) ^ p = 1 := by rw [← Pi.pow_apply, ← map_pow, hexp g, map_one, Pi.one_apply]
  rw [e.apply_symm_apply, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hpow1
  have hdvd : p ^ hG.abelianExponents i ∣ p ^ 1 := by
    rw [pow_one]; exact (ZMod.natCast_eq_zero_iff p _).mp (Multiplicative.ofAdd.injective hpow1)
  exact le_antisymm
    ((Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (by simpa using hp.pos) hdvd))
    (hG.one_le_abelianExponents i)

private noncomputable def flattenTriangularZMod (d p : ℕ) :
    (∀ i : Fin d, Fin i.val → ZMod p) ≃+ (Fin (d * (d - 1) / 2) → ZMod p) :=
  let S := Σ i : Fin d, Fin i.val
  have hcardS : Fintype.card S = d * (d - 1) / 2 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    simpa using (Fin.sum_univ_eq_sum_range id d).trans (Finset.sum_range_id d)
  let σ : S ≃ Fin (d * (d - 1) / 2) := Fintype.equivFinOfCardEq hcardS
  ({ toFun := fun f s ↦ f s.1 s.2, invFun := fun g i j ↦ g ⟨i, j⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
      (∀ i : Fin d, Fin i.val → ZMod p) ≃+ (S → ZMod p)).trans
    (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ZMod p) σ.symm).symm.toAddEquiv

/-- **Schur multiplier of an elementary abelian $p$-group (structure)**: if $G$ is a finite
commutative $p$-group of order $p^d$ and exponent dividing $p$ ($\forall x \in G,\ x^p = 1$), then
$M(G)$ is elementary abelian of rank $\binom{d}{2} = d(d - 1)/2$:
`Nonempty (Group.SchurMultiplier G ≃+ (Fin (d * (d - 1) / 2) → ZMod p))`. -/
theorem nonempty_schurMultiplier_addEquiv_elementaryAbelian (hG : IsPGroup p G) {d : ℕ}
    (hcard : Nat.card G = p ^ d) (hexp : ∀ x : G, x ^ p = 1) :
    Nonempty (Group.SchurMultiplier G ≃+ (Fin (d * (d - 1) / 2) → ZMod p)) := by
  obtain ⟨e₀⟩ := hG.nonempty_schurMultiplier_addEquiv_pi_abelianExponents
  have hrank : Group.rank G = d := hG.rank_eq_of_natCard_eq_pow_of_pow_eq_one hcard hexp
  have hexp1 (i : Fin (Group.rank G)) : p ^ hG.abelianExponents i = p := by
    rw [hG.abelianExponents_eq_one_of_pow_eq_one hexp i, pow_one]
  let e₁ := AddEquiv.piCongrRight fun i : Fin (Group.rank G) ↦
    AddEquiv.piCongrRight fun _ : Fin i.val ↦ (ZMod.ringEquivCongr (hexp1 i)).toAddEquiv
  let e₂ :
      (∀ i : Fin (Group.rank G), Fin i.val → ZMod p) ≃+ (∀ k : Fin d, Fin k.val → ZMod p) := by
    cases hrank; exact AddEquiv.refl _
  exact ⟨e₀.trans (e₁.trans (e₂.trans (flattenTriangularZMod d p)))⟩

/-- **Schur multiplier of an elementary abelian $p$-group (exact order)**: if $G$ is a finite
commutative $p$-group of order $p^d$ satisfying $\forall x \in G,\ x^p = 1$, then
$|M(G)| = p^{d(d - 1)/2}$. -/
theorem natCard_schurMultiplier_elementaryAbelian (hG : IsPGroup p G) {d : ℕ}
    (hcard : Nat.card G = p ^ d) (hexp : ∀ x : G, x ^ p = 1) :
    Nat.card (Group.SchurMultiplier G) = p ^ (d * (d - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e⟩ := hG.nonempty_schurMultiplier_addEquiv_elementaryAbelian hcard hexp
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end ElementaryAbelian

end IsPGroup

/-! ## 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Explicit isomorphism $M(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) \simeq+
\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def schurMultiplierZModFourProdTwoAddEquiv :
    Group.SchurMultiplier (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ≃+ ZMod 2 :=
  let T := TensorProduct ℤ (Additive (Multiplicative (ZMod 4))) (Additive (Multiplicative (ZMod 2)))
  let dropLeft : ((Group.SchurMultiplier (Multiplicative (ZMod 4)) ×
      Group.SchurMultiplier (Multiplicative (ZMod 2))) × T) ≃+ T :=
    { toFun := Prod.snd, invFun := fun t ↦ ((0, 0), t),
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦
        Prod.ext (Prod.ext (Subsingleton.elim 0 x) (Subsingleton.elim 0 y)) rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  (Group.SchurMultiplier.prodAddEquiv _ _).trans <| dropLeft.trans <|
    (TensorProduct.congr (AddEquiv.additiveMultiplicative (ZMod 4)).toIntLinearEquiv
      (AddEquiv.additiveMultiplicative (ZMod 2)).toIntLinearEquiv).toAddEquiv.trans
      (ZMod.tensorProductAddEquivGcd 4 2)

/-- Exact cardinality $|M(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})| = 2$. -/
theorem natCard_schurMultiplier_zmod_four_prod_two :
    Nat.card (Group.SchurMultiplier (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) = 2 := by
  rw [Nat.card_congr schurMultiplierZModFourProdTwoAddEquiv.toEquiv, Nat.card_zmod]

/-- Non-vacuity witness: $M(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$ is nontrivial. -/
theorem nontrivial_schurMultiplier_zmod_four_prod_two :
    Nontrivial (Group.SchurMultiplier (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) :=
  schurMultiplierZModFourProdTwoAddEquiv.toEquiv.nontrivial

/-- Non-vacuity cyclic vanishing witness: $M(\mathbb{Z}/4\mathbb{Z})$ is trivial
(`Subsingleton`). -/
theorem subsingleton_schurMultiplier_zmod_four :
    Subsingleton (Group.SchurMultiplier (Multiplicative (ZMod 4))) :=
  Group.SchurMultiplier.subsingleton_of_isCyclic (Multiplicative (ZMod 4))

/-- Exact cardinality $|M(\mathbb{Z}/4\mathbb{Z})| = 1$. -/
theorem natCard_schurMultiplier_zmod_four :
    Nat.card (Group.SchurMultiplier (Multiplicative (ZMod 4))) = 1 := Nat.card_unique

end Witnesses

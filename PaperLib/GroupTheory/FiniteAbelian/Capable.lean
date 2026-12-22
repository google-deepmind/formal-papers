module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.PGroup.Frattini

import PaperLib.GroupTheory.QuotientGroup.PrimeCubeCapability
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.Algebra.GroupAction.Trivial

/-!
# Baer's Classification of Finite Capable Abelian Groups

This module establishes Baer's 1938 classification of finite capable abelian groups via canonical
invariant factors, quotient capability results for Frattini and agemo quotients, upper bounds on
the Beyl--Tappe epicenter, and sharpness witnesses.

## Main declarations

- **Baer's classification**: `CommGroup.isCapable_pi_multiplicative_zmod_of_eq_last`,
  `CommGroup.isCapable_iff_invariantFactors`.
- **Quotient capability and epicenter bounds**: `IsPGroup.isCapable_quotient_frattini`,
  `CommGroup.isCapable_quotient_agemo_pi_zmod`,
  `Group.isCapable_quotient_commutator_sup_agemo_of_abelianization_equiv`,
  `Group.epicenter_le_commutator_sup_agemo_of_abelianization_equiv`,
  `CommGroup.epicenter_lt_top_of_not_isCyclic`, `CommGroup.isCyclic_of_epicenter_eq_top`.
- **Non-vacuity and sharpness witnesses**:
  `CommGroup.isCapable_multiplicative_zmod_four_prod_zmod_four`,
  `CommGroup.not_isCapable_multiplicative_zmod_four_prod_zmod_two`.

## Source correspondence

- R. Baer, *Groups with preassigned central and central quotient group*, Trans. Amer. Math. Soc. 44
  (1938), 387--412.
- F. R. Beyl, U. Felgner, and P. Schmid, *On groups occurring as center factor groups*, J. Algebra
  61 (1979), 161--177.

## References

* Ammu E. Antony, Sathasivam K, Viji Z. Thomas, *Invariance of Schur multiplier, Bogomolov
  multiplier and the minimal number of generators under a variant of isoclinism*,
  arXiv:2207.06005 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

universe u

/-! ### 1. Baer's 1938 classification of finite capable abelian groups -/

section BaerFactorSet

attribute [local instance] TauCeti.trivialMulDistribMulAction

private def zmodScaleHom {d m : ℕ} (hdvd : d ∣ m) : ZMod d →+ ZMod m :=
  ZMod.lift d ⟨zmultiplesHom (ZMod m) ((m / d : ℕ) : ZMod m), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul,
      Nat.mul_div_cancel' hdvd, ZMod.natCast_self]⟩

private lemma zmodScaleHom_one {d m : ℕ} (hdvd : d ∣ m) :
    zmodScaleHom hdvd (1 : ZMod d) = ((m / d : ℕ) : ZMod m) := by
  rw [← Int.cast_one, zmodScaleHom, ZMod.lift_coe]
  simp

private lemma zmodScaleHom_injective {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdvd : d ∣ m) :
    Function.Injective (zmodScaleHom hdvd) := by
  rw [zmodScaleHom, ZMod.lift_injective]
  intro x hx
  simp only [zmultiplesHom_apply, zsmul_eq_mul] at hx
  have hmul : ((x * ((m / d : ℕ) : ℤ) : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    exact hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmul
  have hmd : (m : ℤ) = ((m / d : ℕ) : ℤ) * (d : ℤ) := by
    exact_mod_cast (mul_comm d (m / d) ▸ (Nat.mul_div_cancel' hdvd).symm)
  have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hd
  have hq_ne : ((m / d : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq_pos.ne'
  rw [hmd, mul_comm ((m / d : ℕ) : ℤ) (d : ℤ)] at hmul
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x d).mpr (Int.dvd_of_mul_dvd_mul_right hq_ne hmul)

private def baerCocycleBimap {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_dvd : ∀ i, n i ∣ n (Fin.last (k + 1))) :
    (∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) →*
      (∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) →*
        (Fin (k + 1) → Multiplicative (ZMod (n (Fin.last (k + 1))))) where
  toFun x :=
    { toFun := fun y i ↦
        Multiplicative.ofAdd
          (zmodScaleHom (hn_dvd i.castSucc) (x i.castSucc).toAdd *
            (y (Fin.last (k + 1))).toAdd)
      map_one' := funext fun _ ↦ by simp
      map_mul' := fun y₁ y₂ ↦ funext fun i ↦ by
        simp [Pi.mul_apply, toAdd_mul, mul_add, ofAdd_add] }
  map_one' := MonoidHom.ext fun y ↦ funext fun _ ↦ by simp
  map_mul' x₁ x₂ := MonoidHom.ext fun y ↦ funext fun i ↦ by
    simp [Pi.mul_apply, toAdd_mul, map_add, add_mul, ofAdd_add]

private lemma isCapable_pi_multiplicative_zmod_of_eq_last_aux {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_pos : ∀ i, 0 < n i) (hn_dvd : ∀ i, n i ∣ n (Fin.last (k + 1)))
    (hn_eq : n (Fin.castSucc (Fin.last k)) = n (Fin.last (k + 1))) :
    Group.IsCapable (∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) := by
  let m := n (Fin.last (k + 1))
  have hm_pos : 0 < m := hn_pos (Fin.last (k + 1))
  by_cases hm1 : m = 1
  · have hsub : ∀ i : Fin (k + 2), Subsingleton (Multiplicative (ZMod (n i))) := fun i ↦ by
      have hni1 : n i = 1 := Nat.eq_one_of_dvd_one (hm1 ▸ hn_dvd i)
      rw [hni1]
      exact Equiv.subsingleton Multiplicative.toAdd
    exact @Group.IsCapable.of_subsingleton _ _ Pi.instSubsingleton
  · let G₀ := ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))
    let M := Fin (k + 1) → Multiplicative (ZMod m)
    let β : G₀ →* G₀ →* M := baerCocycleBimap n hn_dvd
    let α : TauCeti.FactorSet G₀ M :=
      TauCeti.FactorSet.ofBimultiplicative β TauCeti.trivialMulDistribMulAction_smul
    have hcenter : Subgroup.center α.Extension = (TauCeti.FactorSet.rightHom α).ker := by
      refine le_antisymm ?_ ?_
      · intro u hu
        rw [MonoidHom.mem_ker, TauCeti.FactorSet.rightHom_apply]
        funext j
        change u.right j = 1
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · let y' : G₀ :=
            Pi.mulSingle (Fin.castSucc (Fin.last k)) (Multiplicative.ofAdd (1 : ZMod _))
          have hcomm : ⁅u, α.canonicalSection y'⁆ = 1 :=
            commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp hu (α.canonicalSection y')).symm
          rw [TauCeti.FactorSet.commutatorElement_eq_inl _
            TauCeti.trivialMulDistribMulAction_smul, TauCeti.FactorSet.canonicalSection_apply,
            ← (TauCeti.FactorSet.inl α).map_one,
            (TauCeti.FactorSet.inl_injective α).eq_iff, div_eq_one] at hcomm
          have hcoord := congrFun hcomm (Fin.last k)
          rw [TauCeti.FactorSet.ofBimultiplicative_apply,
            TauCeti.FactorSet.ofBimultiplicative_apply] at hcoord
          have h1 : β u.right y' (Fin.last k) = 1 := by
            simp [β, baerCocycleBimap, y']
          have h2 : β y' u.right (Fin.last k) =
              Multiplicative.ofAdd ((u.right (Fin.last (k + 1))).toAdd) := by
            have hscale : zmodScaleHom (hn_dvd (Fin.castSucc (Fin.last k))) (1 : ZMod _) =
                (1 : ZMod m) := by
              rw [zmodScaleHom_one, show n (Fin.castSucc (Fin.last k)) = m from hn_eq,
                Nat.div_self hm_pos, Nat.cast_one]
            simp [β, baerCocycleBimap, y', Pi.mulSingle_eq_same, hscale]
          rw [h1, h2] at hcoord
          simpa using hcoord.symm
        · let y : G₀ := Pi.mulSingle (Fin.last (k + 1)) (Multiplicative.ofAdd (1 : ZMod m))
          have hcomm : ⁅u, α.canonicalSection y⁆ = 1 :=
            commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp hu (α.canonicalSection y)).symm
          rw [TauCeti.FactorSet.commutatorElement_eq_inl _
            TauCeti.trivialMulDistribMulAction_smul, TauCeti.FactorSet.canonicalSection_apply,
            ← (TauCeti.FactorSet.inl α).map_one,
            (TauCeti.FactorSet.inl_injective α).eq_iff, div_eq_one] at hcomm
          have hcoord := congrFun hcomm i
          rw [TauCeti.FactorSet.ofBimultiplicative_apply,
            TauCeti.FactorSet.ofBimultiplicative_apply] at hcoord
          have hne : i.castSucc ≠ Fin.last (k + 1) := by
            intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
          have h1 : β u.right y i = Multiplicative.ofAdd
              (zmodScaleHom (hn_dvd i.castSucc) (u.right i.castSucc).toAdd) := by
            simp [β, baerCocycleBimap, y, Pi.mulSingle_eq_same]
          have h2 : β y u.right i = 1 := by
            dsimp only [β, baerCocycleBimap, y, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [Pi.mulSingle_eq_of_ne hne]
            simp
          rw [h1, h2] at hcoord
          have hzero : zmodScaleHom (hn_dvd i.castSucc) (u.right i.castSucc).toAdd = 0 :=
            Multiplicative.ofAdd.injective hcoord
          have hinj := zmodScaleHom_injective (hn_pos i.castSucc) hm_pos (hn_dvd i.castSucc)
          exact Multiplicative.toAdd.injective (by simpa using hinj (hzero.trans (map_zero _).symm))
      · rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
        exact (TauCeti.FactorSet.range_inl_le_center_iff α).mpr
          TauCeti.trivialMulDistribMulAction_smul
    refine ⟨⟨α.Extension, inferInstance, ⟨?_⟩⟩⟩
    exact (QuotientGroup.quotientMulEquivOfEq hcenter).trans
      (QuotientGroup.quotientKerEquivOfSurjective (TauCeti.FactorSet.rightHom α)
        (TauCeti.FactorSet.rightHom_surjective α))

end BaerFactorSet

private def piMultiplicativeCast {m r : ℕ} (hmr : m = r) (f : Fin r → ℕ) :
    (∀ i : Fin m, Multiplicative (ZMod (f (i.cast hmr)))) ≃*
      (∀ i : Fin r, Multiplicative (ZMod (f i))) := by
  cases hmr
  exact MulEquiv.refl _

namespace CommGroup

/-- **Baer's sufficient condition for finite abelian capability**: a finite direct product of cyclic
groups $\prod_{i=0}^{k+1} C_{n_i}$ with $0 < n_i \mid n_{k+1}$ and $n_k = n_{k+1}$ is capable. -/
theorem isCapable_pi_multiplicative_zmod_of_eq_last {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_pos : ∀ i, 0 < n i) (hn_dvd : ∀ i, n i ∣ n (Fin.last (k + 1)))
    (hn_eq : n (Fin.castSucc (Fin.last k)) = n (Fin.last (k + 1))) :
    Group.IsCapable (∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) :=
  isCapable_pi_multiplicative_zmod_of_eq_last_aux n hn_pos hn_dvd hn_eq

/-- **Baer's 1938 Classification of Finite Capable Abelian Groups**: a finite commutative group $G$
is capable if and only if either $G$ is trivial (so its invariant-factor chain is empty) or $G$ has
rank at least $2$ and its largest two invariant factors are equal. -/
theorem isCapable_iff_invariantFactors (G : Type u) [CommGroup G] [Finite G] :
    Group.IsCapable G ↔
      CommGroup.invariantFactors G = [] ∨
        ∃ h : 2 ≤ (CommGroup.invariantFactors G).length,
          (CommGroup.invariantFactors G)[(CommGroup.invariantFactors G).length - 2] =
            (CommGroup.invariantFactors G)[(CommGroup.invariantFactors G).length - 1] := by
  let d := CommGroup.invariantFactors G
  have hd := CommGroup.isInvariantFactorChain_invariantFactors G
  constructor
  · intro hcap
    by_cases hnil : d = []
    · exact Or.inl hnil
    · have hlen2 : 2 ≤ d.length := by
        by_contra hle
        push Not at hle
        have hlt : d.length ≤ 1 := Nat.lt_succ_iff.mp hle
        have : IsCyclic G :=
          CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr hlt
        have : Nontrivial G := not_subsingleton_iff_nontrivial.mp
          (mt CommGroup.invariantFactors_eq_nil_iff.mpr hnil)
        exact Group.not_isCapable_of_isCyclic hcap
      refine Or.inr ⟨hlen2, ?_⟩
      let i₂ : Fin d.length := ⟨d.length - 2, by omega⟩
      let i₁ : Fin d.length := ⟨d.length - 1, by omega⟩
      let a := d[i₂]
      let b := d[i₁]
      have ha_dvd_b : a ∣ b := hd.dvd_of_le (Fin.mk_le_mk.mpr (by omega))
      refine Nat.dvd_antisymm ha_dvd_b ?_
      obtain ⟨E, _, ⟨e⟩⟩ := Group.IsCapable.exists_quotient_center_mulEquiv (G := G)
      obtain ⟨eG⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
      let φ : E →* ∀ i : Fin d.length, Multiplicative (ZMod d[i]) :=
        (eG.toMonoidHom.comp e.toMonoidHom).comp (QuotientGroup.mk' (Subgroup.center E))
      have hφ_surj : Function.Surjective φ :=
        (eG.surjective.comp e.surjective).comp (QuotientGroup.mk'_surjective _)
      have hφ_ker : φ.ker = Subgroup.center E := by
        ext x
        simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          QuotientGroup.mk'_apply, EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
      have hcomm : _root_.commutator E ≤ Subgroup.center E :=
        hφ_ker ▸ Group.Abelianization.commutator_le_ker φ
      let g_last : ∀ i : Fin d.length, Multiplicative (ZMod d[i]) :=
        Pi.mulSingle i₁ (Multiplicative.ofAdd (1 : ZMod b))
      obtain ⟨z₀, hz₀⟩ := hφ_surj g_last
      have hz₀_a_cen : z₀ ^ a ∈ Subgroup.center E := by
        refine Subgroup.mem_center_iff.mpr fun u ↦ ?_
        refine commutatorElement_eq_one_iff_mul_comm.mp ?_
        let j : ℕ := (φ u i₁).toAdd.val
        let v : E := u * (z₀ ^ j)⁻¹
        have hv_pow_ker : v ^ a ∈ φ.ker := by
          rw [MonoidHom.mem_ker]
          funext i
          dsimp only [v]
          rw [map_pow, Pi.pow_apply, map_mul, map_inv, map_pow, hz₀,
            Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, Pi.one_apply]
          by_cases hi : i = i₁
          · subst hi
            have : NeZero d[i₁] := ⟨(hd.pos (List.getElem_mem i₁.isLt)).ne'⟩
            have hpowj : (g_last i₁) ^ j = φ u i₁ := by
              dsimp only [g_last]
              rw [Pi.mulSingle_eq_same]
              apply Multiplicative.toAdd.injective
              rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
            rw [hpowj, mul_inv_cancel, one_pow]
          · dsimp only [g_last]
            rw [Pi.mulSingle_eq_of_ne hi, one_pow, inv_one, mul_one]
            have hdi_dvd : d[i] ∣ a := hd.dvd_of_le (Fin.mk_le_mk.mpr (by
              have hval : i.val ≠ d.length - 1 := fun h ↦ hi (Fin.ext h)
              omega))
            have hpow_zmod : ∀ z : ZMod d[i], a • z = 0 := fun z ↦ by
              obtain ⟨q, hq⟩ := hdi_dvd
              rw [hq, mul_nsmul', ZModModule.char_nsmul_eq_zero]
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_one]
            exact hpow_zmod _
        have hv_a_cen : v ^ a ∈ Subgroup.center E := hφ_ker ▸ hv_pow_ker
        have hu_eq : u = v * z₀ ^ j := (inv_mul_cancel_right u (z₀ ^ j)).symm
        rw [hu_eq, ← QuotientGroup.centralCommutator_mk le_rfl (v * z₀ ^ j) (z₀ ^ a),
          QuotientGroup.mk_mul, QuotientGroup.centralCommutator_mul_left hcomm,
          QuotientGroup.centralCommutator_mk, QuotientGroup.centralCommutator_mk,
          Subgroup.commutatorElement_pow_right_of_commutator_le_center hcomm v z₀ a,
          ← Subgroup.commutatorElement_pow_left_of_commutator_le_center hcomm v z₀ a,
          (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hv_a_cen z₀).symm),
          Subgroup.commutatorElement_pow_left_of_commutator_le_center hcomm z₀ (z₀ ^ a) j,
          Subgroup.commutatorElement_pow_right_of_commutator_le_center hcomm z₀ z₀ a,
          commutatorElement_self, one_pow, one_pow, mul_one]
      have hφ_za : φ (z₀ ^ a) = 1 := by
        rw [← MonoidHom.mem_ker, hφ_ker]
        exact hz₀_a_cen
      rw [map_pow, hz₀] at hφ_za
      have hcoord := congrFun hφ_za i₁
      simp only [Pi.pow_apply, Pi.one_apply, g_last, Pi.mulSingle_eq_same] at hcoord
      have ha_zmod : (a : ZMod b) = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hcoord
      exact (ZMod.natCast_eq_zero_iff a b).mp ha_zmod
  · rintro (hnil | ⟨hlen2, heq⟩)
    · have : Subsingleton G := CommGroup.invariantFactors_eq_nil_iff.mp hnil
      exact Group.IsCapable.of_subsingleton
    · obtain ⟨eG⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
      have hlen2' : 2 ≤ d.length := hlen2
      let k := d.length - 2
      have hkm : k + 2 = d.length := Nat.sub_add_cancel hlen2'
      let f : Fin d.length → ℕ := fun i ↦ d[i]
      let n : Fin (k + 2) → ℕ := fun i ↦ f (i.cast hkm)
      have hn_pos : ∀ i, 0 < n i := fun i ↦ hd.pos (List.getElem_mem (i.cast hkm).isLt)
      have hn_dvd : ∀ i, n i ∣ n (Fin.last (k + 1)) := fun i ↦
        hd.dvd_of_le (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ i.isLt))
      have hn_eq : n (Fin.castSucc (Fin.last k)) = n (Fin.last (k + 1)) := by
        have hidx1 : Fin.cast hkm (Fin.castSucc (Fin.last k)) = ⟨d.length - 2, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last, k])
        have hidx2 : Fin.cast hkm (Fin.last (k + 1)) = ⟨d.length - 1, by omega⟩ :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_last]
            dsimp only [d, k] at *
            omega)
        dsimp only [n, f]
        exact (congrArg (fun j : Fin d.length ↦ d[j]) hidx1).trans
          (heq.trans (congrArg (fun j : Fin d.length ↦ d[j]) hidx2.symm))
      have hcap0 := isCapable_pi_multiplicative_zmod_of_eq_last n hn_pos hn_dvd hn_eq
      exact @Group.IsCapable.of_mulEquiv_univ _ G _ _ hcap0
        ((piMultiplicativeCast hkm f).trans eG.symm)

end CommGroup

/-! ### 2. Quotient capability for Frattini, agemo, and finite abelian epicenter bounds -/

namespace IsPGroup

/-- Every non-cyclic finite $p$-group ($p$ prime) has a capable Frattini quotient
$G / \Phi(G)$. -/
theorem isCapable_quotient_frattini {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) : Group.IsCapable (G ⧸ frattini G) := by
  have hrank : 2 ≤ Group.rank G := by
    by_contra hle
    push Not at hle
    exact hnc (Group.isCyclic_iff_rank_le_one.mpr (Nat.lt_succ_iff.mp hle))
  obtain ⟨eF⟩ := hG.nonempty_quotient_frattini_mulEquiv
  let k := Group.rank G - 2
  have hk : k + 2 = Group.rank G := by omega
  let eProd :
      (∀ _ : Fin (k + 2), Multiplicative (ZMod p)) ≃*
        Multiplicative (Fin (Group.rank G) → ZMod p) :=
    (piMultiplicativeCast hk (fun _ ↦ p)).trans
      (MulEquiv.piMultiplicative (fun _ : Fin (Group.rank G) ↦ ZMod p))
  have hcap0 := CommGroup.isCapable_pi_multiplicative_zmod_of_eq_last
    (fun _ : Fin (k + 2) ↦ p) (fun _ ↦ (Fact.out : p.Prime).pos) (fun _ ↦ dvd_rfl) rfl
  exact @Group.IsCapable.of_mulEquiv_univ _ _ _ _ hcap0 (eProd.trans eF.symm)

end IsPGroup

namespace CommGroup

private lemma dvd_of_le_succ_chain {k : ℕ} {n : Fin (k + 2) → ℕ}
    (hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ) :
    ∀ {a b : ℕ} (ha : a < k + 2) (hb : b < k + 2), a ≤ b → n ⟨a, ha⟩ ∣ n ⟨b, hb⟩ := by
  intro a b ha hb hab
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact dvd_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact dvd_rfl
    · have ha' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb_lt : b < k + 2 := Nat.lt_of_succ_lt hb
      exact dvd_trans (ih hb_lt ha') (hn_dvd ⟨b, by omega⟩)

/-- If $n_0 \mid n_1 \mid \cdots \mid n_{k+1}$ is a divisibility chain of positive integers, then
quotienting $\prod_{i=0}^{k+1} C_{n_i}$ by $\mho_1(n_k, \prod_{i=0}^{k+1} C_{n_i})$ produces a
capable group (isomorphic to $\prod_{i=0}^k C_{n_i} \times C_{n_k}$). -/
theorem isCapable_quotient_agemo_pi_zmod {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_pos : ∀ i, 0 < n i) (hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ) :
    let m := n (Fin.castSucc (Fin.last k))
    Group.IsCapable
      ((∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) ⧸ (⊤ : Subgroup _).agemo m 1) := by
  intro m
  let G₀ := ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))
  let n' : Fin (k + 2) → ℕ := fun i ↦ if i = Fin.last (k + 1) then m else n i
  let H₀ := ∀ i : Fin (k + 2), Multiplicative (ZMod (n' i))
  have hm_pos : 0 < m := hn_pos (Fin.castSucc (Fin.last k))
  have hn_chain : ∀ {i j : Fin (k + 2)}, i ≤ j → n i ∣ n j := fun {i j} hij ↦
    dvd_of_le_succ_chain hn_dvd i.isLt j.isLt hij
  have hn'_pos : ∀ i, 0 < n' i := fun i ↦ by
    dsimp only [n']; split_ifs <;> [exact hm_pos; exact hn_pos i]
  have hn'_last : n' (Fin.last (k + 1)) = m := by simp [n']
  have hn'_dvd_m : ∀ i, n' i ∣ m := fun i ↦ by
    dsimp only [n']; split_ifs with h
    · exact dvd_rfl
    · exact hn_chain (Fin.mk_le_mk.mpr (by
        have hi : i.val ≠ k + 1 := fun hv ↦ h (Fin.ext hv)
        have hi_lt := i.isLt
        simp only [Fin.val_last]; omega))
  have hn'_dvd_n : ∀ i, n' i ∣ n i := fun i ↦ by
    dsimp only [n']; split_ifs with h
    · rw [h]
      exact hn_dvd (Fin.last k)
    · exact dvd_rfl
  have hn'_eq : n' (Fin.castSucc (Fin.last k)) = n' (Fin.last (k + 1)) := by
    have hne : Fin.castSucc (Fin.last k) ≠ Fin.last (k + 1) := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    calc n' (Fin.castSucc (Fin.last k)) = m := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      _ = n' (Fin.last (k + 1)) := (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim).symm
  let ψ : G₀ →* H₀ :=
    { toFun := fun x i ↦
        Multiplicative.ofAdd (ZMod.castHom (hn'_dvd_n i) (ZMod (n' i)) (x i).toAdd)
      map_one' := funext fun i ↦ by
        change Multiplicative.ofAdd (ZMod.castHom (hn'_dvd_n i) (ZMod (n' i))
          (Multiplicative.toAdd 1)) = 1
        simp
      map_mul' := fun x y ↦ funext fun i ↦ by
        change Multiplicative.ofAdd (ZMod.castHom (hn'_dvd_n i) (ZMod (n' i))
          (Multiplicative.toAdd (x i * y i))) =
          Multiplicative.ofAdd (ZMod.castHom (hn'_dvd_n i) (ZMod (n' i)) (x i).toAdd) *
            Multiplicative.ofAdd (ZMod.castHom (hn'_dvd_n i) (ZMod (n' i)) (y i).toAdd)
        simp [toAdd_mul, map_add, ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    choose g hg using fun i ↦ ZMod.castHom_surjective (hn'_dvd_n i) (y i).toAdd
    refine ⟨fun i ↦ Multiplicative.ofAdd (g i), funext fun i ↦ Multiplicative.toAdd.injective ?_⟩
    dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [toAdd_ofAdd, toAdd_ofAdd, hg i]
  have hψ_ker : (⊤ : Subgroup G₀).agemo m 1 = ψ.ker := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.agemo_le_iff]
      intro x _
      rw [pow_one, MonoidHom.mem_ker]
      funext i
      apply Multiplicative.toAdd.injective
      dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Pi.pow_apply, toAdd_pow, toAdd_ofAdd, map_nsmul, Pi.one_apply, toAdd_one]
      obtain ⟨q, hq⟩ := hn'_dvd_m i
      rw [hq, mul_nsmul', ZModModule.char_nsmul_eq_zero]
    · intro x hx
      rw [MonoidHom.mem_ker] at hx
      rw [Subgroup.mem_top_agemo_iff_exists_pow, pow_one]
      have hcoord : ∀ i : Fin (k + 2), ∃ y_i : ZMod (n i), m • y_i = (x i).toAdd := fun i ↦ by
        have hxi0 : ZMod.castHom (hn'_dvd_n i) (ZMod (n' i)) (x i).toAdd = 0 := by
          have h0 := congrArg Multiplicative.toAdd (congrFun hx i)
          rw [Pi.one_apply, toAdd_one] at h0
          exact h0
        by_cases hi : i = Fin.last (k + 1)
        · have hn'i : n' i = m := by simp [n', hi]
          have hval_eq : ((x i).toAdd.val : ZMod (n i)) = (x i).toAdd := by
            have : NeZero (n i) := ⟨(hn_pos i).ne'⟩
            exact ZMod.natCast_zmod_val (x i).toAdd
          have hcast_val : ((x i).toAdd.val : ZMod (n' i)) = 0 := by
            have h0 := hxi0
            nth_rw 1 [← hval_eq] at h0
            simpa only [map_natCast] using h0
          have hm_dvd_val : m ∣ (x i).toAdd.val := by
            have hdvd' := (ZMod.natCast_eq_zero_iff (x i).toAdd.val (n' i)).mp hcast_val
            rwa [hn'i] at hdvd'
          refine ⟨((x i).toAdd.val / m : ℕ), ?_⟩
          rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hm_dvd_val, hval_eq]
        · have hn'i : n' i = n i := by simp [n', hi]
          have hxi_eq : (x i).toAdd = 0 := by
            have hval_eq : ((x i).toAdd.val : ZMod (n i)) = (x i).toAdd := by
              have : NeZero (n i) := ⟨(hn_pos i).ne'⟩
              exact ZMod.natCast_zmod_val (x i).toAdd
            have h0 := hxi0
            nth_rw 1 [← hval_eq] at h0
            simp only [map_natCast] at h0
            have hdvd' : n' i ∣ (x i).toAdd.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
            rw [hn'i] at hdvd'
            rw [← hval_eq]
            exact (ZMod.natCast_eq_zero_iff (x i).toAdd.val (n i)).mpr hdvd'
          exact ⟨0, by rw [nsmul_zero, hxi_eq]⟩
      choose y hy using hcoord
      refine ⟨fun i ↦ Multiplicative.ofAdd (y i), funext fun i ↦ Multiplicative.toAdd.injective ?_⟩
      rw [Pi.pow_apply, toAdd_pow, toAdd_ofAdd, hy i]
  have hcapH : Group.IsCapable H₀ :=
    isCapable_pi_multiplicative_zmod_of_eq_last n' hn'_pos (fun i ↦ hn'_last ▸ hn'_dvd_m i) hn'_eq
  exact @Group.IsCapable.of_mulEquiv H₀ _ _ _ hcapH
    ((QuotientGroup.quotientMulEquivOfEq hψ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).symm

end CommGroup

namespace Group

private lemma pos_of_abelianization_equiv_pi_zmod {G : Type u} [Group G] [Finite G] {k : ℕ}
    (n : Fin (k + 2) → ℕ)
    (e : Group.Abelianization G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) :
    ∀ i, 0 < n i := fun i ↦ by
  have : Finite (Group.Abelianization G) := Quotient.finite _
  have : Finite (∀ j : Fin (k + 2), Multiplicative (ZMod (n j))) := Finite.of_equiv _ e.toEquiv
  have : Finite (Multiplicative (ZMod (n i))) :=
    Finite.of_injective (Pi.mulSingle (M := fun j ↦ Multiplicative (ZMod (n j))) i)
      (Pi.mulSingle_injective i)
  have hfin : Finite (ZMod (n i)) := Finite.of_equiv _ Multiplicative.toAdd
  exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hfin; exact not_finite (ZMod 0)

/-- If the abelianization of a finite group $G$ is isomorphic to a cyclic product
$\prod_{i=0}^{k+1} C_{n_i}$ with $n_0 \mid n_1 \mid \cdots \mid n_{k+1}$, then
$G / ([G, G] \cdot \mho_1(n_k, G))$ is capable. -/
theorem isCapable_quotient_commutator_sup_agemo_of_abelianization_equiv
    {G : Type u} [Group G] [Finite G] {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ)
    (e : Group.Abelianization G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) :
    Group.IsCapable
      (G ⧸ (commutator G ⊔ (⊤ : Subgroup G).agemo (n (Fin.castSucc (Fin.last k))) 1)) := by
  let m := n (Fin.castSucc (Fin.last k))
  let G₀ := ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))
  have hn_pos := pos_of_abelianization_equiv_pi_zmod n e
  let f : G →* G₀ := e.toMonoidHom.comp Group.Abelianization.of
  have hf_surj : Function.Surjective f := e.surjective.comp QuotientGroup.mk_surjective
  have hf_ker : f.ker = commutator G := by
    ext x
    simp [f, Group.Abelianization.ker_of]
  let q₀ : G₀ →* G₀ ⧸ (⊤ : Subgroup G₀).agemo m 1 := QuotientGroup.mk' _
  let Φ : G →* G₀ ⧸ (⊤ : Subgroup G₀).agemo m 1 := q₀.comp f
  have hΦ_surj : Function.Surjective Φ := (QuotientGroup.mk'_surjective _).comp hf_surj
  have hΦ_ker : commutator G ⊔ (⊤ : Subgroup G).agemo m 1 = Φ.ker := by
    have hcomap := Subgroup.comap_agemo_of_surjective (p := m) (k := 1) hf_surj (⊤ : Subgroup G₀)
    rw [Subgroup.comap_top, hf_ker, sup_comm] at hcomap
    refine hcomap.trans ?_
    ext x
    simp [Φ, q₀]
  have hcap0 := CommGroup.isCapable_quotient_agemo_pi_zmod n hn_pos hn_dvd
  exact @Group.IsCapable.of_mulEquiv_univ _ _ _ _ hcap0
    ((QuotientGroup.quotientMulEquivOfEq hΦ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj)).symm

/-- If the abelianization of a finite group $G$ is isomorphic to a cyclic product
$\prod_{i=0}^{k+1} C_{n_i}$ with $n_0 \mid n_1 \mid \cdots \mid n_{k+1}$, then the Beyl--Tappe
epicenter satisfies $\mathrm{epicenter}(G) \le [G, G] \cdot \mho_1(n_k, G)$. -/
theorem epicenter_le_commutator_sup_agemo_of_abelianization_equiv
    {G : Type u} [Group G] [Finite G] {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ)
    (e : Group.Abelianization G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) :
    Group.epicenter G ≤
      commutator G ⊔ (⊤ : Subgroup G).agemo (n (Fin.castSucc (Fin.last k))) 1 :=
  epicenter_le_of_isCapable_quotient
    (isCapable_quotient_commutator_sup_agemo_of_abelianization_equiv n hn_dvd e)

end Group

namespace CommGroup

/-- Every non-cyclic finite commutative group has strictly proper epicenter
$\mathrm{epicenter}(G) < \top$. -/
theorem epicenter_lt_top_of_not_isCyclic {G : Type u} [CommGroup G] [Finite G]
    (hnc : ¬ IsCyclic G) : Group.epicenter G < ⊤ := by
  let d := CommGroup.invariantFactors G
  have hd := CommGroup.isInvariantFactorChain_invariantFactors G
  have hlen2 : 2 ≤ d.length := by
    by_contra hle
    push Not at hle
    exact hnc (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr
      (Nat.lt_succ_iff.mp hle))
  let k := d.length - 2
  have hkm : k + 2 = d.length := by omega
  let f : Fin d.length → ℕ := fun i ↦ d[i]
  let n : Fin (k + 2) → ℕ := fun i ↦ f (i.cast hkm)
  have hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ := fun i ↦
    hd.dvd_of_le (Fin.mk_le_mk.mpr (by simp))
  obtain ⟨eG⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
  let eProd : G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i)) :=
    eG.trans (piMultiplicativeCast hkm f).symm
  let eAb : Group.Abelianization G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i)) :=
    (Group.Abelianization.equivOfComm (H := G)).symm.trans eProd
  let m := n (Fin.castSucc (Fin.last k))
  have hepi_le : Group.epicenter G ≤ (⊤ : Subgroup G).agemo m 1 := by
    have hle := Group.epicenter_le_commutator_sup_agemo_of_abelianization_equiv n hn_dvd eAb
    have hcomm_bot : _root_.commutator G = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))
    rwa [hcomm_bot, bot_sup_eq] at hle
  refine lt_of_le_of_lt hepi_le (lt_top_iff_ne_top.mpr fun htop ↦ ?_)
  let b := n (Fin.last (k + 1))
  have hm_gt1 : 1 < m := hd.one_lt (List.getElem_mem ((Fin.castSucc (Fin.last k)).cast hkm).isLt)
  have hm_dvd_b : m ∣ b := hn_dvd (Fin.last k)
  let g_last : ∀ i : Fin (k + 2), Multiplicative (ZMod (n i)) :=
    Pi.mulSingle (Fin.last (k + 1)) (Multiplicative.ofAdd (1 : ZMod b))
  let x : G := eProd.symm g_last
  have hx_mem : x ∈ (⊤ : Subgroup G).agemo m 1 := by
    rw [htop]
    exact Subgroup.mem_top x
  obtain ⟨y, hy⟩ := (Subgroup.mem_top_agemo_iff_exists_pow (G := G) (p := m) (k := 1)).mp hx_mem
  rw [pow_one] at hy
  have heq : (eProd y (Fin.last (k + 1))).toAdd * m = (1 : ZMod b) := by
    have h1 := congrFun (congrArg eProd hy) (Fin.last (k + 1))
    rw [map_pow, Pi.pow_apply, MulEquiv.apply_symm_apply] at h1
    dsimp only [g_last] at h1
    rw [Pi.mulSingle_eq_same] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simpa [toAdd_pow, nsmul_eq_mul, mul_comm] using h2
  have h01 : (0 : ZMod m) = (1 : ZMod m) := by
    have hcast := congrArg (ZMod.castHom hm_dvd_b (ZMod m)) heq
    simp only [map_mul, map_natCast, map_one, ZMod.natCast_self, mul_zero] at hcast
    exact hcast
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hm_gt1).ne'⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm_gt1.ne'
  exact zero_ne_one h01

/-- **Unicentral Finite Abelian Groups Are Cyclic**: if a finite commutative group $G$ satisfies
$\mathrm{epicenter}(G) = \top$, then $G$ is cyclic. -/
theorem isCyclic_of_epicenter_eq_top {G : Type u} [CommGroup G] [Finite G]
    (h : Group.epicenter G = ⊤) : IsCyclic G := by
  by_contra hnc
  exact absurd h (epicenter_lt_top_of_not_isCyclic hnc).ne

end CommGroup

/-! ### 3. Non-vacuity and sharpness witnesses -/

namespace CommGroup

/-- Non-vacuity witness: $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (multiplicative)
has equal last two invariant factors $[4, 4]$ and is capable. -/
theorem isCapable_multiplicative_zmod_four_prod_zmod_four :
    Group.IsCapable (Multiplicative (ZMod 4 × ZMod 4)) := by
  let e : (∀ _ : Fin 2, Multiplicative (ZMod 4)) ≃* Multiplicative (ZMod 4 × ZMod 4) :=
    { toFun := fun f ↦ Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd)
      invFun := fun x i ↦ Fin.cases (Multiplicative.ofAdd x.toAdd.1)
        (fun _ ↦ Multiplicative.ofAdd x.toAdd.2) i
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcap := isCapable_pi_multiplicative_zmod_of_eq_last (k := 0) (fun _ ↦ 4)
    (fun _ ↦ by decide) (fun _ ↦ dvd_rfl) rfl
  exact Group.IsCapable.of_mulEquiv e

/-- Sharpness witness: $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (multiplicative)
has invariant factors $[2, 4]$ with unequal last two entries and is **not** capable. -/
theorem not_isCapable_multiplicative_zmod_four_prod_zmod_two :
    ¬ Group.IsCapable (Multiplicative (ZMod 4 × ZMod 2)) := by
  have hinv :
      CommGroup.invariantFactors (Multiplicative (ZMod 4 × ZMod 2)) = [2, 4] := by
    rw [CommGroup.invariantFactors_def]
    have hcongr := AddCommGroup.invariantFactors_congr
      (AddEquiv.additiveMultiplicative (ZMod 4 × ZMod 2))
    rw [hcongr, AddCommGroup.invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)]
    decide
  intro hcap
  obtain hnil | ⟨_, heq⟩ := (isCapable_iff_invariantFactors _).mp hcap
  · rw [hinv] at hnil
    cases hnil
  · simp [hinv] at heq

end CommGroup

end

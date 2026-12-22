module

public import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviConverse
public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.DihedralPermutability
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Auxiliary Infrastructure for Mousavi's Theorem on Finite $p$-Groups

This module establishes the converse direction ($\gamma(G) = 2$) for all four $2$-group families
in Mousavi's classification (1999) of finite $p$-groups with exactly two conjugacy classes of
non-normal subgroups, together with general $\gamma(G) = 2$ structural API.

## Main declarations

- **General $\gamma(G) = 2$ API**:
  - `Group.nonNormalConjClassCount_eq_of_ker_le_nonNormal`: invariance of $\gamma(G)$ under
    surjective homomorphisms whose kernel lies in every non-normal subgroup.
- **Converse direction ($\gamma(G) = 2$) for the four $2$-group families**:
  - `Group.nonNormalConjClassCount_dihedralGroup_four`: $\gamma(D_8) = 2$.
  - `Group.nonNormalConjClassCount_quaternionGroup_four`: $\gamma(Q_{16}) = 2$.
  - `Group.nonNormalConjClassCount_splitMetacyclic_two_pow_four`:
    $\gamma(M(2^n, 4, 1 + 2^{n-1})) = 2$ for every $n \ge 2$.
  - `Group.nonNormalConjClassCount_z4_semidirect_z4`:
    $\gamma(\mathbb{Z}_4 \rtimes \mathbb{Z}_4) = 2$.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

/-! ### 1. General $\gamma(G) = 2$ API -/

section GammaTwoAPI

variable {G G' : Type*} [Group G] [Group G']

/-- Two elements in a `ConjAct G`-orbit are simultaneously normal or non-normal. -/
lemma normal_iff_of_mem_orbit {H K : Subgroup G} (h : K ∈ MulAction.orbit (ConjAct G) H) :
    K.Normal ↔ H.Normal := by
  rcases h with ⟨g, rfl⟩
  change (g • H).Normal ↔ H.Normal
  rw [conjAct_smul_eq]
  let e := MulAut.conj (ConjAct.ofConjAct g)
  change (H.map e.toMonoidHom).Normal ↔ H.Normal
  refine ⟨fun hN ↦ ?_, fun hN ↦ hN.map e.toMonoidHom e.surjective⟩
  have h1 : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
    rw [Subgroup.map_map]; simp
  rw [← h1]
  exact hN.map e.symm.toMonoidHom e.symm.surjective

/-- If `f : G →* G'` is a surjective homomorphism of groups whose kernel is contained in
every non-normal subgroup of `G`, then `nonNormalConjClassCount G = nonNormalConjClassCount G'`. -/
theorem nonNormalConjClassCount_eq_of_ker_le_nonNormal
    (f : G →* G') (hf : Function.Surjective f)
    (hker : ∀ H : Subgroup G, ¬ H.Normal → f.ker ≤ H) :
    nonNormalConjClassCount G = nonNormalConjClassCount G' := by
  rw [nonNormalConjClassCount_def, nonNormalConjClassCount_def]
  have hcomap_norm : ∀ K : Subgroup G', (K.comap f).Normal ↔ K.Normal := by
    intro K
    refine ⟨fun h ↦ ?_, fun h ↦ h.comap f⟩
    have h1 := h.map f hf
    rwa [Subgroup.map_comap_eq_self_of_surjective hf] at h1
  have hmap_norm : ∀ H : Subgroup G, ¬ H.Normal → ¬ (H.map f).Normal := by
    intro H hH hN
    exact hH (Subgroup.comap_map_eq_self (hker H hH) ▸ hN.comap f)
  have hmap_smul : ∀ (g : G) (H : Subgroup G),
      (ConjAct.toConjAct g • H).map f = ConjAct.toConjAct (f g) • (H.map f) := by
    intro g H
    ext y
    simp only [Subgroup.mem_map, mem_toConjAct_smul_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g⁻¹ * x * g, hx, by simp [map_mul, map_inv]⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨g * x * g⁻¹, by simpa [mul_assoc] using hx, ?_⟩
      calc f (g * x * g⁻¹) = f g * f x * (f g)⁻¹ := by simp [map_mul, map_inv]
        _ = f g * ((f g)⁻¹ * y * f g) * (f g)⁻¹ := by rw [hxy]
        _ = y := by group
  refine Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦
        let H := Classical.choose hS
        let hH := Classical.choose_spec hS
        ⟨MulAction.orbit (ConjAct G') (H.map f), H.map f, hmap_norm H hH.1, rfl⟩
      invFun := fun ⟨S', hS'⟩ ↦
        let K := Classical.choose hS'
        let hK := Classical.choose_spec hS'
        ⟨MulAction.orbit (ConjAct G) (K.comap f), K.comap f, (hcomap_norm K).not.mpr hK.1, rfl⟩
      left_inv := fun ⟨S, hS⟩ ↦ by
        apply Subtype.ext
        dsimp only
        let H := Classical.choose hS
        have hH := Classical.choose_spec hS
        let hS' : MulAction.orbit (ConjAct G') (H.map f) ∈ nonNormalConjClasses G' :=
          ⟨H.map f, hmap_norm H hH.1, rfl⟩
        let K := Classical.choose hS'
        have hK := Classical.choose_spec hS'
        have hmem : K ∈ MulAction.orbit (ConjAct G') (H.map f) := by
          rw [← hK.2]; exact MulAction.mem_orbit_self K
        rcases hmem with ⟨g', hg'⟩
        obtain ⟨g, hg⟩ := hf (ConjAct.ofConjAct g')
        have hEq : K = (ConjAct.toConjAct g • H).map f := by
          rw [hmap_smul, hg, ConjAct.toConjAct_ofConjAct]; exact hg'.symm
        have hcomap_eq : K.comap f = ConjAct.toConjAct g • H := by
          rw [hEq, Subgroup.comap_map_eq_self]
          exact hker _ ((normal_iff_of_mem_orbit ⟨ConjAct.toConjAct g, rfl⟩).not.mpr hH.1)
        change MulAction.orbit (ConjAct G) (K.comap f) = S
        rw [hcomap_eq, ← hH.2]
        exact MulAction.orbit_eq_iff.mpr ⟨ConjAct.toConjAct g, rfl⟩
      right_inv := fun ⟨S', hS'⟩ ↦ by
        apply Subtype.ext
        dsimp only
        let K := Classical.choose hS'
        have hK := Classical.choose_spec hS'
        let hS : MulAction.orbit (ConjAct G) (K.comap f) ∈ nonNormalConjClasses G :=
          ⟨K.comap f, (hcomap_norm K).not.mpr hK.1, rfl⟩
        let H := Classical.choose hS
        have hH := Classical.choose_spec hS
        have hmem : H ∈ MulAction.orbit (ConjAct G) (K.comap f) := by
          rw [← hH.2]; exact MulAction.mem_orbit_self H
        rcases hmem with ⟨g, hg⟩
        change g • K.comap f = H at hg
        have hEq : H.map f = ConjAct.toConjAct (f (ConjAct.ofConjAct g)) • K := by
          rw [← hg, ← ConjAct.toConjAct_ofConjAct g, hmap_smul,
            Subgroup.map_comap_eq_self_of_surjective hf, ConjAct.ofConjAct_toConjAct]
        change MulAction.orbit (ConjAct G') (H.map f) = S'
        rw [hEq, ← hK.2]
        exact MulAction.orbit_eq_iff.mpr ⟨ConjAct.toConjAct (f (ConjAct.ofConjAct g)), rfl⟩ }

/-- Pigeonhole helper: if every non-normal subgroup lies in the orbit of `H₁` or `H₂`, then there
cannot exist three pairwise non-conjugate non-normal subgroups. -/
lemma not_three_nonNormal_orbits {H₁ H₂ K₁ K₂ K₃ : Subgroup G}
    (hall : ∀ K : Subgroup G, ¬ K.Normal →
      K ∈ MulAction.orbit (ConjAct G) H₁ ∨ K ∈ MulAction.orbit (ConjAct G) H₂)
    (hK₁ : ¬ K₁.Normal) (hK₂ : ¬ K₂.Normal) (hK₃ : ¬ K₃.Normal)
    (h12 : K₂ ∉ MulAction.orbit (ConjAct G) K₁)
    (h13 : K₃ ∉ MulAction.orbit (ConjAct G) K₁)
    (h23 : K₃ ∉ MulAction.orbit (ConjAct G) K₂) : False := by
  have hsame : ∀ {A B C : Subgroup G},
      A ∈ MulAction.orbit (ConjAct G) C → B ∈ MulAction.orbit (ConjAct G) C →
        B ∈ MulAction.orbit (ConjAct G) A := fun hA hB ↦
    (MulAction.orbit_eq_iff.mpr hA).symm ▸ hB
  rcases hall K₁ hK₁ with h1a | h1b <;>
    rcases hall K₂ hK₂ with h2a | h2b <;>
    rcases hall K₃ hK₃ with h3a | h3b
  · exact h12 (hsame h1a h2a)
  · exact h12 (hsame h1a h2a)
  · exact h13 (hsame h1a h3a)
  · exact h23 (hsame h2b h3b)
  · exact h23 (hsame h2a h3a)
  · exact h13 (hsame h1b h3b)
  · exact h12 (hsame h1b h2b)
  · exact h12 (hsame h1b h2b)

end GammaTwoAPI

/-! ### 2. Converse Direction: $\gamma(G) = 2$ for the Four $2$-Group Families -/

section Converse

/-- Every non-normal subgroup of `DihedralGroup 4` is generated by a reflection `sr j`. -/
private lemma dihedralGroup_four_eq_zpowers_sr {K : Subgroup (DihedralGroup 4)}
    (hK : ¬ K.Normal) : ∃ j : ZMod 4, K = Subgroup.zpowers (DihedralGroup.sr j) := by
  have hpos : (0 : ℕ) < 4 := by decide
  have hK_not_rot : ¬ K ≤ TauCeti.dihedralRotations 4 := fun hle ↦
    hK (DihedralGroup.normal_of_le_rotations hle)
  let eNR := DihedralGroup.nonRotationSubgroupEquiv hpos
  let p := eNR ⟨K, hK_not_rot⟩
  let d : ℕ := p.1.val
  let j : ZMod 4 := (p.2.val : ZMod 4)
  have hd_dvd : d ∣ 4 := (Nat.mem_divisors.mp p.1.property).1
  have hK_eq : K = DihedralGroup.dihedralSubgroup 4 d j := by
    have h := congrArg Subtype.val (eNR.symm_apply_apply ⟨K, hK_not_rot⟩)
    rw [DihedralGroup.nonRotationSubgroupEquiv_symm_apply] at h
    exact h.symm
  have hnot_div2 : ¬ (4 / d) ∣ 2 := fun hdiv ↦ hK <| by
    rw [hK_eq]
    exact (DihedralGroup.normal_dihedralSubgroup_iff hpos hd_dvd j).mpr hdiv
  have hd_eq1 : d = 1 := by
    have hle4 : d ≤ 4 := Nat.le_of_dvd hpos hd_dvd
    have hpos_d : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hpos
    interval_cases d <;> simp_all
  refine ⟨j, ?_⟩
  rw [hK_eq, hd_eq1, DihedralGroup.dihedralSubgroup_def]
  simp only [Nat.div_one, ZMod.natCast_self]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · rw [← DihedralGroup.one_def]; exact one_mem _
  · exact Subgroup.mem_zpowers _

/-- The dihedral group `DihedralGroup 4` ($D_8$, order $8$) has exactly two conjugacy classes of
non-normal subgroups (namely the orbits of `⟨sr 0⟩` and `⟨sr 1⟩`). -/
theorem nonNormalConjClassCount_dihedralGroup_four :
    nonNormalConjClassCount (DihedralGroup 4) = 2 := by
  have hnot_norm : ∀ j : ZMod 4, ¬ (Subgroup.zpowers (DihedralGroup.sr j)).Normal := by
    intro j hN
    have hconj : DihedralGroup.r 1 * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ ∈
        Subgroup.zpowers (DihedralGroup.sr j) :=
      hN.conj_mem (DihedralGroup.sr j) (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
    have hcalc : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ =
        DihedralGroup.sr (j - 2) := by
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring
    rw [hcalc, TauCeti.mem_zpowers_dihedralSr_iff] at hconj
    rcases hconj with h1 | h2
    · rw [DihedralGroup.one_def] at h1; nomatch h1
    · have h3 := DihedralGroup.sr.inj h2
      have h20 : (2 : ZMod 4) = 0 := by linear_combination -h3
      exact absurd h20 (by decide)
  have hnot_orb : Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) ∉
      MulAction.orbit (ConjAct (DihedralGroup 4))
        (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))) := by
    rintro ⟨g, hg⟩
    change g • Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)) =
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) at hg
    have hmem : ConjAct.ofConjAct g * DihedralGroup.sr (0 : ZMod 4) *
        (ConjAct.ofConjAct g)⁻¹ ∈ Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) := by
      rw [← hg, conjAct_smul_eq]; exact ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers _, rfl⟩
    rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
    have hne1 : ConjAct.ofConjAct g * DihedralGroup.sr (0 : ZMod 4) *
        (ConjAct.ofConjAct g)⁻¹ ≠ 1 := fun h1 ↦ by
      have := congrArg (fun x ↦ (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g) h1
      simp only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] at this
      rw [DihedralGroup.one_def] at this; nomatch this
    have hsr_eq := hmem.resolve_left hne1
    let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hπ2 : π 2 = 0 := by decide
    have hpar : ∀ x : DihedralGroup 4, ∃ j : ZMod 4,
        x * DihedralGroup.sr (0 : ZMod 4) * x⁻¹ = DihedralGroup.sr j ∧ π j = 0 := by
      rintro (k | k)
      · refine ⟨-2 * k, ?_, by rw [map_mul, map_neg, hπ2, neg_zero, zero_mul]⟩
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring
      · refine ⟨2 * k, ?_, by rw [map_mul, hπ2, zero_mul]⟩
        rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]; congr 1; ring
    obtain ⟨j, hj, hπj⟩ := hpar (ConjAct.ofConjAct g)
    rw [hj] at hsr_eq
    have hj1 : j = 1 := DihedralGroup.sr.inj hsr_eq
    rw [hj1, map_one] at hπj
    exact absurd hπj (by decide)
  rw [nonNormalConjClassCount_eq_two_iff_exists_orbits]
  refine ⟨Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)),
    Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)), hnot_norm 0, hnot_norm 1, hnot_orb,
    fun K hK ↦ ?_⟩
  obtain ⟨j, rfl⟩ := dihedralGroup_four_eq_zpowers_sr hK
  have hconj_r1 : ∀ i : ZMod 4,
      ConjAct.toConjAct (DihedralGroup.r (1 : ZMod 4)) • Subgroup.zpowers (DihedralGroup.sr i) =
        Subgroup.zpowers (DihedralGroup.sr (i - 2)) := by
    intro i
    rw [conjAct_smul_eq, ConjAct.ofConjAct_toConjAct, MonoidHom.map_zpowers]
    congr 1
    change DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ = _
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring
  fin_cases j
  · left; exact MulAction.mem_orbit_self _
  · right; exact MulAction.mem_orbit_self _
  · left; refine ⟨ConjAct.toConjAct (DihedralGroup.r 1), ?_⟩
    dsimp only; rw [hconj_r1]; congr 2
  · right; refine ⟨ConjAct.toConjAct (DihedralGroup.r 1), ?_⟩
    dsimp only; rw [hconj_r1]; congr 2

/-- Every non-normal subgroup of `DihedralGroup 4` has cardinality $2$. -/
lemma natCard_eq_two_of_not_normal_dihedralGroup_four {K : Subgroup (DihedralGroup 4)}
    (hK : ¬ K.Normal) : Nat.card K = 2 := by
  obtain ⟨j, rfl⟩ := dihedralGroup_four_eq_zpowers_sr hK
  rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]

/-- The generalized quaternion group `QuaternionGroup 4` ($Q_{16}$, order $16$) has exactly two
conjugacy classes of non-normal subgroups. -/
theorem nonNormalConjClassCount_quaternionGroup_four :
    nonNormalConjClassCount (QuaternionGroup 4) = 2 := by
  have heq : nonNormalConjClassCount (QuaternionGroup (2 ^ 2)) =
      nonNormalConjClassCount (DihedralGroup (2 ^ 2)) :=
    nonNormalConjClassCount_eq_of_ker_le_nonNormal (QuaternionGroup.toDihedralHom (2 ^ 2))
      (QuaternionGroup.toDihedralHom_surjective (2 ^ 2)) fun H hH ↦ by
        rw [QuaternionGroup.ker_toDihedralHom]
        exact QuaternionGroup.zpowers_a_le_of_ne_bot fun hbot ↦ hH (hbot ▸ Subgroup.normal_bot)
  simpa using heq.trans nonNormalConjClassCount_dihedralGroup_four

/-- Every non-normal subgroup of `QuaternionGroup 4` has cardinality $4$. -/
lemma natCard_eq_four_of_not_normal_quaternionGroup_four {K : Subgroup (QuaternionGroup 4)}
    (hK : ¬ K.Normal) : Nat.card K = 4 := by
  let q : QuaternionGroup 4 →* DihedralGroup 4 := QuaternionGroup.toDihedralHom 4
  have hker_le : q.ker ≤ K := by
    rw [QuaternionGroup.ker_toDihedralHom]
    exact QuaternionGroup.zpowers_a_le_of_ne_bot (k := 2) fun hbot ↦
      hK (hbot ▸ Subgroup.normal_bot)
  have hmap_not_norm : ¬ (K.map q).Normal := fun hN ↦
    hK (Subgroup.comap_map_eq_self hker_le ▸ hN.comap q)
  have hmap_card : Nat.card (K.map q) = 2 :=
    natCard_eq_two_of_not_normal_dihedralGroup_four hmap_not_norm
  let φ := q.comp K.subtype
  have hrange : φ.range = K.map q := by ext x; simp [φ, Subgroup.mem_map]
  have hker_card : Nat.card φ.ker = 2 := by
    have hker_eq : φ.ker = q.ker.subgroupOf K := by ext ⟨x, hx⟩; rfl
    rw [hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv,
      QuaternionGroup.ker_toDihedralHom, Nat.card_zpowers]
    exact (QuaternionGroup.orderOf_eq_two_iff (by decide : (4 : ℕ) ≠ 0)).mpr rfl
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange, hmap_card,
    hker_card] at h1
  exact h1

/-- Auxiliary power calculation in `SplitMetacyclicGroup (2 ^ n) 4 u hu` with
$u = 1 + 2^{n-1}$ ($n \ge 2$). -/
private lemma splitMetacyclic_two_pow_four_sq_and_pow_four {n : ℕ} (hn : 2 ≤ n)
    {u : (ZMod (2 ^ n))ˣ} (hu_val : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1))
    (hu : u ^ 4 = 1) :
    (u ^ 2 = 1) ∧
    (∀ i : ZMod (2 ^ n),
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
        SplitMetacyclicGroup (2 ^ n) 4 u hu) ^ 2 =
        ⟨Multiplicative.ofAdd (i * (2 + (2 : ZMod (2 ^ n)) ^ (n - 1))),
          Multiplicative.ofAdd (2 : ZMod 4)⟩) ∧
    (∀ i : ZMod (2 ^ n),
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
        SplitMetacyclicGroup (2 ^ n) 4 u hu) ^ 4 =
        SemidirectProduct.inl (Multiplicative.ofAdd (4 * i))) := by
  have h2m0 : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 1) = 0 := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  have hsq0 : ((2 : ZMod (2 ^ n)) ^ (n - 1)) ^ 2 = 0 := by
    rw [← pow_mul]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
  have hu2 : u ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu_val]
    linear_combination h2m0 + hsq0
  have hsq_elem : ∀ i : ZMod (2 ^ n),
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
        SplitMetacyclicGroup (2 ^ n) 4 u hu) ^ 2 =
        ⟨Multiplicative.ofAdd (i * (2 + (2 : ZMod (2 ^ n)) ^ (n - 1))),
          Multiplicative.ofAdd (2 : ZMod 4)⟩ := fun i ↦ by
    rw [sq]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
        SplitMetacyclicGroup.action_apply_toAdd, show (ZMod.cast (1 : ZMod 4) : ℤ) = 1 by decide,
        zpow_one, hu_val]
      ring
    · simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd]; decide
  have hpow4_elem : ∀ i : ZMod (2 ^ n),
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
        SplitMetacyclicGroup (2 ^ n) 4 u hu) ^ 4 =
        SemidirectProduct.inl (Multiplicative.ofAdd (4 * i)) := fun i ↦ by
    have h4sq : ∀ x : SplitMetacyclicGroup (2 ^ n) 4 u hu, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by
      rw [← pow_mul]
    rw [h4sq, hsq_elem, sq]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul, toAdd_ofAdd,
        SplitMetacyclicGroup.action_apply_toAdd, show (ZMod.cast (2 : ZMod 4) : ℤ) = 2 by decide,
        zpow_ofNat, hu2, Units.val_one, one_mul]
      linear_combination i * h2m0
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, toAdd_mul, toAdd_ofAdd,
        toAdd_one]; decide
  exact ⟨hu2, hsq_elem, hpow4_elem⟩

/-- The commutator subgroup of `SplitMetacyclicGroup (2 ^ n) 4 u hu` (with $n \ge 2$ and
$u = 1 + 2^{n-1}$) has cardinality $2$. -/
lemma natCard_commutator_splitMetacyclic_two_pow_four {n : ℕ} (hn : 2 ≤ n)
    {u : (ZMod (2 ^ n))ˣ} (hu_val : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1))
    (hu : u ^ 4 = 1) :
    Nat.card (commutator (SplitMetacyclicGroup (2 ^ n) 4 u hu)) = 2 := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  rw [SplitMetacyclicGroup.commutator_eq_zpowers, hu_val, add_sub_cancel_left,
    Nat.card_zpowers, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf ((2 : ZMod (2 ^ n)) ^ (n - 1)) = 2
  rw [show (2 : ZMod (2 ^ n)) ^ (n - 1) = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
    ZMod.addOrderOf_coe _ (pow_ne_zero n (by decide)),
    Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
    Nat.pow_div (by omega) (by decide : 0 < 2), show n - (n - 1) = 1 by omega, pow_one]

/-- Every non-normal subgroup of `SplitMetacyclicGroup (2 ^ n) 4 u hu` (with $n \ge 2$ and
$u = 1 + 2^{n-1}$) meets the base subgroup trivially and has cardinality $4$. -/
lemma natCard_eq_four_of_not_normal_splitMetacyclic_two_pow_four {n : ℕ} (hn : 2 ≤ n)
    {u : (ZMod (2 ^ n))ˣ} (hu_val : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1))
    (hu : u ^ 4 = 1) {K : Subgroup (SplitMetacyclicGroup (2 ^ n) 4 u hu)} (hK : ¬ K.Normal) :
    K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu = ⊥ ∧ Nat.card K = 4 := by
  let G := SplitMetacyclicGroup (2 ^ n) 4 u hu
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero (pow_ne_zero n (by decide)) (by decide))
  obtain ⟨hu2, _, _⟩ := splitMetacyclic_two_pow_four_sq_and_pow_four hn hu_val hu
  have h2m0 : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 1) = 0 := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  let z : G := SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ n)) ^ (n - 1)))
  have hcomm_eq : commutator G = Subgroup.zpowers z := by
    dsimp only [G, z]
    rw [SplitMetacyclicGroup.commutator_eq_zpowers, hu_val, add_sub_cancel_left]
  have hz_ord : orderOf z = 2 := by
    have h1 := natCard_commutator_splitMetacyclic_two_pow_four hn hu_val hu
    rwa [hcomm_eq, Nat.card_zpowers] at h1
  have hz_not_K : z ∉ K := fun hzK ↦ hK <|
    Subgroup.Normal.of_commutator_le (G := G) (by rw [hcomm_eq]; exact Subgroup.zpowers_le.mpr hzK)
  have hK_inf_base : K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu = ⊥ := by
    by_contra hne
    have hG_p : IsPGroup 2 G := IsPGroup.of_card (n := n + 2) (by
      rw [SplitMetacyclicGroup.nat_card, pow_add]; norm_num)
    have hcard_gt : 1 < Nat.card (K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu :
        Subgroup G) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
    have h2_dvd : 2 ^ 1 ∣ Nat.card (K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu :
        Subgroup G) := by
      rw [pow_one]
      exact (hG_p.to_subgroup _).card_eq_or_dvd.resolve_left hcard_gt.ne'
    obtain ⟨L, hL_card, hL_le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two
      (K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu) h2_dvd
    have hL_le_base : L ≤ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu :=
      hL_le.trans inf_le_right
    have hz_le_base : Subgroup.zpowers z ≤ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu :=
      Subgroup.zpowers_le.mpr rfl
    have hbase_cyc : IsCyclic (SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu) :=
      isCyclic_of_surjective _
        (SplitMetacyclicGroup.baseSubgroupMulEquiv (2 ^ n) 4 u hu).symm.surjective
    have hsub_eq : L.subgroupOf (SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu) =
        (Subgroup.zpowers z).subgroupOf (SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu) := by
      rw [IsCyclic.subgroup_eq_iff_card_eq,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL_le_base).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hz_le_base).toEquiv,
        hL_card, pow_one, Nat.card_zpowers, hz_ord]
    have hmap := congrArg
      (Subgroup.map (SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu).subtype) hsub_eq
    rw [Subgroup.map_subgroupOf_eq_of_le hL_le_base,
      Subgroup.map_subgroupOf_eq_of_le hz_le_base] at hmap
    exact hz_not_K ((hL_le.trans inf_le_left) (hmap.symm ▸ Subgroup.mem_zpowers z))
  refine ⟨hK_inf_base, ?_⟩
  have hinj : Function.Injective ((SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)).domRestrict K) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨x, hx⟩ hker
    rw [Subgroup.mem_bot, Subtype.ext_iff]
    have hmem : x ∈ K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu := ⟨hx, hker⟩
    rwa [hK_inf_base, Subgroup.mem_bot] at hmem
  have hcard_K_dvd : Nat.card K ∣ 4 := by
    have hcard_eq : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu))) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
          K.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu))))
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h),
          fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [hcard_eq]
    have hdvd := Subgroup.card_subgroup_dvd_card
      (K.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hdvd
  have hle4 : Nat.card K ≤ 4 := Nat.le_of_dvd (by decide) hcard_K_dvd
  have hposK : 0 < Nat.card K := Nat.card_pos
  interval_cases hc : Nat.card K
  · exact absurd ((Subgroup.eq_bot_iff_card K).mpr hc) (fun hb ↦ hK (hb ▸ Subgroup.normal_bot))
  · exfalso
    apply hK
    have hK_le_center : K ≤ Subgroup.center G := by
      intro k hk
      rw [Subgroup.mem_center_iff]
      have hk2 : k ^ 2 = 1 := by
        have h1 : (⟨k, hk⟩ : K) ^ Nat.card K = 1 := by
          let _ := Fintype.ofFinite K
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [hc] at h1; exact congrArg Subtype.val h1
      have hkr2 : k.right ^ 2 = 1 := by
        have := congrArg (SemidirectProduct.rightHom
          (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)) hk2
        rwa [map_pow, map_one] at this
      have hkr_cases : Multiplicative.toAdd k.right = 0 ∨ Multiplicative.toAdd k.right = 2 := by
        have hadd := congrArg Multiplicative.toAdd hkr2
        simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at hadd
        have haux : ∀ r : ZMod 4, (2 : ZMod 4) * r = 0 → r = 0 ∨ r = 2 := by decide
        exact haux _ hadd
      have hu_kr : u ^ (ZMod.cast (Multiplicative.toAdd k.right) : ℤ) = 1 := by
        rcases hkr_cases with h0 | h2
        · rw [h0]; simp
        · rw [h2, show (ZMod.cast (2 : ZMod 4) : ℤ) = 2 by decide, zpow_ofNat, hu2]
      have hkl2 : (2 : ZMod (2 ^ n)) * Multiplicative.toAdd k.left = 0 := by
        have hl := congrArg (fun g : G ↦ Multiplicative.toAdd g.left) hk2
        rw [sq, SemidirectProduct.mul_left] at hl
        simp only [SemidirectProduct.one_left, toAdd_mul, toAdd_one,
          SplitMetacyclicGroup.action_apply_toAdd, hu_kr, Units.val_one, one_mul] at hl
        simpa [two_mul] using hl
      have hu_kl : (u : ZMod (2 ^ n)) * Multiplicative.toAdd k.left =
          Multiplicative.toAdd k.left := by
        have h2dvd : 2 ∣ (Multiplicative.toAdd k.left).val := by
          have hdvd : 2 ^ n ∣ 2 * (Multiplicative.toAdd k.left).val := by
            rw [← ZMod.natCast_eq_zero_iff]; simpa using hkl2
          have hpow : 2 * 2 ^ (n - 1) ∣ 2 ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          have h1 : 2 ^ (n - 1) ∣ (Multiplicative.toAdd k.left).val :=
            (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (dvd_trans hpow hdvd)
          exact dvd_trans (dvd_pow_self 2 (by omega : n - 1 ≠ 0)) h1
        obtain ⟨t, ht⟩ := h2dvd
        rw [hu_val, add_mul, one_mul, ← ZMod.natCast_zmod_val (Multiplicative.toAdd k.left),
          ht, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm ((2 : ZMod (2 ^ n)) ^ (n - 1)),
          h2m0, zero_mul, add_zero]
      intro g
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
        (by simp [SemidirectProduct.mul_right, mul_comm])
      simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
        hu_kr, Units.val_one, one_mul]
      have hg_kl : ((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) : (ZMod (2 ^ n))ˣ) :
          ZMod (2 ^ n)) * Multiplicative.toAdd k.left = Multiplicative.toAdd k.left := by
        have hval_lt : (Multiplicative.toAdd g.right).val < 4 := ZMod.val_lt _
        rw [ZMod.cast_eq_val, zpow_natCast]
        interval_cases (Multiplicative.toAdd g.right).val
        · simp
        · simpa using hu_kl
        · simp [hu2]
        · rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hu2, one_mul, pow_one]; exact hu_kl
      rw [hg_kl, add_comm]
    exact Subgroup.normal_of_le_center hK_le_center
  · omega
  · rfl

/-- For every $n \ge 2$ and $u \in (\mathbb{Z}/2^n\mathbb{Z})^\times$ with $u = 1 + 2^{n-1}$
(satisfying $u^4 = 1$), the split metacyclic $2$-group $M(2^n, 4, u) \cong \mathbb{Z}_{2^n} \rtimes
\mathbb{Z}_4$ has $\gamma(M(2^n, 4, u)) = 2$. -/
theorem nonNormalConjClassCount_splitMetacyclic_two_pow_four {n : ℕ} (hn : 2 ≤ n)
    {u : (ZMod (2 ^ n))ˣ} (hu_val : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1))
    (hu : u ^ 4 = 1) :
    nonNormalConjClassCount (SplitMetacyclicGroup (2 ^ n) 4 u hu) = 2 := by
  let G := SplitMetacyclicGroup (2 ^ n) 4 u hu
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero (pow_ne_zero n (by decide)) (by decide))
  obtain ⟨hu2, hsq_elem, hpow4_elem⟩ := splitMetacyclic_two_pow_four_sq_and_pow_four hn hu_val hu
  have h2m0 : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 1) = 0 := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  let z : G := SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ n)) ^ (n - 1)))
  have hcomm_eq : commutator G = Subgroup.zpowers z := by
    dsimp only [G, z]
    rw [SplitMetacyclicGroup.commutator_eq_zpowers, hu_val, add_sub_cancel_left]
  have hz_ord : orderOf z = 2 := by
    have h1 := natCard_commutator_splitMetacyclic_two_pow_four hn hu_val hu
    rwa [hcomm_eq, Nat.card_zpowers] at h1
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  let g₀ : G := SplitMetacyclicGroup.s (2 ^ n) 4 u hu
  let g₁ : G := ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ n)) ^ (n - 2)), Multiplicative.ofAdd 1⟩
  have hconj_a : ∀ i : ZMod (2 ^ n),
      (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹ *
        (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ : G) *
        SplitMetacyclicGroup.a (2 ^ n) 4 u hu =
        ⟨Multiplicative.ofAdd (i + (2 : ZMod (2 ^ n)) ^ (n - 1)), Multiplicative.ofAdd 1⟩ := by
    intro i
    have ha_inv : (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (-1 : ZMod (2 ^ n))) := by
      rw [SplitMetacyclicGroup.a_def, ← map_inv, ← ofAdd_neg]
    rw [ha_inv, SplitMetacyclicGroup.a_def]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, map_one,
        MulAut.one_apply, toAdd_mul, toAdd_ofAdd, SplitMetacyclicGroup.action_apply_toAdd,
        show (ZMod.cast (1 : ZMod 4) : ℤ) = 1 by decide, zpow_one, hu_val]
      ring
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, mul_one]
  have hnot_norm_of_pow4 : ∀ i : ZMod (2 ^ n), (4 : ZMod (2 ^ n)) * i = 0 →
      ¬ (Subgroup.zpowers
        (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ : G)).Normal := by
    intro i h4i hN
    let x : G := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
    have hx4 : x ^ 4 = 1 := by
      rw [hpow4_elem i, h4i, ofAdd_zero, map_one]
    have hconj := hN.conj_mem x (Subgroup.mem_zpowers x) (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹
    rw [inv_inv, hconj_a i] at hconj
    have hz_mem : z ∈ Subgroup.zpowers x := by
      have h1 : (⟨Multiplicative.ofAdd (i + (2 : ZMod (2 ^ n)) ^ (n - 1)),
          Multiplicative.ofAdd 1⟩ : G) * x⁻¹ = z := by
        apply mul_inv_eq_iff_eq_mul.mpr
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
          (Multiplicative.toAdd.injective ?_)
        · simp only [z, x, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd]
          ring
        · simp only [z, x, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul]
      exact h1 ▸ mul_mem hconj (inv_mem (Subgroup.mem_zpowers x))
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
    have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hj' : x ^ (Int.toNat (j % 4)) = z := by
      rw [← zpow_natCast, hmod]
      calc x ^ (j % 4) = x ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hx4, one_zpow, one_mul]
        _ = x ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
        _ = z := hj
    have hlt4 : Int.toNat (j % 4) < 4 := by omega
    interval_cases Int.toNat (j % 4)
    · rw [pow_zero] at hj'; exact hz_ne1 hj'.symm
    · have hr := congrArg (fun g : G ↦ Multiplicative.toAdd g.right) hj'
      simp only [pow_one, x, z, SemidirectProduct.right_inl, toAdd_ofAdd, toAdd_one] at hr
      exact absurd hr (by decide)
    · have hr := congrArg (fun g : G ↦ Multiplicative.toAdd g.right) hj'
      rw [hsq_elem i] at hr
      simp only [z, SemidirectProduct.right_inl, toAdd_ofAdd, toAdd_one] at hr
      exact absurd hr (by decide)
    · have hx3 : x ^ 3 = x ^ 2 * x := pow_succ x 2
      rw [hx3, hsq_elem i] at hj'
      have hr := congrArg (fun g : G ↦ Multiplicative.toAdd g.right) hj'
      change Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 4) *
          Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.toAdd (1 : Multiplicative (ZMod 4))
        at hr
      simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hr
      exact absurd hr (by decide)
  have h4_0 : (4 : ZMod (2 ^ n)) * 0 = 0 := mul_zero _
  have h4_1 : (4 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2) = 0 := by
    rw [show (4 : ZMod (2 ^ n)) = (2 : ZMod (2 ^ n)) ^ 2 by norm_num, ← pow_add,
      show 2 + (n - 2) = n by omega]
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  have hg₀_eq : g₀ = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩ := rfl
  have hg₀_nn : ¬ (Subgroup.zpowers g₀).Normal := hg₀_eq ▸ hnot_norm_of_pow4 0 h4_0
  have hg₁_nn : ¬ (Subgroup.zpowers g₁).Normal := hnot_norm_of_pow4 _ h4_1
  have hnot_orb : Subgroup.zpowers g₁ ∉
      MulAction.orbit (ConjAct G) (Subgroup.zpowers g₀) := by
    rintro ⟨g, hg⟩
    change g • Subgroup.zpowers g₀ = Subgroup.zpowers g₁ at hg
    let N₀ : Subgroup G := Subgroup.zpowers z ⊔ Subgroup.zpowers g₀
    have hN₀_norm : N₀.Normal :=
      Subgroup.Normal.of_commutator_le (G := G) (by rw [hcomm_eq]; exact le_sup_left)
    have hN₀_sub : ∀ x ∈ N₀, (2 : ZMod (2 ^ n)) * Multiplicative.toAdd x.left = 0 := by
      let S₂ : Subgroup G :=
        { carrier := {x : G | (2 : ZMod (2 ^ n)) * Multiplicative.toAdd x.left = 0}
          one_mem' := by simp
          mul_mem' := fun {x y} hx hy ↦ by
            simp only [Set.mem_ofPred_eq] at hx hy ⊢
            rw [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd]
            have hu_pow : ((u ^ (ZMod.cast (Multiplicative.toAdd x.right) : ℤ) :
                (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1 ∨
                ((u ^ (ZMod.cast (Multiplicative.toAdd x.right) : ℤ) :
                (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1) := by
              have hval_lt : (Multiplicative.toAdd x.right).val < 4 := ZMod.val_lt _
              rw [ZMod.cast_eq_val, zpow_natCast]
              interval_cases (Multiplicative.toAdd x.right).val
              · left; simp
              · right; simpa using hu_val
              · left; simp [hu2]
              · right
                rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hu2, one_mul, pow_one]
                exact hu_val
            rcases hu_pow with h1 | h1
            · rw [h1, one_mul, mul_add, hx, hy, add_zero]
            · rw [h1, mul_add, hx, zero_add]
              linear_combination hy + Multiplicative.toAdd y.left * h2m0
          inv_mem' := fun {x} hx ↦ by
            simp only [Set.mem_ofPred_eq] at hx ⊢
            have hinv : (x⁻¹ * x).left = 1 := by rw [inv_mul_cancel]; rfl
            rw [SemidirectProduct.mul_left] at hinv
            have hadd := congrArg Multiplicative.toAdd hinv
            simp only [toAdd_mul, toAdd_one, SplitMetacyclicGroup.action_apply_toAdd] at hadd
            have hmul2 := congrArg (fun t : ZMod (2 ^ n) ↦ (2 : ZMod (2 ^ n)) * t) hadd
            rw [mul_zero, mul_add] at hmul2
            have hterm : (2 : ZMod (2 ^ n)) *
                (((u ^ (ZMod.cast (Multiplicative.toAdd x⁻¹.right) : ℤ) :
                  (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) * Multiplicative.toAdd x.left) = 0 := by
              rw [mul_left_comm, hx, mul_zero]
            rwa [hterm, add_zero] at hmul2 }
      have hle : N₀ ≤ S₂ := sup_le
        (Subgroup.zpowers_le.mpr (by simpa [S₂, z] using h2m0))
        (Subgroup.zpowers_le.mpr (by simp [S₂, g₀]))
      exact fun x hx ↦ hle hx
    have hg₁_mem : g₁ ∈ N₀ := by
      have hconj : g • Subgroup.zpowers g₀ ≤ N₀ := by
        intro x hx
        rw [conjAct_smul_eq] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hN₀_norm.conj_mem y (le_sup_right (α := Subgroup G) hy) (ConjAct.ofConjAct g)
      exact hconj (hg ▸ Subgroup.mem_zpowers g₁)
    have h2g₁ : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2) = 0 := hN₀_sub g₁ hg₁_mem
    have hpow : (2 : ZMod (2 ^ n)) ^ (n - 1) = 0 := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega] at h2g₁; exact h2g₁
    have hdvd : 2 ^ n ∣ 2 ^ (n - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hpow)
    have hle := Nat.le_of_dvd (pow_pos (by decide) _) hdvd
    have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [nonNormalConjClassCount_eq_two_iff_exists_orbits]
  refine ⟨Subgroup.zpowers g₀, Subgroup.zpowers g₁, hg₀_nn, hg₁_nn, hnot_orb, fun K hK ↦ ?_⟩
  obtain ⟨hK_inf_base, hK_card_eq4⟩ :=
    natCard_eq_four_of_not_normal_splitMetacyclic_two_pow_four hn hu_val hu hK
  have hinj : Function.Injective ((SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)).domRestrict K) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨x, hx⟩ hker
    rw [Subgroup.mem_bot, Subtype.ext_iff]
    have hmem : x ∈ K ⊓ SplitMetacyclicGroup.baseSubgroup (2 ^ n) 4 u hu := ⟨hx, hker⟩
    rwa [hK_inf_base, Subgroup.mem_bot] at hmem
  have hmap_top : K.map (SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hcard_eq : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu))) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
          K.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu))))
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h),
          fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [← hcard_eq, hK_card_eq4, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hex_gen : ∃ i : ZMod (2 ^ n),
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ : G) ∈ K := by
    have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈ K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)) := hmap_top ▸ Subgroup.mem_top _
    obtain ⟨x, hxK, hxr⟩ := hmem
    refine ⟨Multiplicative.toAdd x.left, ?_⟩
    have hxeq : (⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left),
        Multiplicative.ofAdd (1 : ZMod 4)⟩ : G) = x :=
      SemidirectProduct.ext (ofAdd_toAdd x.left) hxr.symm
    exact hxeq ▸ hxK
  obtain ⟨i, hiK⟩ := hex_gen
  let x : G := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  have hx4 : x ^ 4 = 1 := by
    have h1 : (⟨x, hiK⟩ : K) ^ Nat.card K = 1 := by
      let _ := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [hK_card_eq4] at h1; exact congrArg Subtype.val h1
  have hK_eq_zx : K = Subgroup.zpowers x := by
    have hx_ord : orderOf x = 4 := by
      have hdvd_4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
      have h4_dvd : 4 ∣ orderOf x := by
        have h1 := orderOf_map_dvd
          (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (2 ^ n) 4 u hu)) x
        have hord_r : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
          change addOrderOf (1 : ZMod 4) = 4; exact ZMod.addOrderOf_one 4
        rwa [show SemidirectProduct.rightHom x = Multiplicative.ofAdd (1 : ZMod 4) from rfl,
          hord_r] at h1
      exact Nat.dvd_antisymm hdvd_4 h4_dvd
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hiK)
      (by rw [Nat.card_zpowers, hx_ord, hK_card_eq4])).symm
  have h4i : (4 : ZMod (2 ^ n)) * i = 0 := by
    have hl := congrArg (fun g : G ↦ Multiplicative.toAdd g.left) ((hpow4_elem i).symm.trans hx4)
    simpa only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one]
      using hl
  have hdvd_i : 2 ^ (n - 2) ∣ i.val := by
    have hdvd : 2 ^ n ∣ 4 * i.val := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa using h4i
    have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    have hdvd' : 4 * 2 ^ (n - 2) ∣ 4 * i.val := hpow ▸ hdvd
    exact (mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hdvd'
  obtain ⟨c, hc⟩ := hdvd_i
  have hc_lt : c < 4 := by
    have hlt : i.val < 2 ^ n := i.val_lt
    have hpow : 2 ^ n = 2 ^ (n - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    rw [hc, hpow] at hlt
    exact (Nat.mul_lt_mul_left (pow_pos (by decide) _)).mp hlt
  have hi_eq : i = (c : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2) := by
    rw [← ZMod.natCast_zmod_val i, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have h2_nm2 : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2) =
      (2 : ZMod (2 ^ n)) ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hconj_zpow : ∀ j : ZMod (2 ^ n),
      ConjAct.toConjAct (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹ •
        Subgroup.zpowers (⟨Multiplicative.ofAdd j, Multiplicative.ofAdd (1 : ZMod 4)⟩ : G) =
      Subgroup.zpowers (⟨Multiplicative.ofAdd (j + (2 : ZMod (2 ^ n)) ^ (n - 1)),
        Multiplicative.ofAdd (1 : ZMod 4)⟩ : G) := fun j ↦ by
    rw [conjAct_smul_eq, ConjAct.ofConjAct_toConjAct, MonoidHom.map_zpowers]
    congr 1
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hconj_a j
  rw [hK_eq_zx]
  dsimp only [x]
  rw [hi_eq]
  interval_cases c
  · left; simp only [Nat.cast_zero, zero_mul]; exact MulAction.mem_orbit_self _
  · right; simp only [Nat.cast_one, one_mul]; exact MulAction.mem_orbit_self _
  · left
    refine ⟨ConjAct.toConjAct (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹, ?_⟩
    dsimp only; rw [hg₀_eq, hconj_zpow, zero_add]
    congr 2; simp only [Nat.cast_ofNat, h2_nm2]
  · right
    refine ⟨ConjAct.toConjAct (SplitMetacyclicGroup.a (2 ^ n) 4 u hu)⁻¹, ?_⟩
    dsimp only; rw [hconj_zpow]
    congr 2
    simp only [Nat.cast_ofNat]
    calc (2 : ZMod (2 ^ n)) ^ (n - 2) + (2 : ZMod (2 ^ n)) ^ (n - 1)
        = (2 : ZMod (2 ^ n)) ^ (n - 2) + 2 * (2 : ZMod (2 ^ n)) ^ (n - 2) := by rw [h2_nm2]
      _ = 3 * (2 : ZMod (2 ^ n)) ^ (n - 2) := by ring

/-- The semidirect product $\mathbb{Z}_4 \rtimes \mathbb{Z}_4$ (inversion action) has exactly two
conjugacy classes of non-normal subgroups. -/
theorem nonNormalConjClassCount_z4_semidirect_z4 :
    nonNormalConjClassCount (SplitMetacyclicGroup 4 4 (-1 : (ZMod 4)ˣ) (by decide)) = 2 :=
  nonNormalConjClassCount_splitMetacyclic_two_pow_four (n := 2) le_rfl (by decide) (by decide)

end Converse

end Group

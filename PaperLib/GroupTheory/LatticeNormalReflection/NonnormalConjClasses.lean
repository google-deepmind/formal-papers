module

public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Conjugacy Classes of Non-Normal Subgroups

This module develops the general theory of conjugacy classes of non-normal subgroups of a group $G$
and their count $\gamma(G) = \mathrm{nonNormalConjClassCount}(G)$, together with the explicit
classification families attaining $\gamma(G) = 1$ in Brandl's theorem (1995).

## Main declarations

- **Conjugacy classes of non-normal subgroups**: `Group.nonNormalSubgroups`,
  `Group.nonNormalConjClasses`, `Group.nonNormalConjClassCount`, and basic API
  (`Group.mem_toConjAct_smul_iff`, `Group.nonNormalConjClassCount_eq_zero_iff`,
  `Group.nonNormalConjClassCount_eq_zero_of_isDedekind`,
  `Group.nonNormalConjClassCount_eq_one_iff_exists_orbit`, `Group.nonNormalConjClassCount_congr`,
  `Group.nonNormalConjClassCount_quotient_le`,
  `Group.nonNormalConjClassCount_prod_of_isDedekind_right`).
- **Universal homomorphism and explicit $\gamma(G) = 1$ families**:
  `SplitMetacyclicGroup.liftHom`,
  `SplitMetacyclicGroup.nonNormalConjClassCount_eq_one` for $\mathbb{Z}_p \rtimes \mathbb{Z}_{q^n}$
  ($p, q$ prime, $1 \le n$, action of order $q$), and
  `ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one` for $\mathrm{Mod}_{p, k}$
  ($p$ prime, $p \neq 2 \lor 0 < k$).
- **Concrete witnesses**: `Group.nonNormalConjClassCount_quaternionGroup_two`,
  `Group.nonNormalConjClassCount_modularMaximalCyclicGroup_three_zero`,
  `Group.nonNormalConjClassCount_modularMaximalCyclicGroup_two_one`.
-/

@[expose] public section

open scoped Pointwise commutatorElement

/-! ### 1. Conjugacy Classes of Non-Normal Subgroups -/

namespace Group

section Basic

variable (G : Type*) [Group G]

/-- The set of all non-normal subgroups of a group `G`. -/
def nonNormalSubgroups : Set (Subgroup G) :=
  {H : Subgroup G | ¬ H.Normal}

/-- Definitional equation for `Group.nonNormalSubgroups`. -/
theorem nonNormalSubgroups_def :
    nonNormalSubgroups G = {H : Subgroup G | ¬ H.Normal} := rfl

variable {G} in
/-- Membership characterization for `Group.nonNormalSubgroups`. -/
@[simp, grind =]
theorem mem_nonNormalSubgroups_iff {H : Subgroup G} :
    H ∈ nonNormalSubgroups G ↔ ¬ H.Normal := Iff.rfl

/-- The set of conjugacy classes (orbits under `ConjAct G`) of non-normal subgroups of `G`. -/
def nonNormalConjClasses : Set (Set (Subgroup G)) :=
  (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' nonNormalSubgroups G

/-- Definitional equation for `Group.nonNormalConjClasses`. -/
theorem nonNormalConjClasses_def :
    nonNormalConjClasses G =
      (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' nonNormalSubgroups G := rfl

/-- The number $\gamma(G)$ of conjugacy classes of non-normal subgroups of a group `G`
(equal to `0` if `G` is Dedekind or if `nonNormalConjClasses G` is infinite). -/
noncomputable def nonNormalConjClassCount : ℕ :=
  Nat.card (nonNormalConjClasses G)

/-- Definitional equation for `Group.nonNormalConjClassCount`. -/
theorem nonNormalConjClassCount_def :
    nonNormalConjClassCount G = Nat.card (nonNormalConjClasses G) := rfl

end Basic

section BasicLemmas

variable {G G' : Type*} [Group G] [Group G']

/-- Conjugation by `g : ConjAct G` acts on `H : Subgroup G` by mapping along `MulAut.conj`. -/
private lemma conjAct_smul_subgroup_eq (g : ConjAct G) (H : Subgroup G) :
    g • H = H.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    ConjAct.smul_eq_mulAut_conj]

/-- Explicit elementwise membership in `ConjAct.toConjAct g • H`. -/
lemma mem_toConjAct_smul_iff {g x : G} {H : Subgroup G} :
    x ∈ ConjAct.toConjAct g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [ConjAct.toConjAct_smul]
    simpa [mul_assoc] using hh
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    rw [ConjAct.toConjAct_smul]
    group

/-- Two subgroups in the same `ConjAct G`-orbit are simultaneously normal or non-normal. -/
private lemma conjAct_smul_normal_iff (g : ConjAct G) (H : Subgroup G) :
    (g • H).Normal ↔ H.Normal := by
  rw [conjAct_smul_subgroup_eq]
  let e := MulAut.conj (ConjAct.ofConjAct g)
  change (H.map e.toMonoidHom).Normal ↔ H.Normal
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toMonoidHom e.surjective⟩
  have h1 : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
    rw [Subgroup.map_map]; simp
  rw [← h1]
  exact h.map e.symm.toMonoidHom e.symm.surjective

/-- A subgroup `H` is normal if and only if its `ConjAct G`-orbit is the singleton `{H}`. -/
private lemma normal_iff_forall_conjAct_smul_eq (H : Subgroup G) :
    H.Normal ↔ ∀ g : ConjAct G, g • H = H := by
  constructor
  · intro hN g
    ext x
    rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
    exact ⟨fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx (ConjAct.ofConjAct g),
      fun hx ↦ hN.conj_mem' _ hx (ConjAct.ofConjAct g)⟩
  · intro h
    refine ⟨fun x hx g ↦ ?_⟩
    have hmem : g * x * g⁻¹ ∈ ConjAct.toConjAct g • H := by
      rw [mem_toConjAct_smul_iff]; simpa [mul_assoc] using hx
    rwa [h (ConjAct.toConjAct g)] at hmem

/-- A finite group `G` has `nonNormalConjClassCount G = 0` if and only if `G` is Dedekind. -/
theorem nonNormalConjClassCount_eq_zero_iff [Finite G] :
    nonNormalConjClassCount G = 0 ↔ IsDedekind G := by
  rw [nonNormalConjClassCount_def, Nat.card_eq_zero]
  have hnotinf : ¬ Infinite (nonNormalConjClasses G) := not_infinite_iff_finite.mpr inferInstance
  rw [or_iff_left hnotinf, isEmpty_subtype, isDedekind_iff]
  simp only [nonNormalConjClasses_def, Set.mem_image, mem_nonNormalSubgroups_iff, not_exists,
    not_and]
  constructor
  · intro h H
    by_contra hH
    exact h (MulAction.orbit (ConjAct G) H) H hH rfl
  · intro h _ H hH _
    exact hH (h H)

/-- A finite Dedekind group has `nonNormalConjClassCount G = 0`. -/
theorem nonNormalConjClassCount_eq_zero_of_isDedekind [Finite G] [IsDedekind G] :
    nonNormalConjClassCount G = 0 :=
  nonNormalConjClassCount_eq_zero_iff.mpr inferInstance

/-- A finite group `G` has `nonNormalConjClassCount G = 1` if and only if there exists a
non-normal subgroup `H ≤ G` and every non-normal subgroup of `G` lies in the conjugacy orbit of
`H`. -/
theorem nonNormalConjClassCount_eq_one_iff_exists_orbit :
    nonNormalConjClassCount G = 1 ↔
      ∃ H : Subgroup G, ¬ H.Normal ∧
        ∀ K : Subgroup G, ¬ K.Normal → K ∈ MulAction.orbit (ConjAct G) H := by
  rw [nonNormalConjClassCount_def, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨⟨S, H, hH, rfl⟩, huniq⟩
    refine ⟨H, hH, fun K hK ↦ ?_⟩
    have hEq : (⟨MulAction.orbit (ConjAct G) K, K, hK, rfl⟩ : nonNormalConjClasses G) =
        ⟨MulAction.orbit (ConjAct G) H, H, hH, rfl⟩ := huniq _
    have horb : MulAction.orbit (ConjAct G) K = MulAction.orbit (ConjAct G) H :=
      congrArg Subtype.val hEq
    rw [← horb]
    exact MulAction.mem_orbit_self K
  · rintro ⟨H, hH, hall⟩
    refine ⟨⟨MulAction.orbit (ConjAct G) H, H, hH, rfl⟩, ?_⟩
    rintro ⟨S, K, hK, rfl⟩
    apply Subtype.ext
    exact MulAction.orbit_eq_iff.mpr (hall K hK)

/-- Isomorphic groups have the same number of conjugacy classes of non-normal subgroups. -/
theorem nonNormalConjClassCount_congr (e : G ≃* G') :
    nonNormalConjClassCount G = nonNormalConjClassCount G' := by
  rw [nonNormalConjClassCount_def, nonNormalConjClassCount_def]
  let mapSub : Subgroup G ≃ Subgroup G' :=
    { toFun := Subgroup.map (e : G →* G')
      invFun := Subgroup.map (e.symm : G' →* G)
      left_inv := fun H ↦ by rw [Subgroup.map_map]; simp
      right_inv := fun K ↦ by rw [Subgroup.map_map]; simp }
  have hsmul : ∀ (g : ConjAct G) (H : Subgroup G),
      mapSub (g • H) = ConjAct.toConjAct (e (ConjAct.ofConjAct g)) • mapSub H := by
    intro g H
    ext y
    simp only [mapSub, Equiv.coe_fn_mk, Subgroup.mem_map, MonoidHom.coe_ofClass,
      mem_toConjAct_smul_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff] at hx
      refine ⟨(ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g, hx, ?_⟩
      simp [map_mul, map_inv]
    · rintro ⟨x, hx, hxy⟩
      refine ⟨ConjAct.ofConjAct g * x * (ConjAct.ofConjAct g)⁻¹, ?_, ?_⟩
      · rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
        simpa [mul_assoc] using hx
      · have h1 : e (ConjAct.ofConjAct g * x * (ConjAct.ofConjAct g)⁻¹) =
            e (ConjAct.ofConjAct g) * e x * (e (ConjAct.ofConjAct g))⁻¹ := by
          simp [map_mul, map_inv]
        rw [h1, hxy]; group
  have hnorm : ∀ H : Subgroup G, (mapSub H).Normal ↔ H.Normal := by
    intro H
    refine ⟨fun h ↦ ?_, fun h ↦ h.map (e : G →* G') e.surjective⟩
    have h1 := h.map (e.symm : G' →* G) e.symm.surjective
    simpa [mapSub, Subgroup.map_map] using h1
  have horb : ∀ H : Subgroup G,
      (mapSub '' MulAction.orbit (ConjAct G) H) = MulAction.orbit (ConjAct G') (mapSub H) := by
    intro H
    ext K
    simp only [Set.mem_image, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct g)), (hsmul g H).symm⟩
    · rintro ⟨g', rfl⟩
      refine ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g')) • H, ⟨_, rfl⟩, ?_⟩
      rw [hsmul]
      simp
  refine Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦
        ⟨mapSub '' S, by
          rcases hS with ⟨H, hH, rfl⟩
          exact ⟨mapSub H, (hnorm H).not.mpr hH, (horb H).symm⟩⟩
      invFun := fun ⟨S', hS'⟩ ↦
        ⟨mapSub.symm '' S', by
          rcases hS' with ⟨K, hK, rfl⟩
          refine ⟨mapSub.symm K, ?_, ?_⟩
          · intro h
            exact hK (by simpa using (hnorm (mapSub.symm K)).mpr h)
          · have h1 := horb (mapSub.symm K)
            rw [Equiv.apply_symm_apply] at h1
            dsimp only
            rw [← h1]
            ext L
            simp⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext L; simp)
      right_inv := fun ⟨S', _⟩ ↦ Subtype.ext (by ext L; simp) }

/-- Passing to a quotient `G ⧸ N` does not increase the number of conjugacy classes of
non-normal subgroups. -/
theorem nonNormalConjClassCount_quotient_le [Finite G] (N : Subgroup G) [N.Normal] :
    nonNormalConjClassCount (G ⧸ N) ≤ nonNormalConjClassCount G := by
  rw [nonNormalConjClassCount_def, nonNormalConjClassCount_def]
  have hcomap_smul : ∀ (g : G) (K : Subgroup (G ⧸ N)),
      (ConjAct.toConjAct (QuotientGroup.mk' N g) • K).comap (QuotientGroup.mk' N) =
        ConjAct.toConjAct g • (K.comap (QuotientGroup.mk' N)) := by
    intro g K
    ext x
    simp only [Subgroup.mem_comap, mem_toConjAct_smul_iff, map_mul, map_inv]
  have hcomap_norm : ∀ K : Subgroup (G ⧸ N),
      (K.comap (QuotientGroup.mk' N)).Normal ↔ K.Normal := by
    intro K
    refine ⟨fun h ↦ ?_, fun h ↦ h.comap _⟩
    have h1 := h.map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h1
  let f : nonNormalConjClasses (G ⧸ N) → nonNormalConjClasses G := fun ⟨S, hS⟩ ↦
    let K := Classical.choose hS
    let hK := Classical.choose_spec hS
    ⟨MulAction.orbit (ConjAct G) (K.comap (QuotientGroup.mk' N)),
      K.comap (QuotientGroup.mk' N), (hcomap_norm K).not.mpr hK.1, rfl⟩
  refine Nat.card_le_card_of_injective f ?_
  rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
  dsimp only [f] at hEq
  have horb := congrArg Subtype.val hEq
  dsimp only at horb
  let K₁ := Classical.choose hS₁
  let K₂ := Classical.choose hS₂
  have hK₁ := Classical.choose_spec hS₁
  have hK₂ := Classical.choose_spec hS₂
  have hmem : K₁.comap (QuotientGroup.mk' N) ∈
      MulAction.orbit (ConjAct G) (K₂.comap (QuotientGroup.mk' N)) := by
    rw [← horb]; exact MulAction.mem_orbit_self _
  rcases hmem with ⟨g, hg⟩
  change g • K₂.comap (QuotientGroup.mk' N) = K₁.comap (QuotientGroup.mk' N) at hg
  have hKeq : ConjAct.toConjAct (QuotientGroup.mk' N (ConjAct.ofConjAct g)) • K₂ = K₁ := by
    have h1 := hcomap_smul (ConjAct.ofConjAct g) K₂
    rw [ConjAct.toConjAct_ofConjAct, hg] at h1
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N) h1
  apply Subtype.ext
  change S₁ = S₂
  rw [← hK₁.2, ← hK₂.2]
  exact MulAction.orbit_eq_iff.mpr ⟨ConjAct.toConjAct (QuotientGroup.mk' N (ConjAct.ofConjAct g)),
    hKeq⟩

/-- **Coprime direct product formula with a Dedekind factor**: if `G₁` and `G₂` are finite groups
of coprime orders (via `AreCoprimeMulTorsion G₁ G₂`) and `G₂` is Dedekind, then
$\gamma(G_1 \times G_2) = \gamma(G_1) \cdot |\mathcal{L}(G_2)|$. -/
theorem nonNormalConjClassCount_prod_of_isDedekind_right {G₁ G₂ : Type*}
    [Group G₁] [Group G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) [IsDedekind G₂] :
    nonNormalConjClassCount (G₁ × G₂) =
      nonNormalConjClassCount G₁ * Nat.card (Subgroup G₂) := by
  rw [nonNormalConjClassCount_def, nonNormalConjClassCount_def, ← Nat.card_prod]
  have hsmul_prod : ∀ (g : ConjAct (G₁ × G₂)) (A : Subgroup G₁) (B : Subgroup G₂),
      g • (A.prod B) = (ConjAct.toConjAct (ConjAct.ofConjAct g).1 • A).prod B := by
    intro g A B
    have hB : B.Normal := IsDedekind.normal B
    ext ⟨x, y⟩
    rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff, Subgroup.mem_prod,
      Subgroup.mem_prod, mem_toConjAct_smul_iff]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      have := hB.conj_mem _ hy (ConjAct.ofConjAct g).2
      simpa [mul_assoc] using this
    · rintro ⟨hx, hy⟩
      exact ⟨hx, hB.conj_mem' _ hy (ConjAct.ofConjAct g).2⟩
  have hnorm_prod : ∀ (A : Subgroup G₁) (B : Subgroup G₂),
      (A.prod B).Normal ↔ A.Normal := by
    intro A B
    have hB : B.Normal := IsDedekind.normal B
    rw [Subgroup.prod_normal_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB⟩⟩
  have hmap_fst : ∀ (A : Subgroup G₁) (B : Subgroup G₂),
      (A.prod B).map (MonoidHom.fst G₁ G₂) = A := fun A B ↦ by
    ext x; simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_fst]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp.1, fun hx ↦ ⟨(x, 1), ⟨hx, B.one_mem⟩, rfl⟩⟩
  have hmap_snd : ∀ (A : Subgroup G₁) (B : Subgroup G₂),
      (A.prod B).map (MonoidHom.snd G₁ G₂) = B := fun A B ↦ by
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_snd]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ hpy ▸ hp.2, fun hy ↦ ⟨(1, y), ⟨A.one_mem, hy⟩, rfl⟩⟩
  let toF : nonNormalConjClasses (G₁ × G₂) → nonNormalConjClasses G₁ × Subgroup G₂ :=
    fun ⟨S, hS⟩ ↦
      let L := Classical.choose hS
      let hL := Classical.choose_spec hS
      let A := L.map (MonoidHom.fst G₁ G₂)
      let B := L.map (MonoidHom.snd G₁ G₂)
      have hLA : ¬ A.Normal := by
        intro hA
        have hLn : L.Normal := by
          rw [hcop.eq_prod_map L]
          exact (hnorm_prod A B).mpr hA
        exact hL.1 hLn
      (⟨MulAction.orbit (ConjAct G₁) A, A, hLA, rfl⟩, B)
  let invF : nonNormalConjClasses G₁ × Subgroup G₂ → nonNormalConjClasses (G₁ × G₂) :=
    fun ⟨⟨S₁, hS₁⟩, B⟩ ↦
      let A := Classical.choose hS₁
      let hA := Classical.choose_spec hS₁
      ⟨MulAction.orbit (ConjAct (G₁ × G₂)) (A.prod B),
        A.prod B, (hnorm_prod A B).not.mpr hA.1, rfl⟩
  refine Nat.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨S, hS⟩ ↦ by
        apply Subtype.ext
        dsimp only [toF, invF]
        let L := Classical.choose hS
        have hL := Classical.choose_spec hS
        let A := L.map (MonoidHom.fst G₁ G₂)
        let B := L.map (MonoidHom.snd G₁ G₂)
        have hLA : ¬ A.Normal := fun hA ↦ by
          have hLn : L.Normal := by
            rw [hcop.eq_prod_map L]
            exact (hnorm_prod A B).mpr hA
          exact hL.1 hLn
        let A' := Classical.choose (⟨A, hLA, rfl⟩ : MulAction.orbit (ConjAct G₁) A ∈
          nonNormalConjClasses G₁)
        have hA' := Classical.choose_spec (⟨A, hLA, rfl⟩ : MulAction.orbit (ConjAct G₁) A ∈
          nonNormalConjClasses G₁)
        have hmem : A' ∈ MulAction.orbit (ConjAct G₁) A := by
          rw [← hA'.2]; exact MulAction.mem_orbit_self A'
        rcases hmem with ⟨g₁, hg₁⟩
        change g₁ • A = A' at hg₁
        change MulAction.orbit (ConjAct (G₁ × G₂)) (A'.prod B) = S
        rw [← hL.2]
        change MulAction.orbit (ConjAct (G₁ × G₂)) (A'.prod B) =
          MulAction.orbit (ConjAct (G₁ × G₂)) L
        rw [hcop.eq_prod_map L]
        refine MulAction.orbit_eq_iff.mpr ⟨ConjAct.toConjAct (ConjAct.ofConjAct g₁, (1 : G₂)), ?_⟩
        change ConjAct.toConjAct (ConjAct.ofConjAct g₁, (1 : G₂)) • (A.prod B) = A'.prod B
        rw [hsmul_prod]
        simp only [ConjAct.ofConjAct_toConjAct, ConjAct.toConjAct_ofConjAct, hg₁]
      right_inv := fun ⟨⟨S₁, hS₁⟩, B⟩ ↦ by
        dsimp only [toF, invF]
        let A := Classical.choose hS₁
        have hA := Classical.choose_spec hS₁
        let hprod : MulAction.orbit (ConjAct (G₁ × G₂)) (A.prod B) ∈
            nonNormalConjClasses (G₁ × G₂) := ⟨A.prod B, (hnorm_prod A B).not.mpr hA.1, rfl⟩
        let L := Classical.choose hprod
        have hL := Classical.choose_spec hprod
        have hmem : L ∈ MulAction.orbit (ConjAct (G₁ × G₂)) (A.prod B) := by
          rw [← hL.2]; exact MulAction.mem_orbit_self L
        rcases hmem with ⟨g, hg⟩
        change g • (A.prod B) = L at hg
        rw [hsmul_prod] at hg
        have hfst : L.map (MonoidHom.fst G₁ G₂) =
            ConjAct.toConjAct (ConjAct.ofConjAct g).1 • A := by
          rw [← hg]; exact hmap_fst _ _
        have hsnd : L.map (MonoidHom.snd G₁ G₂) = B := by
          rw [← hg]; exact hmap_snd _ _
        refine Prod.ext (Subtype.ext ?_) hsnd
        change MulAction.orbit (ConjAct G₁) (L.map (MonoidHom.fst G₁ G₂)) = S₁
        rw [hfst, ← hA.2]
        exact MulAction.orbit_eq_iff.mpr ⟨ConjAct.toConjAct (ConjAct.ofConjAct g).1, rfl⟩ }

end BasicLemmas

end Group

/-! ### 2. Converse of Brandl's Theorem: Explicit Families with $\gamma(G) = 1$ -/

namespace SplitMetacyclicGroup

section NonNormalConjClassCountOne

/-- Universal homomorphism out of `SplitMetacyclicGroup m d u hu` (for $d \neq 0$): given
$a, b \in G$ with $a^m = 1$, $b^d = 1$, and $b a b^{-1} = a^{\tilde{u}}$, sending
$(i, 0) \mapsto a^i$ and $(0, j) \mapsto b^j$. -/
def liftHom {G : Type*} [Group G] {m d : ℕ} (hd : d ≠ 0) {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {a b : G} (ha : a ^ m = 1) (hb : b ^ d = 1)
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ)) :
    SplitMetacyclicGroup m d u hu →* G :=
  let φa : Multiplicative (ZMod m) →* G :=
    (ZMod.lift m ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by
      simpa using congrArg Additive.ofMul ha⟩).toMultiplicativeLeft
  let φb : Multiplicative (ZMod d) →* G :=
    (ZMod.lift d ⟨zmultiplesHom (Additive G) (Additive.ofMul b), by
      simpa using congrArg Additive.ofMul hb⟩).toMultiplicativeLeft
  have hφa_int : ∀ z : ℤ, φa (Multiplicative.ofAdd (z : ZMod m)) = a ^ z := fun z ↦ by
    let p : {f : ℤ →+ Additive G // f (m : ℤ) = 0} :=
      ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by simpa using congrArg Additive.ofMul ha⟩
    simpa only [φa, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
      congrArg Additive.toMul (ZMod.lift_coe m p z)
  have hφb_int : ∀ z : ℤ, φb (Multiplicative.ofAdd (z : ZMod d)) = b ^ z := fun z ↦ by
    let p : {f : ℤ →+ Additive G // f (d : ℤ) = 0} :=
      ⟨zmultiplesHom (Additive G) (Additive.ofMul b), by simpa using congrArg Additive.ofMul hb⟩
    simpa only [φb, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
      congrArg Additive.toMul (ZMod.lift_coe d p z)
  have hzpow_mod : ∀ z₁ z₂ : ℤ, (z₁ : ZMod m) = (z₂ : ZMod m) → a ^ z₁ = a ^ z₂ := fun z₁ z₂ h ↦ by
    have hdvd : (m : ℤ) ∣ z₁ - z₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have heq : z₁ = z₂ + (m : ℤ) * q := by linarith
    rw [heq, zpow_add, zpow_mul, zpow_natCast, ha, one_zpow, mul_one]
  have hconj_pow : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ =
      a ^ (ZMod.cast (((u ^ k : (ZMod m)ˣ) : ZMod m)) : ℤ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
      have h1 := hzpow_mod 1 (ZMod.cast (1 : ZMod m) : ℤ) (by simp)
      rwa [zpow_one] at h1
    | succ k ih =>
      have hre : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
        rw [pow_succ']; group
      rw [hre, ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply, hconj, ← zpow_mul]
      exact hzpow_mod _ _ (by push_cast; simp [pow_succ'])
  SemidirectProduct.lift φa φb fun y ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    change φa (action m d u hu y x) = φb y * φa x * (φb y)⁻¹
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hy : y = Multiplicative.ofAdd (j : ZMod d) := by rw [hj, ofAdd_toAdd]
    have hx : x = Multiplicative.ofAdd (z : ZMod m) := by rw [hz, ofAdd_toAdd]
    rw [hy, hx, action_ofAdd_intCast, hφb_int, hφa_int]
    have hpow_z : ∀ k : ℕ, b ^ k * a ^ z * (b ^ k)⁻¹ =
        φa (Multiplicative.ofAdd ((((u ^ k : (ZMod m)ˣ) : ZMod m)) * (z : ZMod m))) := fun k ↦ by
      have hc : b ^ k * a ^ z * (b ^ k)⁻¹ = (b ^ k * a * (b ^ k)⁻¹) ^ z := by
        simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj (b ^ k)) a z
      rw [hc, hconj_pow k, ← zpow_mul, ← hφa_int]
      congr 1; apply Multiplicative.toAdd.injective; simp
    have hbd_int : ∀ r : ℤ, b ^ ((d : ℤ) * r) = 1 := fun r ↦ by
      rw [zpow_mul, zpow_natCast, hb, one_zpow]
    have hud_int : ∀ r : ℤ, u ^ ((d : ℤ) * r) = 1 := fun r ↦ by
      rw [zpow_mul, zpow_natCast, hu, one_zpow]
    cases j with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hpow_z k]
    | negSucc n =>
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      let k : ℕ := (n + 1) * d - (n + 1)
      have hjeq : (Int.negSucc n : ℤ) = (k : ℤ) + (d : ℤ) * (-(n + 1 : ℤ)) := by
        have hle : n + 1 ≤ (n + 1) * d := Nat.le_mul_of_pos_right (n + 1) hd_pos
        dsimp only [k]
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        change -((n + 1 : ℕ) : ℤ) = _
        push_cast; ring
      rw [hjeq, zpow_add, zpow_add, hbd_int, hud_int, mul_one, mul_one, zpow_natCast,
        zpow_natCast, hpow_z k]

/-- For primes $p, q$ with $q \mid p - 1$, $1 \le n$, and a unit
$u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of order $q$, the split metacyclic group
$M(p, q^n, u) \cong \mathbb{Z}_p \rtimes \mathbb{Z}_{q^n}$ satisfies $\gamma(M(p, q^n, u)) = 1$. -/
theorem nonNormalConjClassCount_eq_one {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 1 ≤ n)
    {u : (ZMod p)ˣ} (hu_ord : orderOf u = q) (hu : u ^ (q ^ n) = 1) :
    Group.nonNormalConjClassCount (SplitMetacyclicGroup p (q ^ n) u hu) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqn_pos : 0 < q ^ n := pow_pos hq.pos n
  have : NeZero (q ^ n) := ⟨hqn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup p (q ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero hp.ne_zero hqn_pos.ne')
  have hu_ne : u ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hu_ord
    exact hq.ne_one hu_ord.symm
  have hu_sub_ne : (u : ZMod p) - 1 ≠ 0 := by
    intro h0; exact hu_ne (Units.ext (sub_eq_zero.mp h0))
  have hcomm_eq :
      commutator (SplitMetacyclicGroup p (q ^ n) u hu) = baseSubgroup p (q ^ n) u hu := by
    rw [commutator_eq_zpowers]
    refine le_antisymm (Subgroup.zpowers_le.mpr (by rw [mem_baseSubgroup_iff]; rfl)) ?_
    intro g hg
    rw [mem_zpowers_inl_ofAdd_iff]
    refine ⟨((u : ZMod p) - 1)⁻¹ * Multiplicative.toAdd g.left, ?_⟩
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simpa [mem_baseSubgroup_iff] using hg)
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [← mul_assoc, mul_inv_cancel₀ hu_sub_ne, one_mul]
  let S : Subgroup (SplitMetacyclicGroup p (q ^ n) u hu) :=
    Subgroup.zpowers (s p (q ^ n) u hu)
  have hS_not_norm : ¬ S.Normal := by
    intro hN
    have hconj : a p (q ^ n) u hu * (s p (q ^ n) u hu)⁻¹ * (a p (q ^ n) u hu)⁻¹ ∈ S :=
      hN.conj_mem _ (inv_mem (Subgroup.mem_zpowers _)) _
    have hcomm_mem : ⁅s p (q ^ n) u hu, a p (q ^ n) u hu⁆ ∈ S := by
      have hmul : s p (q ^ n) u hu * (a p (q ^ n) u hu * (s p (q ^ n) u hu)⁻¹ *
          (a p (q ^ n) u hu)⁻¹) = ⁅s p (q ^ n) u hu, a p (q ^ n) u hu⁆ := by
        rw [commutatorElement_def]; group
      exact hmul ▸ S.mul_mem (Subgroup.mem_zpowers _) hconj
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm_mem
    have hsz : (s p (q ^ n) u hu) ^ z =
        SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod (q ^ n))) ^ z) := by
      rw [s_def, map_zpow]
    have hcom := commutatorElement_s_inl p (q ^ n) u hu 1
    rw [mul_one] at hcom
    have hl := congrArg (fun g : SplitMetacyclicGroup p (q ^ n) u hu ↦ Multiplicative.toAdd g.left)
      (hcom.symm.trans (hz.symm.trans hsz))
    simp only [SemidirectProduct.left_inl, SemidirectProduct.left_inr, toAdd_ofAdd,
      toAdd_one] at hl
    exact hu_sub_ne hl
  have hS_card : Nat.card S = q ^ n := by
    rw [Nat.card_zpowers, s_def, orderOf_injective SemidirectProduct.inr
      SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (q ^ n)) = q ^ n
    exact ZMod.addOrderOf_one (q ^ n)
  have hB_card : Nat.card (baseSubgroup p (q ^ n) u hu) = p := by
    rw [Nat.card_congr (baseSubgroupMulEquiv p (q ^ n) u hu).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpq_ne : p ≠ q := by
    intro heq
    subst heq
    have h1 : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos)) h1
  rw [Group.nonNormalConjClassCount_eq_one_iff_exists_orbit]
  refine ⟨S, hS_not_norm, fun K hK ↦ ?_⟩
  have hBK : baseSubgroup p (q ^ n) u hu ⊓ K = ⊥ := by
    have hdvd0 := Subgroup.card_dvd_of_le (inf_le_left : baseSubgroup p (q ^ n) u hu ⊓ K ≤ _)
    have hdvd : Nat.card (baseSubgroup p (q ^ n) u hu ⊓ K : Subgroup _) ∣ p := by
      simpa only [hB_card] using hdvd0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact (Subgroup.eq_bot_iff_card _).mpr h1
    · exfalso
      have hle : baseSubgroup p (q ^ n) u hu ≤ K := by
        have heq : (baseSubgroup p (q ^ n) u hu ⊓ K : Subgroup _) = baseSubgroup p (q ^ n) u hu :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, hB_card])
        exact heq ▸ inf_le_right
      exact hK (Subgroup.Normal.of_commutator_le (G := SplitMetacyclicGroup p (q ^ n) u hu)
        (hcomm_eq ▸ hle))
  have hK_dvd_qn : Nat.card K ∣ q ^ n := by
    have hinj : Function.Injective ((SemidirectProduct.rightHom
        (φ := action p (q ^ n) u hu)).domRestrict K) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hker
      rw [Subgroup.mem_bot, Subtype.ext_iff]
      have hxB : x ∈ baseSubgroup p (q ^ n) u hu := hker
      have hxinf : x ∈ baseSubgroup p (q ^ n) u hu ⊓ K := ⟨hxB, hx⟩
      rw [hBK, Subgroup.mem_bot] at hxinf
      exact hxinf
    have hcard : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
        (φ := action p (q ^ n) u hu))) := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
          K.map (SemidirectProduct.rightHom (φ := action p (q ^ n) u hu))))
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx, hxy⟩ ↦
          ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [hcard]
    have hsub := Subgroup.card_subgroup_dvd_card
      (K.map (SemidirectProduct.rightHom (φ := action p (q ^ n) u hu)))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsub
  have hK_eq_qn : Nat.card K = q ^ n := by
    obtain ⟨m, hm_le, hKm⟩ := (Nat.dvd_prime_pow hq).mp hK_dvd_qn
    rcases eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact hKm
    · exfalso
      apply hK
      have hK_le_center : K ≤ Subgroup.center (SplitMetacyclicGroup p (q ^ n) u hu) := by
        intro k hk
        rw [Subgroup.mem_center_iff]
        have hk_pow : k ^ (q ^ m) = 1 := by
          have h1 : (⟨k, hk⟩ : K) ^ Nat.card K = 1 := by
            let _ := Fintype.ofFinite K
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [hKm] at h1
          exact congrArg Subtype.val h1
        have hkr_pow : k.right ^ (q ^ m) = 1 := by
          have h1 := congrArg (SemidirectProduct.rightHom (φ := action p (q ^ n) u hu)) hk_pow
          rw [map_pow, map_one] at h1
          exact h1
        have hkr_add : q ^ m • Multiplicative.toAdd k.right = 0 := by
          have := congrArg Multiplicative.toAdd hkr_pow
          simpa using this
        have hqdvd_r : q ∣ (Multiplicative.toAdd k.right).val := by
          have hdvd : q ^ n ∣ q ^ m * (Multiplicative.toAdd k.right).val := by
            rw [← ZMod.natCast_eq_zero_iff]
            simpa [nsmul_eq_mul] using hkr_add
          have hqn_split : q ^ n = q ^ m * q ^ (n - m) := by
            rw [← pow_add]; congr 1; omega
          have h1 : q ^ (n - m) ∣ (Multiplicative.toAdd k.right).val :=
            (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos m)).mp (hqn_split ▸ hdvd)
          exact dvd_trans (dvd_pow_self q (by omega : n - m ≠ 0)) h1
        have hu_kr : u ^ (ZMod.cast (Multiplicative.toAdd k.right) : ℤ) = 1 := by
          rw [ZMod.cast_eq_val, zpow_natCast]
          obtain ⟨t, ht⟩ := hqdvd_r
          rw [ht, pow_mul, ← hu_ord, pow_orderOf_eq_one, one_pow]
        have hkl_one : k.left = 1 := by
          have hpow_left : ∀ r : ℕ, (k ^ r).left = k.left ^ r := fun r ↦ by
            induction r with
            | zero => simp
            | succ r ih =>
              rw [pow_succ', SemidirectProduct.mul_left, ih]
              apply Multiplicative.toAdd.injective
              simp [action_apply_toAdd, hu_kr, pow_succ']
          have hkl_pow : k.left ^ (q ^ m) = 1 := by
            rw [← hpow_left (q ^ m), hk_pow]; rfl
          have hkl_p : k.left ^ p = 1 := by
            apply Multiplicative.toAdd.injective
            simp [nsmul_eq_mul]
          have hcop_pm : Nat.Coprime p (q ^ m) :=
            (hp.coprime_iff_not_dvd.mpr fun h ↦
              hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_right m
          have hord1 : orderOf k.left = 1 :=
            Nat.eq_one_of_dvd_coprimes hcop_pm
              (orderOf_dvd_of_pow_eq_one hkl_p) (orderOf_dvd_of_pow_eq_one hkl_pow)
          exact orderOf_eq_one_iff.mp hord1
        intro g
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by
          simp [SemidirectProduct.mul_right, mul_comm])
        simp only [SemidirectProduct.mul_left, hkl_one, toAdd_mul, toAdd_one,
          action_apply_toAdd, hu_kr, Units.val_one, one_mul, mul_zero, add_zero]
      exact Subgroup.normal_of_le_center hK_le_center
  have hfact : (Nat.card (SplitMetacyclicGroup p (q ^ n) u hu)).factorization q = n := by
    rw [nat_card, Nat.factorization_mul hp.ne_zero hqn_pos.ne', add_apply,
      hp.factorization, Finsupp.single_eq_of_ne hpq_ne.symm, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, zero_add]
  let PS : Sylow q (SplitMetacyclicGroup p (q ^ n) u hu) :=
    Sylow.ofCard S (by rw [hS_card, hfact])
  let PK : Sylow q (SplitMetacyclicGroup p (q ^ n) u hu) :=
    Sylow.ofCard K (by rw [hK_eq_qn, hfact])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SplitMetacyclicGroup p (q ^ n) u hu) PS PK
  refine ⟨ConjAct.toConjAct g, ?_⟩
  have hsub := congrArg (fun P : Sylow q (SplitMetacyclicGroup p (q ^ n) u hu) ↦
    (P : Set (SplitMetacyclicGroup p (q ^ n) u hu))) hg
  rw [Sylow.coe_smul] at hsub
  ext x
  have hx : x ∈ (PK : Set (SplitMetacyclicGroup p (q ^ n) u hu)) ↔ x ∈ K := Iff.rfl
  rw [← hx, ← hsub, Group.mem_toConjAct_smul_iff, Set.mem_smul_set]
  constructor
  · intro hmem
    exact ⟨g⁻¹ * x * g, hmem, by rw [MulAut.smul_def, MulAut.conj_apply]; group⟩
  · rintro ⟨y, hy, rfl⟩
    rw [MulAut.smul_def, MulAut.conj_apply]
    have hyS : y ∈ S := hy
    simpa [mul_assoc] using hyS

end NonNormalConjClassCountOne

end SplitMetacyclicGroup

namespace ModularMaximalCyclicGroup

section NonNormalConjClassCountOne

/-- For every prime $p$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$, the modular
maximal-cyclic $p$-group $\mathrm{Mod}_{p, k}$ of order $p^{k+3}$ has exactly one conjugacy class
of non-normal subgroups: $\gamma(\mathrm{Mod}_{p, k}) = 1$. -/
theorem nonNormalConjClassCount_eq_one {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k) :
    Group.nonNormalConjClassCount (ModularMaximalCyclicGroup p k) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (ModularMaximalCyclicGroup p k) := finite hp k
  let s : ModularMaximalCyclicGroup p k :=
    SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)
  let S : Subgroup (ModularMaximalCyclicGroup p k) := Subgroup.zpowers s
  rw [Group.nonNormalConjClassCount_eq_one_iff_exists_orbit]
  refine ⟨S, not_normal_zpowers_s hp, fun K hK ↦ ?_⟩
  have hcomm_mem_of_not_dvd : ∀ x : ModularMaximalCyclicGroup p k,
      ¬ p ∣ (Multiplicative.toAdd x.left).val →
        commutator (ModularMaximalCyclicGroup p k) ≤ Subgroup.zpowers x := by
    intro x hx
    have hx_pow_unit : ∃ u : (ZMod (p ^ (k + 2)))ˣ,
        x ^ p = SemidirectProduct.inl (Multiplicative.ofAdd
          ((p : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2))))) := by
      have hu_x : IsUnit (Multiplicative.toAdd x.left) := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.left), ZMod.isUnit_iff_coprime]
        exact (hp.coprime_iff_not_dvd.mpr hx).symm.pow_right (k + 2)
      obtain ⟨ux, hux⟩ := hu_x
      rcases h with hp2 | hkpos
      · have hodd : Odd p := hp.odd_of_ne_two hp2
        exact ⟨ux, by rw [pow_of_odd hodd x, ← hux]⟩
      · rcases eq_or_ne p 2 with rfl | hp2'
        · obtain ⟨u2, hu2⟩ := isUnit_one_add_val_mul_two_pow hkpos (Multiplicative.toAdd x.right)
          refine ⟨ux * u2, ?_⟩
          rw [sq_two k x, Units.val_mul, hux, hu2]
          congr 1; apply Multiplicative.toAdd.injective; simp; ring
        · have hodd : Odd p := hp.odd_of_ne_two hp2'
          exact ⟨ux, by rw [pow_of_odd hodd x, ← hux]⟩
    obtain ⟨u, hu⟩ := hx_pow_unit
    rw [commutator_eq_zpowers, Subgroup.zpowers_le]
    have hmem : ((x ^ p) ^ (p ^ k)) ^
        (ZMod.cast (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) : ℤ) ∈
        Subgroup.zpowers x :=
      zpow_mem (pow_mem (pow_mem (Subgroup.mem_zpowers x) p) (p ^ k)) _
    have heq : ((x ^ p) ^ (p ^ k)) ^
        (ZMod.cast (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) : ℤ) =
        SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) := by
      rw [hu, ← map_pow, ← map_zpow]
      congr 1; apply Multiplicative.toAdd.injective
      simp only [toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul,
        ZMod.intCast_zmod_cast, Nat.cast_pow]
      calc (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) *
              ((p : ZMod (p ^ (k + 2))) ^ k *
                ((p : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2)))))
          = (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
              ((u : ZMod (p ^ (k + 2))) *
                ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) := by
            rw [pow_succ (p : ZMod (p ^ (k + 2))) k]; ring
        _ = (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by rw [Units.mul_inv, mul_one]
    rwa [heq] at hmem
  have hK_dvd : ∀ x ∈ K, p ∣ (Multiplicative.toAdd x.left).val := by
    intro x hx
    by_contra hndvd
    exact hK (Subgroup.Normal.of_commutator_le (G := ModularMaximalCyclicGroup p k)
      ((hcomm_mem_of_not_dvd x hndvd).trans (Subgroup.zpowers_le.mpr hx)))
  have hK_inf_base : K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k) = ⊥ := by
    by_contra hne
    have hcard_pos : 1 < Nat.card (K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k) : Subgroup _) :=
      (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
    have hp_dvd : p ^ 1 ∣ Nat.card (K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k) : Subgroup _) := by
      have hpG : IsPGroup p (K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
          (scaleUnit p k) (scaleUnit_pow p k) : Subgroup _) :=
        (isPGroup p k).to_subgroup _
      rw [pow_one]
      exact hpG.card_eq_or_dvd.resolve_left hcard_pos.ne'
    obtain ⟨L, hL_card, hL_le⟩ := Sylow.exists_subgroup_card_pow_prime_le hp
      (K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k))
      hp_dvd
    have hL_le_base : L ≤ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k) := hL_le.trans inf_le_right
    have hcomm_le_base : commutator (ModularMaximalCyclicGroup p k) ≤
        SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k) := by
      rw [commutator_eq_zpowers, Subgroup.zpowers_le]; simp
    have hL_eq_comm : L = commutator (ModularMaximalCyclicGroup p k) := by
      have h1 : L.subgroupOf (SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
            (scaleUnit p k) (scaleUnit_pow p k)) =
          (commutator (ModularMaximalCyclicGroup p k)).subgroupOf
            (SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
              (scaleUnit p k) (scaleUnit_pow p k)) := by
        rw [IsCyclic.subgroup_eq_iff_card_eq,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL_le_base).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hcomm_le_base).toEquiv,
          hL_card, pow_one, natCard_commutator hp k]
      have h2 := congrArg (Subgroup.map (SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k)).subtype) h1
      rwa [Subgroup.map_subgroupOf_eq_of_le hL_le_base,
        Subgroup.map_subgroupOf_eq_of_le hcomm_le_base] at h2
    exact hK (Subgroup.Normal.of_commutator_le (G := ModularMaximalCyclicGroup p k)
      (hL_eq_comm ▸ hL_le.trans inf_le_left))
  have hinj_K : Function.Injective ((SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k)
        (scaleUnit_pow p k))).domRestrict K) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨x, hx⟩ hker
    rw [Subgroup.mem_bot, Subtype.ext_iff]
    have hxinf : x ∈ K ⊓ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k) := ⟨hx, hker⟩
    rwa [hK_inf_base, Subgroup.mem_bot] at hxinf
  have hcard_K_map : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k)
        (scaleUnit_pow p k)))) :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
        K.map (SemidirectProduct.rightHom
          (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k)
            (scaleUnit_pow p k)))))
      ⟨fun x y h ↦ hinj_K (congrArg Subtype.val h), fun ⟨_, x, hx, hxy⟩ ↦
        ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
  have hK_dvd_p : Nat.card K ∣ p := by
    rw [hcard_K_map]
    have hsub := Subgroup.card_subgroup_dvd_card (K.map (SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k))))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsub
  have hK_card : Nat.card K = p := by
    rcases (Nat.dvd_prime hp).mp hK_dvd_p with h1 | hp_eq
    · exfalso; exact hK (((Subgroup.eq_bot_iff_card K).mpr h1) ▸ Subgroup.normal_bot)
    · exact hp_eq
  have hK_map_top : K.map (SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k)
        (scaleUnit_pow p k))) = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    have hcard_base : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard_base, ← hcard_K_map, hK_card]
  have hmem_top : Multiplicative.ofAdd (1 : ZMod p) ∈ K.map (SemidirectProduct.rightHom
      (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k))) :=
    hK_map_top ▸ Subgroup.mem_top _
  rcases hmem_top with ⟨y, hyK, hy_right⟩
  change y.right = Multiplicative.ofAdd (1 : ZMod p) at hy_right
  have hy_pow : y ^ p = 1 := by
    have h1 : (⟨y, hyK⟩ : K) ^ Nat.card K = 1 := by
      let _ := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [hK_card] at h1
    exact congrArg Subtype.val h1
  have hpy_zero : (p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd y.left = 0 := by
    have hyl :=
      congrArg (fun g : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd g.left) hy_pow
    rcases h with hp2 | hkpos
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      rw [pow_of_odd hodd y] at hyl
      simpa using hyl
    · rcases eq_or_ne p 2 with rfl | hp2'
      · rw [sq_two k y] at hyl
        simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
          toAdd_one] at hyl
        obtain ⟨u2, hu2⟩ := isUnit_one_add_val_mul_two_pow hkpos (Multiplicative.toAdd y.right)
        have h1 : ((2 : ZMod (2 ^ (k + 2))) * Multiplicative.toAdd y.left) *
            (u2 : ZMod (2 ^ (k + 2))) = 0 := by
          rw [hu2]; linear_combination hyl
        have h2 := congrArg (· * ((u2⁻¹ : (ZMod (2 ^ (k + 2)))ˣ) : ZMod (2 ^ (k + 2)))) h1
        simpa [mul_assoc] using h2
      · have hodd : Odd p := hp.odd_of_ne_two hp2'
        rw [pow_of_odd hodd y] at hyl
        simpa using hyl
  have hdvd_yl : p ^ (k + 1) ∣ (Multiplicative.toAdd y.left).val := by
    have h1 : p ^ (k + 2) ∣ p * (Multiplicative.toAdd y.left).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using hpy_zero
    have hpow : p ^ (k + 2) = p * p ^ (k + 1) := pow_succ' p (k + 1)
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (hpow ▸ h1)
  obtain ⟨c, hc⟩ := hdvd_yl
  let g : ModularMaximalCyclicGroup p k :=
    SemidirectProduct.inl (Multiplicative.ofAdd (-(c : ZMod (p ^ (k + 2)))))
  have hgsg : g * s * g⁻¹ = y := by
    have hgs : g * s * g⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd
          ((c : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))) * s := by
      have hcomm := SplitMetacyclicGroup.commutatorElement_s_inl (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k) (-(c : ZMod (p ^ (k + 2))))
      have h1 : g * s * g⁻¹ = ⁅g, s⁆ * s := by rw [commutatorElement_def]; group
      have h2 : ⁅g, s⁆ = ⁅s, g⁆⁻¹ := (commutatorElement_inv s g).symm
      rw [h1, h2]
      dsimp only [g]
      rw [hcomm, ← map_inv, ← ofAdd_neg]
      congr 2; apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, val_scaleUnit]; ring
    rw [hgs]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp [s, hy_right])
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, toAdd_mul, toAdd_ofAdd, s, SplitMetacyclicGroup.left_s, toAdd_one, add_zero]
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd y.left), hc]
    push_cast; ring
  have hy_ne : y ≠ 1 := by
    intro h1
    have hr := congrArg SemidirectProduct.right h1
    rw [hy_right] at hr
    have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective hr
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact one_ne_zero h10
  have hzy_eq_K : Subgroup.zpowers y = K := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyK) ?_
    rw [hK_card, Nat.card_zpowers]
    have hdvd : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one hy_pow
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hy_ne
    · exact hp_eq.ge
  refine ⟨ConjAct.toConjAct g, ?_⟩
  rw [← hzy_eq_K, ← hgsg]
  ext z
  simp only [Group.mem_toConjAct_smul_iff, S, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by
      have : (g * s * g⁻¹) ^ m = g * s ^ m * g⁻¹ := by
        simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj g) s m).symm
      rw [this, hm]; group⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by
      have : (g * s * g⁻¹) ^ m = g * s ^ m * g⁻¹ := by
        simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj g) s m).symm
      rw [this]; group⟩

end NonNormalConjClassCountOne

end ModularMaximalCyclicGroup

/-! ### 3. Concrete Non-Vacuity Witnesses -/

namespace Group

section NonNormalConjClassesWitnesses

/-- Concrete witness of a finite group with $\gamma(G) = 0$: `QuaternionGroup 2` ($Q_8$), a
non-abelian Dedekind (Hamiltonian) group. -/
theorem nonNormalConjClassCount_quaternionGroup_two :
    nonNormalConjClassCount (QuaternionGroup 2) = 0 :=
  nonNormalConjClassCount_eq_zero_of_isDedekind

/-- Concrete witness of a finite $p$-group with $\gamma(G) = 1$: `ModularMaximalCyclicGroup 3 0`
(of order $27$). -/
theorem nonNormalConjClassCount_modularMaximalCyclicGroup_three_zero :
    nonNormalConjClassCount (ModularMaximalCyclicGroup 3 0) = 1 :=
  ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one (by decide) (Or.inl (by decide))

/-- Concrete witness of a finite $2$-group with $\gamma(G) = 1$: `ModularMaximalCyclicGroup 2 1`
(of order $16$). -/
theorem nonNormalConjClassCount_modularMaximalCyclicGroup_two_one :
    nonNormalConjClassCount (ModularMaximalCyclicGroup 2 1) = 1 :=
  ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one Nat.prime_two (Or.inr Nat.one_pos)

end NonNormalConjClassesWitnesses

end Group

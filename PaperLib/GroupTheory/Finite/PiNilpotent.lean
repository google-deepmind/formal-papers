module

public import PaperLib.GroupTheory.Finite.UpperPSeries

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# $\pi$-Sylow Subgroups, $\pi$-Nilpotent Groups, and Coprime Automorphism Stabilization

This module develops:

1. The **$\pi$-Sylow property** (`Group.SatisfiesPiSylow`): existence, domination of
   $\pi$-subgroups, and conjugacy of Hall $\pi$-subgroups, together with isomorphism invariance and
   proofs for all finite solvable groups (Philip Hall's theorem) and singleton prime sets $\{p\}$
   (Sylow's theorem).
2. **$\pi$-nilpotent groups** (`Group.IsPiNilpotent`): groups $G$ for which $G / O_{\pi^c}(G)$ is a
   $\pi$-group, equivalence with `Group.IsPNilpotent` at $\pi = \{p\}$, isomorphism invariance,
   closure under quotients and subgroups, uniqueness and Hall characterization of normal
   $\pi^c$-complements (`eq_piCore_of_normal_isHallPiSubgroup`, `isPiNilpotent_tfae`), and the
   implication from nilpotency (`IsNilpotent.isPiNilpotent`).
3. **Coprime automorphism chain stabilization**: triviality of coprime-order automorphisms of a
   finite group stabilizing a normal series (`AddAut.eq_zero_of_stabilizes_normal_chain_of_coprime`,
   `eq_one_of_isPiGroup_compl_stabilizes_chain`) or acting nilpotently via iterated commutators
   $x \mapsto -x + \varphi(x)$ (`AddAut.eq_zero_of_coprime_of_iterated_sub_eq_zero`,
   `eq_one_of_isPiGroup_compl_iterated_sub_eq_zero`).
4. **Domain-authentic `[Nontrivial]` separation witnesses**: $\mathrm{Sym}(3)$ is
   $\{2\}$-nilpotent and satisfies `SatisfiesPiSylow π` for all $\pi$, $\mathrm{Sym}(3)$ fails
   `IsPiNilpotent {3}`, and $A_5$ fails `SatisfiesPiSylow {3, 5}`.

## Main declarations

- `Group.SatisfiesPiSylow`, `Group.satisfiesPiSylow_def`, `Group.satisfiesPiSylow_iff`,
  `Group.SatisfiesPiSylow.exists_le_isHallPiSubgroup`,
  `Group.SatisfiesPiSylow.exists_isHallPiSubgroup`, `Group.SatisfiesPiSylow.exists_conj_eq`,
  `Group.SatisfiesPiSylow.normalCore_eq_piCore`,
  `MulEquiv.satisfiesPiSylow_congr`, `Group.IsSolvable.satisfiesPiSylow`,
  `Group.satisfiesPiSylow_singleton`.
- `Group.IsPiNilpotent`, `Group.isPiNilpotent_def`, `Group.isPiNilpotent_iff`,
  `Group.isPiNilpotent_singleton_iff_isPNilpotent`, `MulEquiv.isPiNilpotent_congr`,
  `Group.IsPiNilpotent.of_surjective`, `Group.IsPiNilpotent.quotient`,
  `Group.IsPiNilpotent.subgroup`, `Group.eq_piCore_of_normal_isHallPiSubgroup`,
  `Group.isPiNilpotent_tfae`, `Group.isPiNilpotent_iff_isHallPiSubgroup_piCore`,
  `Group.isPiNilpotent_iff_exists_normal_isHallPiSubgroup`, `IsNilpotent.isPiNilpotent`.
- `AddAut.eq_zero_of_stabilizes_normal_chain_of_coprime`,
  `AddAut.eq_one_of_stabilizes_normal_chain_of_coprime`,
  `eq_one_of_isPiGroup_compl_stabilizes_chain`,
  `hom_eq_one_of_isPiGroup_compl_stabilizes_chain`,
  `AddAut.eq_zero_of_coprime_of_iterated_sub_eq_zero`,
  `AddAut.eq_one_of_coprime_of_iterated_sub_eq_zero`,
  `eq_one_of_isPiGroup_compl_iterated_sub_eq_zero`,
  `hom_eq_one_of_isPiGroup_compl_iterated_sub_eq_zero`.
- `Group.isPiNilpotent_two_perm_fin_three`, `Group.satisfiesPiSylow_perm_fin_three`,
  `Group.not_isPiNilpotent_three_perm_fin_three`,
  `Group.not_satisfiesPiSylow_three_five_alternatingGroup_fin_five`.

## References

* A. Ballester-Bolinches, P. Pérez-Altarriba, V. Pérez-Calabuig, *On finite trifactorised groups
  and Sylow and Hall theorems for skew braces*, arXiv:2606.24977 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

/-! ### 1. The $\pi$-Sylow property `Group.SatisfiesPiSylow` -/

namespace Group

section SatisfiesPiSylow

variable {π : Set ℕ} {G : Type*} [Group G]

variable (π G) in
/-- A group $G$ satisfies the *$\pi$-Sylow property* (`Group.SatisfiesPiSylow π G`, often denoted
$E_\pi$ / $D_\pi$ / $C_\pi$) if every $\pi$-subgroup of $G$ is contained in a Hall $\pi$-subgroup
of $G$ and any two Hall $\pi$-subgroups of $G$ are conjugate in $G$. -/
def SatisfiesPiSylow : Prop :=
  (∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
    (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
      ∃ g : G, MulAut.conj g • H₁ = H₂)

variable (π G) in
/-- Definitional expansion of `Group.SatisfiesPiSylow`. -/
theorem satisfiesPiSylow_def :
    SatisfiesPiSylow π G =
      ((∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
        (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
          ∃ g : G, MulAut.conj g • H₁ = H₂)) :=
  rfl

/-- Logical characterization of `Group.SatisfiesPiSylow`. -/
@[simp, grind =]
theorem satisfiesPiSylow_iff :
    SatisfiesPiSylow π G ↔
      (∀ K : Subgroup G, IsPiGroup π K → ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H) ∧
        (∀ H₁ H₂ : Subgroup G, H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
          ∃ g : G, MulAut.conj g • H₁ = H₂) :=
  Iff.rfl

/-- Domination: if `SatisfiesPiSylow π G` holds, every $\pi$-subgroup $K \le G$ is contained in
some Hall $\pi$-subgroup of $G$. -/
theorem SatisfiesPiSylow.exists_le_isHallPiSubgroup (hG : SatisfiesPiSylow π G)
    {K : Subgroup G} (hK : IsPiGroup π K) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H :=
  hG.1 K hK

/-- Existence: if `SatisfiesPiSylow π G` holds, $G$ possesses at least one Hall $\pi$-subgroup. -/
theorem SatisfiesPiSylow.exists_isHallPiSubgroup (hG : SatisfiesPiSylow π G) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π := by
  obtain ⟨H, hH, _⟩ := hG.exists_le_isHallPiSubgroup (IsPiGroup.of_bot π G)
  exact ⟨H, hH⟩

/-- Conjugacy: if `SatisfiesPiSylow π G` holds, any two Hall $\pi$-subgroups of $G$ are
conjugate. -/
theorem SatisfiesPiSylow.exists_conj_eq (hG : SatisfiesPiSylow π G)
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  hG.2 H₁ H₂ h₁ h₂

/-- Normal-core identity: in a finite group $G$ satisfying `SatisfiesPiSylow π G`, the normal core
`H.normalCore` of every Hall $\pi$-subgroup $H \le G$ equals $O_\pi(G)$. -/
theorem SatisfiesPiSylow.normalCore_eq_piCore [Finite G] (hG : SatisfiesPiSylow π G)
    {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    H.normalCore = Subgroup.piCore π G := by
  refine le_antisymm
    (Subgroup.le_piCore_of_isPiGroup (hH.isPiGroup.to_le H.normalCore_le)) ?_
  obtain ⟨H₀, hH₀, hle⟩ := hG.exists_le_isHallPiSubgroup (Subgroup.isPiGroup_piCore π G)
  obtain ⟨g, hg⟩ := hG.exists_conj_eq hH₀ hH
  refine Subgroup.normal_le_normalCore.mpr ?_
  rw [← hg]
  intro x hx
  refine Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (hle ?_)
  simpa [MulAut.smul_def, MulAut.conj_inv_apply] using
    (Subgroup.instNormalPiCore π G).conj_mem _ hx g⁻¹

end SatisfiesPiSylow

end Group

namespace MulEquiv

private lemma conj_smul_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (g : G) (K : Subgroup G) :
    MulAut.conj (e g) • K.map e.toMonoidHom = (MulAut.conj g • K).map e.toMonoidHom := by
  change Subgroup.map (MulAut.conj (e g)).toMonoidHom (K.map e.toMonoidHom) =
    Subgroup.map e.toMonoidHom (Subgroup.map (MulAut.conj g).toMonoidHom K)
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

private lemma satisfiesPiSylow_of_mulEquiv {π : Set ℕ} {A B : Type*} [Group A] [Group B]
    (φ : A ≃* B) (hA : Group.SatisfiesPiSylow π A) : Group.SatisfiesPiSylow π B := by
  have hcomp : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id B := by
    ext x
    exact φ.apply_symm_apply x
  refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  · have hK' : IsPiGroup π (K.map φ.symm.toMonoidHom) :=
      hK.of_equiv (φ.symm.subgroupMap K)
    obtain ⟨M, hM, hKM⟩ := hA.exists_le_isHallPiSubgroup hK'
    refine ⟨M.map φ.toMonoidHom, hM.map_mulEquiv φ, ?_⟩
    have hmap := Subgroup.map_mono (f := φ.toMonoidHom) hKM
    rwa [Subgroup.map_map, hcomp, Subgroup.map_id] at hmap
  · have h₁' : (H₁.map φ.symm.toMonoidHom).IsHallPiSubgroup π :=
      (Subgroup.isHallPiSubgroup_map_mulEquiv_iff φ.symm).mpr h₁
    have h₂' : (H₂.map φ.symm.toMonoidHom).IsHallPiSubgroup π :=
      (Subgroup.isHallPiSubgroup_map_mulEquiv_iff φ.symm).mpr h₂
    obtain ⟨g, hg⟩ := hA.exists_conj_eq h₁' h₂'
    refine ⟨φ g, ?_⟩
    have hmap := congrArg (Subgroup.map φ.toMonoidHom) hg
    rw [← conj_smul_map_equiv φ g, Subgroup.map_map, Subgroup.map_map,
      hcomp, Subgroup.map_id, Subgroup.map_id] at hmap
    exact hmap

/-- Group isomorphisms preserve `Group.SatisfiesPiSylow`. -/
theorem satisfiesPiSylow_congr {π : Set ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.SatisfiesPiSylow π G ↔ Group.SatisfiesPiSylow π H :=
  ⟨satisfiesPiSylow_of_mulEquiv e, satisfiesPiSylow_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

section SolvableAndSylow

/-- **Philip Hall's Theorem** packaged via `Group.SatisfiesPiSylow`: every finite solvable group
satisfies `SatisfiesPiSylow π G` for every set of primes $\pi$. -/
theorem IsSolvable.satisfiesPiSylow {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (π : Set ℕ) : SatisfiesPiSylow π G := by
  refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ h₁.exists_conj_eq h₂⟩
  obtain ⟨H₀, hH₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  obtain ⟨g, hg⟩ := hH₀.exists_conj_le_of_isPiGroup hK
  refine ⟨MulAut.conj g⁻¹ • H₀, hH₀.conj_smul g⁻¹, fun x hx ↦ ?_⟩
  have hx' : MulAut.conj g x ∈ H₀ :=
    hg (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) K hx)
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [MulAut.smul_def, MulAut.conj_apply] using hx'

/-- **Sylow's Theorem** packaged via `Group.SatisfiesPiSylow`: every finite group satisfies
`SatisfiesPiSylow {p} G` at any prime $p$. -/
theorem satisfiesPiSylow_singleton {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    SatisfiesPiSylow {p} G := by
  refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨P, hKP⟩ := (isPiGroup_singleton_iff_isPGroup.mp hK).exists_le_sylow
    exact ⟨P, Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩, hKP⟩
  · obtain ⟨P₁, rfl⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp h₁
    obtain ⟨P₂, rfl⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp h₂
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
    exact ⟨g, by rw [← hg, Sylow.smul_def]; rfl⟩

end SolvableAndSylow

/-! ### 2. $\pi$-Nilpotent groups `Group.IsPiNilpotent` -/

section IsPiNilpotent

variable {π : Set ℕ} {G H : Type*} [Group G] [Group H]

variable (π G) in
/-- A group $G$ is *$\pi$-nilpotent* (`Group.IsPiNilpotent π G`) if the quotient $G / O_{\pi^c}(G)$
by its $\pi^c$-core is a torsion $\pi$-group. For finite $G$, this is equivalent to $G$ admitting
a normal Hall $\pi^c$-subgroup (a normal $\pi$-complement). -/
def IsPiNilpotent : Prop :=
  IsPiGroup π (G ⧸ Subgroup.piCore πᶜ G)

variable (π G) in
/-- Definitional expansion of `Group.IsPiNilpotent`. -/
theorem isPiNilpotent_def :
    IsPiNilpotent π G = IsPiGroup π (G ⧸ Subgroup.piCore πᶜ G) :=
  rfl

/-- Characterization of `Group.IsPiNilpotent` via $G / O_{\pi^c}(G)$. -/
@[simp, grind =]
theorem isPiNilpotent_iff :
    IsPiNilpotent π G ↔ IsPiGroup π (G ⧸ Subgroup.piCore πᶜ G) :=
  Iff.rfl

/-- For a prime $p$, $\{p\}$-nilpotency coincides with $p$-nilpotency (`Group.IsPNilpotent p G`). -/
theorem isPiNilpotent_singleton_iff_isPNilpotent {p : ℕ} [Fact p.Prime] :
    IsPiNilpotent {p} G ↔ IsPNilpotent p G :=
  isPiGroup_singleton_iff_isPGroup.trans isPNilpotent_iff_isPGroup_quotient_piCore.symm

/-- Surjective group homomorphisms preserve $\pi$-nilpotency. -/
theorem IsPiNilpotent.of_surjective (hG : IsPiNilpotent π G) (f : G →* H)
    (hf : Function.Surjective f) : IsPiNilpotent π H := by
  rw [isPiNilpotent_iff] at hG ⊢
  let OG := Subgroup.piCore πᶜ G
  let OH := Subgroup.piCore πᶜ H
  have hmap : OG.map f ≤ OH := by
    rw [Subgroup.map_le_iff_le_comap, show OG = Subgroup.piCore πᶜ G from rfl,
      Subgroup.piCore_def, sSup_le_iff]
    rintro N ⟨hNnorm, hNpi⟩
    have : (N.map f).Normal := hNnorm.map f hf
    exact Subgroup.map_le_iff_le_comap.mp (Subgroup.le_piCore_of_isPiGroup (hNpi.map f))
  have hker : OG ≤ ((QuotientGroup.mk' OH).comp f).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← Subgroup.map_le_iff_le_comap]
    exact hmap
  refine hG.of_surjective (QuotientGroup.lift OG _ hker) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective OH q
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' OG x, rfl⟩

/-- Every quotient $G / N$ of a $\pi$-nilpotent group $G$ is $\pi$-nilpotent. -/
theorem IsPiNilpotent.quotient (hG : IsPiNilpotent π G) (N : Subgroup G) [N.Normal] :
    IsPiNilpotent π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

end IsPiNilpotent

end Group

namespace MulEquiv

/-- Group isomorphisms preserve $\pi$-nilpotency. -/
theorem isPiNilpotent_congr {π : Set ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsPiNilpotent π G ↔ Group.IsPiNilpotent π H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end MulEquiv

namespace Group

section IsPiNilpotentFinite

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G]

/-- Every subgroup $K$ of a finite $\pi$-nilpotent group $G$ is $\pi$-nilpotent. -/
theorem IsPiNilpotent.subgroup (hG : IsPiNilpotent π G) (K : Subgroup G) :
    IsPiNilpotent π K := by
  rw [isPiNilpotent_iff] at hG ⊢
  let O := Subgroup.piCore πᶜ G
  let OK := Subgroup.piCore πᶜ K
  let ι : ↥(O.subgroupOf K) →* O := ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hle : O.subgroupOf K ≤ OK := Subgroup.le_piCore_of_isPiGroup
    ((Subgroup.isPiGroup_piCore πᶜ G).of_injective ι fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : O ↦ (z : G)) h)))
  let f : K →* G ⧸ O := (QuotientGroup.mk' O).comp K.subtype
  have hf_ker : f.ker = O.subgroupOf K := by
    ext x
    exact QuotientGroup.eq_one_iff (x : G)
  refine ((hG.to_subgroup f.range).of_equiv
    ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange f)).symm).of_surjective
        (QuotientGroup.map (O.subgroupOf K) OK (MonoidHom.id K) (show O.subgroupOf K ≤ _ from hle))
        fun q ↦ ?_
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective OK q
  exact ⟨QuotientGroup.mk' (O.subgroupOf K) k, rfl⟩

/-- In a finite group $G$, any normal Hall $\pi^c$-subgroup $N \trianglelefteq G$ coincides with
$O_{\pi^c}(G)$. -/
theorem eq_piCore_of_normal_isHallPiSubgroup {N : Subgroup G} [N.Normal]
    (hN : N.IsHallPiSubgroup πᶜ) : N = Subgroup.piCore πᶜ G := by
  refine le_antisymm (Subgroup.le_piCore_of_isPiGroup hN.isPiGroup) ?_
  have hQ_pi : IsPiGroup π (G ⧸ N) :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      by_contra hp_not
      exact hN.not_dvd_index hp hp_not (N.index_eq_card ▸ hdvd)
  have hsub : Subsingleton ↥((Subgroup.piCore πᶜ G).map (QuotientGroup.mk' N)) :=
    IsPiGroup.subsingleton_of_disjoint disjoint_compl_left
      ((Subgroup.isPiGroup_piCore πᶜ G).map (QuotientGroup.mk' N))
      (hQ_pi.to_subgroup _)
  have hbot : (Subgroup.piCore πᶜ G).map (QuotientGroup.mk' N) = ⊥ :=
    eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr (congrArg Subtype.val (hsub.elim ⟨y, hy⟩ 1))
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- **Three-way characterization of finite $\pi$-nilpotent groups**:
1. `IsPiNilpotent π G` ($G / O_{\pi^c}(G)$ is a $\pi$-group);
2. `(Subgroup.piCore πᶜ G).IsHallPiSubgroup πᶜ` ($O_{\pi^c}(G)$ is a Hall $\pi^c$-subgroup);
3. `∃ N : Subgroup G, N.Normal ∧ N.IsHallPiSubgroup πᶜ` ($G$ has a normal Hall $\pi^c$-subgroup). -/
theorem isPiNilpotent_tfae :
    List.TFAE
      [IsPiNilpotent π G,
       (Subgroup.piCore πᶜ G).IsHallPiSubgroup πᶜ,
       ∃ N : Subgroup G, N.Normal ∧ N.IsHallPiSubgroup πᶜ] := by
  tfae_have 1 → 2 := fun hQ ↦ by
    rw [isPiNilpotent_iff] at hQ
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨Subgroup.isPiGroup_piCore πᶜ G, fun p hp hp_compl hdvd ↦ hp_compl ?_⟩
    exact (isPiGroup_iff_prime_dvd_card.mp hQ) p hp
      ((Subgroup.piCore πᶜ G).index_eq_card ▸ hdvd)
  tfae_have 2 → 3 := fun hO ↦ ⟨Subgroup.piCore πᶜ G, inferInstance, hO⟩
  tfae_have 3 → 1 := by
    rintro ⟨N, hNnorm, hN⟩
    have hNO : N = Subgroup.piCore πᶜ G := eq_piCore_of_normal_isHallPiSubgroup hN
    have hO : (Subgroup.piCore πᶜ G).IsHallPiSubgroup πᶜ := hNO ▸ hN
    rw [isPiNilpotent_iff]
    exact isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      by_contra hp_not
      exact hO.not_dvd_index hp hp_not ((Subgroup.piCore πᶜ G).index_eq_card ▸ hdvd)
  tfae_finish

/-- For a finite group $G$, $G$ is $\pi$-nilpotent if and only if $O_{\pi^c}(G)$ is a Hall
$\pi^c$-subgroup of $G$. -/
theorem isPiNilpotent_iff_isHallPiSubgroup_piCore :
    IsPiNilpotent π G ↔ (Subgroup.piCore πᶜ G).IsHallPiSubgroup πᶜ :=
  (isPiNilpotent_tfae (π := π) (G := G)).out 1 2

/-- For a finite group $G$, $G$ is $\pi$-nilpotent if and only if $G$ admits a normal Hall
$\pi^c$-subgroup. -/
theorem isPiNilpotent_iff_exists_normal_isHallPiSubgroup :
    IsPiNilpotent π G ↔ ∃ N : Subgroup G, N.Normal ∧ N.IsHallPiSubgroup πᶜ :=
  (isPiNilpotent_tfae (π := π) (G := G)).out 1 3

end IsPiNilpotentFinite

end Group

/-- Every finite nilpotent group is $\pi$-nilpotent for every set of primes $\pi$. -/
theorem IsNilpotent.isPiNilpotent (π : Set ℕ) {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] : Group.IsPiNilpotent π G :=
  Group.isPiNilpotent_iff_isHallPiSubgroup_piCore.mpr
    (Subgroup.isHallPiSubgroup_piCore_of_isNilpotent πᶜ G)

/-! ### 3. Coprime automorphism chain stabilization -/

section CoprimeStabilization

private lemma natCard_quotient_add_lt {A : Type*} [AddGroup A] [Finite A]
    (N : AddSubgroup A) (hN : N ≠ ⊥) :
    Nat.card (A ⧸ N) < Nat.card A := by
  have hmul : Nat.card A = Nat.card (A ⧸ N) * Nat.card N :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
  have h1 : 1 < Nat.card N := by
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hne : Nat.card N ≠ 1 := by
      intro hcard1
      rw [Nat.card_eq_one_iff_unique] at hcard1
      obtain ⟨hsub, _⟩ := hcard1
      apply hN
      rw [eq_bot_iff]
      intro x hx
      exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0))
    omega
  rw [hmul]
  exact lt_mul_of_one_lt_right Nat.card_pos h1

private def addAutMapSubgroup {A : Type*} [AddGroup A] (φ : AddAut A) (N : AddSubgroup A)
    (hN : ∀ x ∈ N, φ x ∈ N) (hNinv : ∀ x ∈ N, φ.symm x ∈ N) : AddAut N where
  toFun x := ⟨φ x, hN x x.property⟩
  invFun x := ⟨φ.symm x, hNinv x x.property⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x)
  right_inv x := Subtype.ext (φ.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add φ (x : A) (y : A))

private lemma addAutMapSubgroup_nsmul {A : Type*} [AddGroup A] (φ : AddAut A) (N : AddSubgroup A)
    (hN : ∀ x ∈ N, φ x ∈ N) (hNinv : ∀ x ∈ N, φ.symm x ∈ N) (k : ℕ) (x : N) :
    ((k • addAutMapSubgroup φ N hN hNinv) x : A) = (k • φ) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul', succ_nsmul', AddAut.add_apply, AddAut.add_apply]
    change φ ((k • addAutMapSubgroup φ N hN hNinv) x : A) = φ ((k • φ) x)
    rw [ih]

private def addAutQuotient {A : Type*} [AddGroup A] (φ : AddAut A) (N : AddSubgroup A)
    [N.Normal] (hN : ∀ x ∈ N, φ x ∈ N) (hNinv : ∀ x ∈ N, φ.symm x ∈ N) :
    AddAut (A ⧸ N) where
  toFun := QuotientAddGroup.map N N φ.toAddMonoidHom hN
  invFun := QuotientAddGroup.map N N φ.symm.toAddMonoidHom hNinv
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk (φ.symm (φ x)) = QuotientAddGroup.mk x
      rw [φ.symm_apply_apply]
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk (φ (φ.symm x)) = QuotientAddGroup.mk x
      rw [φ.apply_symm_apply]
  map_add' q₁ q₂ := map_add (QuotientAddGroup.map N N φ.toAddMonoidHom hN) q₁ q₂

private lemma addAutQuotient_mk {A : Type*} [AddGroup A] (φ : AddAut A) (N : AddSubgroup A)
    [N.Normal] (hN : ∀ x ∈ N, φ x ∈ N) (hNinv : ∀ x ∈ N, φ.symm x ∈ N) (x : A) :
    addAutQuotient φ N hN hNinv (QuotientAddGroup.mk x) = QuotientAddGroup.mk (φ x) :=
  rfl

private lemma addAutQuotient_nsmul_mk {A : Type*} [AddGroup A] (φ : AddAut A) (N : AddSubgroup A)
    [N.Normal] (hN : ∀ x ∈ N, φ x ∈ N) (hNinv : ∀ x ∈ N, φ.symm x ∈ N) (k : ℕ) (x : A) :
    (k • addAutQuotient φ N hN hNinv) (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ((k • φ) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul', succ_nsmul', AddAut.add_apply, AddAut.add_apply, ih, addAutQuotient_mk]

private lemma addAut_nsmul_apply_of_add {A : Type*} [AddGroup A] (φ : AddAut A)
    (x z : A) (hφx : φ x = x + z) (hφz : φ z = z) (k : ℕ) :
    (k • φ) x = x + k • z := by
  induction k with
  | zero =>
    change (0 : AddAut A) x = x + 0 • z
    simp
  | succ k ih =>
    rw [succ_nsmul', AddAut.add_apply, ih, map_add, hφx, map_nsmul, hφz, succ_nsmul', add_assoc]

private lemma addAut_eq_zero_of_stabilizes_one_step {A : Type*} [AddGroup A]
    (φ : AddAut A) {m : ℕ} (hpow : m • φ = 0) (hcop : m.Coprime (Nat.card A))
    {N : AddSubgroup A} (hN_fix : ∀ z ∈ N, φ z = z) (h_step : ∀ x : A, -x + φ x ∈ N) :
    φ = 0 := by
  ext x
  set z : A := -x + φ x
  have hzN : z ∈ N := h_step x
  have hφz : φ z = z := hN_fix z hzN
  have hφx : φ x = x + z := (add_neg_cancel_left x (φ x)).symm
  have hpow_m : (m • φ) x = x + m • z := addAut_nsmul_apply_of_add φ x z hφx hφz m
  rw [hpow, AddAut.zero_apply] at hpow_m
  have hmz : m • z = 0 := add_left_cancel (by rw [add_zero]; exact hpow_m.symm)
  have hdvd_m : addOrderOf z ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hmz
  have hdvd_card : addOrderOf z ∣ Nat.card A := addOrderOf_dvd_natCard z
  have hord1 : addOrderOf z = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hdvd_m hdvd_card
  have hz0 : z = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hord1
  rw [hz0, add_zero] at hφx
  exact hφx

/-- **Coprime Automorphism Chain Stabilization** (additive `AddAut P` form): if an automorphism
$\varphi$ of a finite group $P$ (written additively) satisfies $m \cdot \varphi = 0$ with
$\gcd(m, |P|) = 1$ and stabilizes a normal chain $P = P_0 \ge P_1 \ge \dots \ge P_n = \{0\}$ in the
sense that $-x + \varphi(x) \in P_{i+1}$ for all $x \in P_i$, then $\varphi = 0$
($\mathrm{id}_P$). -/
theorem AddAut.eq_zero_of_stabilizes_normal_chain_of_coprime {P : Type*} [AddGroup P] [Finite P]
    (φ : AddAut P) {m : ℕ} (hpow : m • φ = 0) (hcop : m.Coprime (Nat.card P))
    (chain : ℕ → AddSubgroup P) (n : ℕ)
    (h0 : chain 0 = ⊤) (hn : chain n = ⊥)
    (hnorm : ∀ i, (chain i).Normal)
    (hanti : ∀ i < n, chain (i + 1) ≤ chain i)
    (hstab : ∀ i < n, ∀ x ∈ chain i, -x + φ x ∈ chain (i + 1)) :
    φ = 0 := by
  induction n generalizing P with
  | zero =>
    have htop_bot : (⊤ : AddSubgroup P) = ⊥ := h0.symm.trans hn
    ext x
    have hx_bot : x ∈ (⊥ : AddSubgroup P) := htop_bot ▸ AddSubgroup.mem_top x
    have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx_bot
    subst hx0
    simp
  | succ n ih =>
    let N : AddSubgroup P := chain n
    have hN_norm : N.Normal := hnorm n
    have hN_fix : ∀ y ∈ N, φ y = y := by
      intro y hy
      have hdiff : -y + φ y ∈ chain (n + 1) := hstab n (Nat.lt_succ_self n) y hy
      rw [hn, AddSubgroup.mem_bot] at hdiff
      have hsum : y + (-y + φ y) = φ y := add_neg_cancel_left y (φ y)
      rw [hdiff, add_zero] at hsum
      exact hsum.symm
    have hchain_inv : ∀ i ≤ n, ∀ x ∈ chain i, φ x ∈ chain i := by
      intro i hi
      induction i with
      | zero =>
        intro x _
        rw [h0]
        exact AddSubgroup.mem_top _
      | succ k _ =>
        intro x hx
        have hk_lt : k < n + 1 := Nat.lt_trans hi (Nat.lt_succ_self n)
        have hdiff : -x + φ x ∈ chain (k + 1) := hstab k hk_lt x
          (hanti k (Nat.lt_trans hi (Nat.lt_succ_self n)) hx)
        have hsum : x + (-x + φ x) ∈ chain (k + 1) := (chain (k + 1)).add_mem hx hdiff
        simpa [add_neg_cancel_left] using hsum
    have hN_map : ∀ x ∈ N, φ x ∈ N := hchain_inv n le_rfl
    have hN_inv : ∀ x ∈ N, φ.symm x ∈ N := by
      intro x hx
      have hfix : φ x = x := hN_fix x hx
      have hsymm : φ.symm x = x := by
        apply φ.injective
        rw [φ.apply_symm_apply, hfix]
      rwa [hsymm]
    let φbar : AddAut (P ⧸ N) := addAutQuotient φ N hN_map hN_inv
    have hφbar_pow : m • φbar = 0 := by
      ext q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change (m • addAutQuotient φ N hN_map hN_inv) (QuotientAddGroup.mk x) =
          QuotientAddGroup.mk x
        rw [addAutQuotient_nsmul_mk, hpow, AddAut.zero_apply]
    have hcop_bar : m.Coprime (Nat.card (P ⧸ N)) :=
      hcop.coprime_dvd_right (AddSubgroup.card_quotient_dvd_card N)
    let qchain : ℕ → AddSubgroup (P ⧸ N) := fun i ↦
      (chain i).map (QuotientAddGroup.mk' N)
    have hq0 : qchain 0 = ⊤ := by
      simp [qchain, h0, AddSubgroup.map_top, QuotientAddGroup.range_mk']
    have hqn : qchain n = ⊥ := by
      simp [qchain, N, QuotientAddGroup.map_mk'_self]
    have hqnorm : ∀ i, (qchain i).Normal := fun i ↦
      (hnorm i).map (QuotientAddGroup.mk' N) (QuotientAddGroup.mk'_surjective N)
    have hqanti : ∀ i < n, qchain (i + 1) ≤ qchain i := fun i hi ↦
      AddSubgroup.map_mono (hanti i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hqstab : ∀ i < n, ∀ q ∈ qchain i, -q + φbar q ∈ qchain (i + 1) := by
      rintro i hi _ ⟨x, hx, rfl⟩
      have hmem : -x + φ x ∈ chain (i + 1) :=
        hstab i (Nat.lt_trans hi (Nat.lt_succ_self n)) x hx
      refine ⟨-x + φ x, hmem, ?_⟩
      change QuotientAddGroup.mk (-x + φ x) =
        -QuotientAddGroup.mk x + addAutQuotient φ N hN_map hN_inv (QuotientAddGroup.mk x)
      rw [addAutQuotient_mk]
      rfl
    have hφbar_zero : φbar = 0 :=
      ih φbar hφbar_pow hcop_bar qchain hq0 hqn hqnorm hqanti hqstab
    refine addAut_eq_zero_of_stabilizes_one_step φ hpow hcop hN_fix fun x ↦ ?_
    have hqx : φbar (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
      rw [hφbar_zero, AddAut.zero_apply]
    change QuotientAddGroup.mk (φ x) = QuotientAddGroup.mk x at hqx
    have hsub : -x + φ x ∈ N := (QuotientAddGroup.eq_iff_sub_mem.mp hqx) |> fun h ↦ by
      rw [sub_eq_add_neg] at h
      exact hN_norm.mem_comm h
    exact hsub

/-- **Coprime Automorphism Chain Stabilization** (`Multiplicative (AddAut P)` form): if
$\varphi \in \mathrm{Aut}(P)$ (`Multiplicative (AddAut P)`) satisfies $\varphi^m = 1$ with
$\gcd(m, |P|) = 1$ and stabilizes a normal chain $P = P_0 \ge P_1 \ge \dots \ge P_n = \{0\}$ via
$-x + \varphi(x) \in P_{i+1}$ for all $x \in P_i$, then $\varphi = 1$. -/
theorem AddAut.eq_one_of_stabilizes_normal_chain_of_coprime {P : Type*} [AddGroup P] [Finite P]
    (φ : Multiplicative (AddAut P)) {m : ℕ} (hpow : φ ^ m = 1)
    (hcop : m.Coprime (Nat.card P)) (chain : ℕ → AddSubgroup P) (n : ℕ)
    (h0 : chain 0 = ⊤) (hn : chain n = ⊥)
    (hnorm : ∀ i, (chain i).Normal)
    (hanti : ∀ i < n, chain (i + 1) ≤ chain i)
    (hstab : ∀ i < n, ∀ x ∈ chain i, -x + φ.toAdd x ∈ chain (i + 1)) :
    φ = 1 :=
  Multiplicative.toAdd.injective
    (AddAut.eq_zero_of_stabilizes_normal_chain_of_coprime φ.toAdd
      (congrArg Multiplicative.toAdd hpow) hcop chain n h0 hn hnorm hanti hstab)

private lemma coprime_orderOf_of_isPiGroup_compl {π : Set ℕ} {Q P : Type*}
    [Group Q] (hQ : IsPiGroup πᶜ Q) [AddGroup P] [Finite P]
    (hP : IsPiGroup π (Multiplicative P)) (q : Q) :
    (orderOf q).Coprime (Nat.card P) := by
  obtain ⟨_, hq_mem⟩ := hQ q
  by_contra hncop
  obtain ⟨p, hp, hdvd_m, hdvd_P⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hp_compl : p ∈ πᶜ := hq_mem p hp hdvd_m
  have hcard_eq : Nat.card (Multiplicative P) = Nat.card P := rfl
  exact hp_compl ((isPiGroup_iff_prime_dvd_card.mp hP) p hp (hcard_eq ▸ hdvd_P))

/-- **Coprime $\pi^c$-Group Action Chain Stabilization** (elementwise form): if a $\pi^c$-group $Q$
acts by automorphisms on a finite $\pi$-group $P$ (written additively) and stabilizes a normal chain
$P = P_0 \ge P_1 \ge \dots \ge P_n = \{0\}$ (meaning $-x + q \cdot x \in P_{i+1}$ for all
$x \in P_i$ and $q \in Q$), then $Q$ acts trivially on $P$. -/
theorem eq_one_of_isPiGroup_compl_stabilizes_chain {π : Set ℕ} {Q P : Type*}
    [Group Q] (hQ : IsPiGroup πᶜ Q) [AddGroup P] [Finite P]
    (hP : IsPiGroup π (Multiplicative P))
    (α : Q →* Multiplicative (AddAut P))
    (chain : ℕ → AddSubgroup P) (n : ℕ)
    (h0 : chain 0 = ⊤) (hn : chain n = ⊥)
    (hnorm : ∀ i, (chain i).Normal)
    (hanti : ∀ i < n, chain (i + 1) ≤ chain i)
    (hstab : ∀ q : Q, ∀ i < n, ∀ x ∈ chain i, -x + (α q).toAdd x ∈ chain (i + 1)) :
    ∀ q : Q, ∀ x : P, (α q).toAdd x = x := by
  intro q x
  have hpow : α q ^ orderOf q = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hone : α q = 1 :=
    AddAut.eq_one_of_stabilizes_normal_chain_of_coprime (α q) hpow
      (coprime_orderOf_of_isPiGroup_compl hQ hP q) chain n h0 hn hnorm hanti (hstab q)
  rw [hone]
  rfl

/-- **Coprime $\pi^c$-Group Action Chain Stabilization** (homomorphism form $\alpha = 1$). -/
theorem hom_eq_one_of_isPiGroup_compl_stabilizes_chain {π : Set ℕ} {Q P : Type*}
    [Group Q] (hQ : IsPiGroup πᶜ Q) [AddGroup P] [Finite P]
    (hP : IsPiGroup π (Multiplicative P))
    (α : Q →* Multiplicative (AddAut P))
    (chain : ℕ → AddSubgroup P) (n : ℕ)
    (h0 : chain 0 = ⊤) (hn : chain n = ⊥)
    (hnorm : ∀ i, (chain i).Normal)
    (hanti : ∀ i < n, chain (i + 1) ≤ chain i)
    (hstab : ∀ q : Q, ∀ i < n, ∀ x ∈ chain i, -x + (α q).toAdd x ∈ chain (i + 1)) :
    α = 1 := by
  ext q : 1
  apply Multiplicative.toAdd.injective
  ext x
  exact eq_one_of_isPiGroup_compl_stabilizes_chain hQ hP α chain n h0 hn hnorm hanti hstab q x

private lemma addAut_eq_zero_of_coprime_of_iterated_sub_eq_zero_of_comm
    {A : Type*} [AddGroup A] [Finite A] (hcomm : ∀ x y : A, x + y = y + x)
    (φ : AddAut A) {m : ℕ} (hpow : m • φ = 0) (hcop : m.Coprime (Nat.card A))
    {n : ℕ} (hn : ∀ x : A, (fun y ↦ -y + φ y)^[n] x = 0) :
    φ = 0 := by
  let f : A →+ A :=
    { toFun := fun y ↦ -y + φ y
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [map_add, neg_add_rev, hcomm (-y) (-x), add_assoc, ← add_assoc (-y) (φ x) (φ y),
          hcomm (-y) (φ x), add_assoc (φ x) (-y) (φ y), ← add_assoc (-x) (φ x)] }
  have hf_iter_hom : ∀ i : ℕ, ∃ g : A →+ A, ⇑g = f^[i] := by
    intro i
    induction i with
    | zero => exact ⟨AddMonoidHom.id A, rfl⟩
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨f.comp g, by ext x; simp [Function.iterate_succ_apply', hg]⟩
  let chainSub : ℕ → AddSubgroup A := fun i ↦
    { carrier := Set.range (f^[i])
      zero_mem' := by
        obtain ⟨g, hg⟩ := hf_iter_hom i
        exact ⟨0, by rw [← hg, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        obtain ⟨g, hg⟩ := hf_iter_hom i
        exact ⟨x + y, by rw [← hg, map_add]⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨g, hg⟩ := hf_iter_hom i
        exact ⟨-x, by rw [← hg, map_neg]⟩ }
  have h0 : chainSub 0 = ⊤ := by
    ext x
    simp [chainSub]
  have hn_bot : chainSub n = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact AddSubgroup.mem_bot.mpr (hn x)
  have hanti : ∀ i < n, chainSub (i + 1) ≤ chainSub i := by
    rintro i _ _ ⟨x, rfl⟩
    exact ⟨f x, (Function.iterate_succ_apply f i x).symm⟩
  have hstab : ∀ i < n, ∀ x ∈ chainSub i, -x + φ x ∈ chainSub (i + 1) := by
    rintro i _ _ ⟨x, rfl⟩
    exact ⟨x, Function.iterate_succ_apply' f i x⟩
  exact AddAut.eq_zero_of_stabilizes_normal_chain_of_coprime φ hpow hcop chainSub n
    h0 hn_bot (fun i ↦ ⟨fun a ha b ↦ by
      rw [hcomm b a, add_assoc, add_neg_cancel, add_zero]
      exact ha⟩) hanti hstab

private lemma upperCentralSeries_toSubgroup_eq {P : Type*} [AddGroup P] (k : ℕ) :
    AddSubgroup.toSubgroup (AddSubgroup.upperCentralSeries P k) =
      Subgroup.upperCentralSeries (Multiplicative P) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    change x.toAdd ∈ AddSubgroup.upperCentralSeries P (k + 1) ↔
      x ∈ Subgroup.upperCentralSeries (Multiplicative P) (k + 1)
    rw [AddSubgroup.mem_upperCentralSeries_succ_iff, Subgroup.mem_upperCentralSeries_succ_iff]
    constructor
    · intro hx y
      have hy := hx y.toAdd
      rw [← ih]
      exact hy
    · intro hx y
      have hy := hx (Multiplicative.ofAdd y)
      rw [← ih] at hy
      exact hy

private lemma addGroup_isNilpotent_of_multiplicative {P : Type*} [AddGroup P]
    (hNil : Group.IsNilpotent (Multiplicative P)) : AddGroup.IsNilpotent P := by
  obtain ⟨n, hn⟩ := hNil
  refine ⟨n, ?_⟩
  ext x
  have hx : Multiplicative.ofAdd x ∈ Subgroup.upperCentralSeries (Multiplicative P) n :=
    hn ▸ Subgroup.mem_top _
  rw [← upperCentralSeries_toSubgroup_eq n] at hx
  simpa using hx

private lemma addCenter_ne_bot_of_nontrivial_of_isNilpotent {P : Type*} [AddGroup P] [Nontrivial P]
    (hNil : Group.IsNilpotent (Multiplicative P)) : AddSubgroup.center P ≠ ⊥ := by
  have : AddGroup.IsNilpotent P := addGroup_isNilpotent_of_multiplicative hNil
  exact AddGroup.IsNilpotent.center_ne_bot P

private lemma isNilpotent_multiplicative_quotient {P : Type*} [AddGroup P]
    (hNil : Group.IsNilpotent (Multiplicative P)) (Z : AddSubgroup P) [Z.Normal] :
    Group.IsNilpotent (Multiplicative (P ⧸ Z)) := by
  have : AddGroup.IsNilpotent P := addGroup_isNilpotent_of_multiplicative hNil
  have hQ : AddGroup.IsNilpotent (P ⧸ Z) := inferInstance
  obtain ⟨n, hn⟩ := hQ
  refine ⟨n, ?_⟩
  ext x
  have hx : x.toAdd ∈ AddSubgroup.upperCentralSeries (P ⧸ Z) n := hn ▸ AddSubgroup.mem_top _
  have hx' : x ∈ AddSubgroup.toSubgroup (AddSubgroup.upperCentralSeries (P ⧸ Z) n) := hx
  rw [upperCentralSeries_toSubgroup_eq n] at hx'
  simpa using hx'

/-- **Nilpotent-Action Coprime Stabilization** (additive `AddAut P` form): if $P$ is a finite
nilpotent group (written additively), $\varphi \in \mathrm{Aut}(P)$ satisfies $m \cdot \varphi = 0$
with $\gcd(m, |P|) = 1$, and the iterated commutator map $x \mapsto -x + \varphi(x)$ vanishes for
some iterate $n$, then $\varphi = 0$ ($\mathrm{id}_P$). -/
theorem AddAut.eq_zero_of_coprime_of_iterated_sub_eq_zero {P : Type*} [AddGroup P] [Finite P]
    (hNil : Group.IsNilpotent (Multiplicative P))
    (φ : AddAut P) {m : ℕ} (hpow : m • φ = 0) (hcop : m.Coprime (Nat.card P))
    (hiter : ∃ n : ℕ, ∀ x : P, (fun y ↦ -y + φ y)^[n] x = 0) :
    φ = 0 := by
  obtain ⟨n, hn⟩ := hiter
  suffices h : ∀ (N : ℕ) (Q : Type _) [AddGroup Q] [Finite Q],
      Nat.card Q = N → Group.IsNilpotent (Multiplicative Q) →
      ∀ (ψ : AddAut Q), m • ψ = 0 → m.Coprime (Nat.card Q) →
      (∀ x : Q, (fun y ↦ -y + ψ y)^[n] x = 0) → ψ = 0 from
    h (Nat.card P) P rfl hNil φ hpow hcop hn
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Q _ _ hcard hQNil ψ hψpow hψcop hψiter
    by_cases hnt : Nontrivial Q
    · let Z : AddSubgroup Q := AddSubgroup.center Q
      have hZ_ne : Z ≠ ⊥ := addCenter_ne_bot_of_nontrivial_of_isNilpotent hQNil
      have hZ_norm : Z.Normal := AddSubgroup.instNormalCenter
      have hZ_map : ∀ z ∈ Z, ψ z ∈ Z := by
        intro z hz
        rw [AddSubgroup.mem_center_iff] at hz ⊢
        intro y
        apply ψ.symm.injective
        rw [map_add, map_add, ψ.symm_apply_apply]
        exact hz (ψ.symm y)
      have hZ_inv : ∀ z ∈ Z, ψ.symm z ∈ Z := by
        intro z hz
        rw [AddSubgroup.mem_center_iff] at hz ⊢
        intro y
        apply ψ.injective
        rw [map_add, map_add, ψ.apply_symm_apply]
        exact hz (ψ y)
      let ψZ : AddAut Z := addAutMapSubgroup ψ Z hZ_map hZ_inv
      have hψZ_pow : m • ψZ = 0 := by
        ext z
        change ((m • addAutMapSubgroup ψ Z hZ_map hZ_inv) z : Q) = z
        rw [addAutMapSubgroup_nsmul, hψpow, AddAut.zero_apply]
      have hψZ_cop : m.Coprime (Nat.card Z) :=
        hψcop.coprime_dvd_right (AddSubgroup.card_addSubgroup_dvd_card Z)
      have hψZ_iter : ∀ z : Z, (fun y ↦ -y + ψZ y)^[n] z = 0 := by
        intro z
        have hstep : ∀ (k : ℕ) (w : Z),
            ((fun y ↦ -y + ψZ y)^[k] w : Q) = (fun y ↦ -y + ψ y)^[k] (w : Q) := by
          intro k w
          induction k generalizing w with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ihk]
            rfl
        ext
        rw [hstep n z, hψiter z]
        rfl
      have hZ_comm : ∀ a b : Z, a + b = b + a := fun a b ↦ by
        ext
        rw [AddSubgroup.coe_add, AddSubgroup.coe_add]
        exact AddSubgroup.mem_center_iff.mp b.property a
      have hψZ_zero : ψZ = 0 :=
        addAut_eq_zero_of_coprime_of_iterated_sub_eq_zero_of_comm hZ_comm
          ψZ hψZ_pow hψZ_cop hψZ_iter
      have hZ_fix : ∀ z ∈ Z, ψ z = z := by
        intro z hz
        have h1 : ψZ ⟨z, hz⟩ = ⟨z, hz⟩ := by rw [hψZ_zero, AddAut.zero_apply]
        exact congrArg Subtype.val h1
      let ψbar : AddAut (Q ⧸ Z) := addAutQuotient ψ Z hZ_map hZ_inv
      have hψbar_pow : m • ψbar = 0 := by
        ext q
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          change (m • addAutQuotient ψ Z hZ_map hZ_inv) (QuotientAddGroup.mk x) =
            QuotientAddGroup.mk x
          rw [addAutQuotient_nsmul_mk, hψpow, AddAut.zero_apply]
      have hψbar_cop : m.Coprime (Nat.card (Q ⧸ Z)) :=
        hψcop.coprime_dvd_right (AddSubgroup.card_quotient_dvd_card Z)
      have hψbar_iter : ∀ q : Q ⧸ Z, (fun y ↦ -y + ψbar y)^[n] q = 0 := by
        intro q
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          have hstep : ∀ (k : ℕ) (w : Q),
              (fun y ↦ -y + ψbar y)^[k] (QuotientAddGroup.mk w) =
                QuotientAddGroup.mk ((fun y ↦ -y + ψ y)^[k] w) := by
            intro k w
            induction k generalizing w with
            | zero => rfl
            | succ k ihk =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              have h1 : -QuotientAddGroup.mk w + ψbar (QuotientAddGroup.mk w) =
                  QuotientAddGroup.mk (-w + ψ w) := by
                change -QuotientAddGroup.mk w +
                  addAutQuotient ψ Z hZ_map hZ_inv (QuotientAddGroup.mk w) =
                  QuotientAddGroup.mk (-w + ψ w)
                rw [addAutQuotient_mk]
                rfl
              rw [h1, ihk]
          rw [hstep n x, hψiter x]
          rfl
      have hcard_lt : Nat.card (Q ⧸ Z) < N :=
        hcard ▸ natCard_quotient_add_lt Z hZ_ne
      have hψbar_zero : ψbar = 0 :=
        ih (Nat.card (Q ⧸ Z)) hcard_lt (Q ⧸ Z) rfl
          (isNilpotent_multiplicative_quotient hQNil Z) ψbar hψbar_pow hψbar_cop hψbar_iter
      refine addAut_eq_zero_of_stabilizes_one_step ψ hψpow hψcop hZ_fix fun x ↦ ?_
      have hqx : ψbar (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
        rw [hψbar_zero, AddAut.zero_apply]
      change QuotientAddGroup.mk (ψ x) = QuotientAddGroup.mk x at hqx
      have hsub : -x + ψ x ∈ Z := (QuotientAddGroup.eq_iff_sub_mem.mp hqx) |> fun h ↦ by
        rw [sub_eq_add_neg] at h
        exact hZ_norm.mem_comm h
      exact hsub
    · rw [not_nontrivial_iff_subsingleton] at hnt
      ext x
      exact Subsingleton.elim _ _

/-- **Nilpotent-Action Coprime Stabilization** (`Multiplicative (AddAut P)` form): if $P$ is a
finite nilpotent group (written additively), $\varphi \in \mathrm{Aut}(P)$
(`Multiplicative (AddAut P)`) satisfies $\varphi^m = 1$ with $\gcd(m, |P|) = 1$, and the iterated
commutator map $x \mapsto -x + \varphi(x)$ vanishes for some iterate $n$, then $\varphi = 1$. -/
theorem AddAut.eq_one_of_coprime_of_iterated_sub_eq_zero {P : Type*} [AddGroup P] [Finite P]
    (hNil : Group.IsNilpotent (Multiplicative P))
    (φ : Multiplicative (AddAut P)) {m : ℕ} (hpow : φ ^ m = 1) (hcop : m.Coprime (Nat.card P))
    (hiter : ∃ n : ℕ, ∀ x : P, (fun y ↦ -y + φ.toAdd y)^[n] x = 0) :
    φ = 1 :=
  Multiplicative.toAdd.injective
    (AddAut.eq_zero_of_coprime_of_iterated_sub_eq_zero hNil φ.toAdd
      (congrArg Multiplicative.toAdd hpow) hcop hiter)

/-- **Nilpotent-Action Coprime $\pi^c$-Group Stabilization** (elementwise form): if a $\pi^c$-group
$Q$ acts by automorphisms on a finite nilpotent $\pi$-group $P$ (written additively) such that for
each $q \in Q$ the iterated commutator map $x \mapsto -x + q \cdot x$ vanishes after finitely many
steps, then $Q$ acts trivially on $P$. -/
theorem eq_one_of_isPiGroup_compl_iterated_sub_eq_zero {π : Set ℕ} {Q P : Type*}
    [Group Q] (hQ : IsPiGroup πᶜ Q) [AddGroup P] [Finite P]
    (hP : IsPiGroup π (Multiplicative P)) (hNil : Group.IsNilpotent (Multiplicative P))
    (α : Q →* Multiplicative (AddAut P))
    (hiter : ∀ q : Q, ∃ n : ℕ, ∀ x : P, (fun y ↦ -y + (α q).toAdd y)^[n] x = 0) :
    ∀ q : Q, ∀ x : P, (α q).toAdd x = x := by
  intro q x
  have hpow : α q ^ orderOf q = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hone : α q = 1 :=
    AddAut.eq_one_of_coprime_of_iterated_sub_eq_zero hNil (α q) hpow
      (coprime_orderOf_of_isPiGroup_compl hQ hP q) (hiter q)
  rw [hone]
  rfl

/-- **Nilpotent-Action Coprime $\pi^c$-Group Stabilization** (homomorphism form $\alpha = 1$). -/
theorem hom_eq_one_of_isPiGroup_compl_iterated_sub_eq_zero {π : Set ℕ} {Q P : Type*}
    [Group Q] (hQ : IsPiGroup πᶜ Q) [AddGroup P] [Finite P]
    (hP : IsPiGroup π (Multiplicative P)) (hNil : Group.IsNilpotent (Multiplicative P))
    (α : Q →* Multiplicative (AddAut P))
    (hiter : ∀ q : Q, ∃ n : ℕ, ∀ x : P, (fun y ↦ -y + (α q).toAdd y)^[n] x = 0) :
    α = 1 := by
  ext q : 1
  apply Multiplicative.toAdd.injective
  ext x
  exact eq_one_of_isPiGroup_compl_iterated_sub_eq_zero hQ hP hNil α hiter q x

end CoprimeStabilization

/-! ### 4. Domain-authentic `[Nontrivial]` separation witnesses -/

section Witnesses

/-- Positive witness: $\mathrm{Sym}(3)$ is nontrivial and $\{2\}$-nilpotent, since
$A_3 \trianglelefteq \mathrm{Sym}(3)$ is a normal Hall $\{2\}^c$-subgroup. -/
theorem Group.isPiNilpotent_two_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Group.IsPiNilpotent ({2} : Set ℕ) (Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩,
    Group.isPiNilpotent_singleton_iff_isPNilpotent.mpr
      Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three.2.1⟩

/-- Positive witness: $\mathrm{Sym}(3)$ is nontrivial and satisfies `SatisfiesPiSylow π` for
every set of primes $\pi$ (since $\mathrm{Sym}(3)$ is solvable). -/
theorem Group.satisfiesPiSylow_perm_fin_three (π : Set ℕ) :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Group.SatisfiesPiSylow π (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, Group.IsSolvable.satisfiesPiSylow π⟩

/-- Negative witness for `IsPiNilpotent`: $\mathrm{Sym}(3)$ is nontrivial and satisfies
`SatisfiesPiSylow {3}`, yet is **not** $\{3\}$-nilpotent (since $O_{\{3\}^c}(\mathrm{Sym}(3)) \le
O_{\{2\}}(\mathrm{Sym}(3)) = \bot$ while $|\mathrm{Sym}(3)| = 6$ is divisible by $2$). -/
theorem Group.not_isPiNilpotent_three_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Group.SatisfiesPiSylow ({3} : Set ℕ) (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsPiNilpotent ({3} : Set ℕ) (Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, Group.satisfiesPiSylow_singleton 3, fun h3 ↦ ?_⟩
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hO3_le_O2 :
      Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) ≤
        Subgroup.piCore ({2} : Set ℕ) (Equiv.Perm (Fin 3)) := by
    refine Subgroup.le_piCore_of_isPiGroup (isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_)
    have hp3 : p ∈ ({3}ᶜ : Set ℕ) :=
      (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore _ _)) p hp hdvd
    have hdvd6 : p ∣ 6 :=
      hcardS3 ▸ hdvd.trans (Subgroup.card_subgroup_dvd_card _)
    have hp2 : ∀ q ≤ 6, Nat.Prime q → q ∣ 6 → q ≠ 3 → q = 2 := by decide
    exact Set.mem_singleton_iff.mpr
      (hp2 p (Nat.le_of_dvd (by decide) hdvd6) hp hdvd6 hp3)
  have hO3_bot : Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) = ⊥ :=
    le_bot_iff.mp (hO3_le_O2.trans Subgroup.piCore_two_perm_fin_three_eq_bot.le)
  have hHall := Group.isPiNilpotent_iff_isHallPiSubgroup_piCore.mp h3
  rw [hO3_bot] at hHall
  exact hHall.not_dvd_index Nat.prime_two (by decide)
    (by rw [Subgroup.index_bot, hcardS3]; decide)

/-- Negative witness for `SatisfiesPiSylow`: $A_5$ is nontrivial, yet fails
`SatisfiesPiSylow {3, 5}` since $A_5$ admits no Hall $\{3, 5\}$-subgroup. -/
theorem Group.not_satisfiesPiSylow_three_five_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ Group.SatisfiesPiSylow ({3, 5} : Set ℕ) (alternatingGroup (Fin 5)) := by
  have hnt : Nontrivial (alternatingGroup (Fin 5)) := by
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    infer_instance
  exact ⟨hnt, fun h ↦
    not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five h.exists_isHallPiSubgroup⟩

end Witnesses

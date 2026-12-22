module

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Trivial-Intersection Subgroups and Frobenius Complement Structure

This module develops the general theory of trivial-intersection (TI) subgroups in arbitrary groups
and structural results for Frobenius complements, Frobenius kernels, and semidirect overgroup
correspondences in finite groups.

Whereas `TauCeti.IsTISubgroup H` formalizes *malnormality* (`H ⊓ g H g⁻¹ = ⊥` for every `g ∉ H`),
the standard group-theoretic notion of a **trivial-intersection subgroup**
(`Subgroup.IsTrivialIntersection H`) requires `H ⊓ g H g⁻¹ = ⊥ ∨ H ⊓ g H g⁻¹ = H` for every
`g : G` — equivalently, `H ⊓ g H g⁻¹ = ⊥` for every `g ∉ N_G(H)`. Every normal subgroup is a
TI-subgroup, every malnormal subgroup is a TI-subgroup, and for self-normalizing subgroups the two
notions coincide.

## Main declarations

- **Trivial-intersection subgroups**:
  - `Subgroup.IsTrivialIntersection`, `Subgroup.isTrivialIntersection_def`,
    `Subgroup.isTrivialIntersection_iff`,
    `Subgroup.isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer`,
    `Subgroup.isTrivialIntersection_iff_eq_one_of_notMem_normalizer`,
    `Subgroup.isTrivialIntersection_iff_disjoint_or_conj_smul_eq`,
    `Subgroup.isTrivialIntersection_tfae`: unconditional four-way characterization of
    trivial-intersection subgroups.
  - `Subgroup.isTrivialIntersection_of_normal`, `Subgroup.isTrivialIntersection_bot`,
    `Subgroup.isTrivialIntersection_top`,
    `Subgroup.IsTrivialIntersection.of_tauCeti_isTISubgroup`,
    `Subgroup.isTrivialIntersection_iff_isTISubgroup_of_normalizer_eq_self`,
    `IsCoatom.isTrivialIntersection_iff_normal_or_isFrobeniusComplement`,
    `Subgroup.IsTrivialIntersection.normal_of_nontrivial_normal_le`,
    `MulEquiv.isTrivialIntersection_map_iff`, `Subgroup.IsTrivialIntersection.subgroupOf`,
    `Subgroup.IsTrivialIntersection.conj_smul`: closure, maximal TI-subgroup dichotomy,
    normal-intersection criterion, and transport.
- **Frobenius complement Sylow structure and kernel structure**:
  - `TauCeti.IsFrobeniusComplement.isCyclic_sylow_of_odd`,
    `TauCeti.IsFrobeniusComplement.isCyclic_or_quaternion_sylow_two`,
    `TauCeti.IsFrobeniusComplement.isZGroup_of_odd_card`,
    `TauCeti.IsFrobeniusComplement.isZGroup_subgroup_of_odd_card`: Sylow structure of finite
    Frobenius complements (odd-prime Sylow subgroups are cyclic, Sylow $2$-subgroups are cyclic or
    generalized quaternion, odd-order complements and odd-order subgroups are Z-groups).
  - `TauCeti.IsFrobeniusComplement.isMulCommutative_frobeniusKernelSubgroup_of_even_card`,
    `TauCeti.IsFrobeniusComplement.odd_card_frobeniusKernelSubgroup_of_even_card`: even-order
    Frobenius complements have abelian odd-order Frobenius kernels.
  - `PaperLib.Subgroup.IsMinimalNormal.exists_prime_isElemAbelian_of_isMulCommutative`,
    `TauCeti.IsFrobeniusComplement.isMinimalNormal_frobeniusKernelSubgroup_of_isCoatom`,
    and `exists_prime_isElemAbelian_frobeniusKernelSubgroup_of_isCoatom_of_even_card` (in
    `TauCeti.IsFrobeniusComplement`): minimal normality and elementary abelian structure of
    Frobenius kernels for maximal complements.
- **Semidirect overgroup correspondence and Frobenius prime-order $N/C$ bound**:
  - `Subgroup.IsComplement'.sup_inf_right_eq`, `Subgroup.IsComplement'.isLocalComplement_sup`,
    `Subgroup.IsComplement'.isComplement'_subgroupOf_sup`,
    `Subgroup.IsComplement'.card_sup_eq_mul`, `Subgroup.IsComplement'.isCoatom_sup_iff`,
    `Subgroup.IsComplement'.normal_sup_iff`: lattice, cardinality, maximality, and normality
    correspondence for subgroups containing a complemented normal subgroup.
  - `TauCeti.IsTISubgroup.conjNormalHom_injective_of_subset_frobeniusKernel`,
    `TauCeti.IsTISubgroup.isCyclic_and_card_dvd_sub_one_of_prime_card_normal`: faithful conjugation
    action and cyclicity / $(p - 1)$-divisibility bound for complement subgroups normalizing a
    prime-order subgroup of the Frobenius kernel.
- **Concrete `[Nontrivial]` witnesses**:
  - `Subgroup.isTrivialIntersection_alternatingGroup_fin_three`,
    `Subgroup.not_isTISubgroup_alternatingGroup_fin_three`,
    `Subgroup.isTrivialIntersection_zpowers_swap_fin_three`,
    `Subgroup.isFrobeniusComplement_zpowers_swap_fin_three`,
    `Subgroup.not_isTrivialIntersection_stabilizer_perm_fin_four`.

## References

* Jiangtao Shi, Fanghua Li, *On a finite group in which every non-supersolvable maximal subgroup
  is a TI-subgroup*, arXiv:2610.17537 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IsMulCommutative Pointwise

/-! ### 1. Trivial-Intersection Subgroups -/

section TrivialIntersection

variable {G G' : Type*} [Group G] [Group G']

namespace Subgroup

/-- A subgroup $H \le G$ is a **trivial-intersection subgroup** (TI-subgroup) if for every
$g \in G$, the intersection $H \cap g H g^{-1}$ is either trivial ($\bot$) or all of $H$.
Unlike malnormality (`TauCeti.IsTISubgroup`), every normal subgroup is a TI-subgroup. -/
def IsTrivialIntersection (H : Subgroup G) : Prop :=
  ∀ g : G, H ⊓ MulAut.conj g • H = ⊥ ∨ H ⊓ MulAut.conj g • H = H

/-- Definitional expansion of `Subgroup.IsTrivialIntersection`. -/
theorem isTrivialIntersection_def (H : Subgroup G) :
    H.IsTrivialIntersection =
      (∀ g : G, H ⊓ MulAut.conj g • H = ⊥ ∨ H ⊓ MulAut.conj g • H = H) :=
  rfl

/-- Characterization unfolding `Subgroup.IsTrivialIntersection`. -/
@[simp, grind =]
theorem isTrivialIntersection_iff {H : Subgroup G} :
    H.IsTrivialIntersection ↔ ∀ g : G, H ⊓ MulAut.conj g • H = ⊥ ∨ H ⊓ MulAut.conj g • H = H :=
  Iff.rfl

private lemma mem_conj_smul_iff {H : Subgroup G} {g y : G} :
    y ∈ MulAut.conj g • H ↔ g⁻¹ * y * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simp [MulAut.smul_def]

private lemma mem_normalizer_iff_conj_smul_eq {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ MulAut.conj g • H = H := by
  constructor
  · intro hg
    have hg_inv : g⁻¹ ∈ normalizer (H : Set G) := (normalizer (H : Set G)).inv_mem hg
    ext y; rw [mem_conj_smul_iff]
    simpa using (Subgroup.mem_normalizer_iff.mp hg_inv y).symm
  · intro hg
    refine Subgroup.mem_normalizer_iff.mpr fun y ↦ ?_
    have h1 : g * y * g⁻¹ ∈ MulAut.conj g • H ↔ g * y * g⁻¹ ∈ H := by rw [hg]
    rw [mem_conj_smul_iff] at h1
    have hrw : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    rwa [hrw] at h1

private lemma conj_smul_le_of_le_conj_smul {H : Subgroup G} {g : G}
    (hle : H ≤ MulAut.conj g • H) : MulAut.conj g⁻¹ • H ≤ H := fun y hy ↦ by
  rw [mem_conj_smul_iff, inv_inv] at hy
  have hmem := hle hy
  rw [mem_conj_smul_iff] at hmem
  simpa [mul_assoc] using hmem

/-- A subgroup $H \le G$ is a TI-subgroup if and only if $H \cap g H g^{-1} = \bot$ for every
$g \notin N_G(H)$. This equivalence holds unconditionally in arbitrary groups. -/
theorem isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer {H : Subgroup G} :
    H.IsTrivialIntersection ↔
      ∀ g : G, g ∉ normalizer (H : Set G) → H ⊓ MulAut.conj g • H = ⊥ := by
  constructor
  · intro hH g hg
    by_cases hbot : H = ⊥
    · simp [hbot]
    · rcases hH g with hinf | hinf
      · exact hinf
      · exfalso
        have hinv_le : MulAut.conj g⁻¹ • H ≤ H := conj_smul_le_of_le_conj_smul (inf_eq_left.mp hinf)
        have hinv_ne : MulAut.conj g⁻¹ • H ≠ ⊥ := fun h0 ↦ by
          obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
          have hmem : g⁻¹ * x * g ∈ MulAut.conj g⁻¹ • H := by
            rw [mem_conj_smul_iff, inv_inv]; simpa [mul_assoc] using hx
          have hc1 : g⁻¹ * x * (g⁻¹)⁻¹ = 1 := by simpa using Subgroup.mem_bot.mp (h0 ▸ hmem)
          exact hx1 (Subtype.ext (conj_eq_one_iff.mp hc1))
        have hinf_inv : H ⊓ MulAut.conj g⁻¹ • H = MulAut.conj g⁻¹ • H := inf_eq_right.mpr hinv_le
        rcases hH g⁻¹ with h1 | h2
        · exact hinv_ne (hinf_inv.symm.trans h1)
        · have hginv : g⁻¹ ∈ normalizer (H : Set G) :=
            mem_normalizer_iff_conj_smul_eq.mpr (hinf_inv.symm.trans h2)
          exact hg (by simpa using (normalizer (H : Set G)).inv_mem hginv)
  · intro hH g
    by_cases hg : g ∈ normalizer (H : Set G)
    · exact Or.inr (by rw [mem_normalizer_iff_conj_smul_eq.mp hg, inf_idem])
    · exact Or.inl (hH g hg)

/-- Elementwise characterization of `Subgroup.IsTrivialIntersection`: $H$ is a TI-subgroup if and
only if whenever $g \notin N_G(H)$ and $x \in H$ satisfies $g x g^{-1} \in H$, we have $x = 1$. -/
theorem isTrivialIntersection_iff_eq_one_of_notMem_normalizer {H : Subgroup G} :
    H.IsTrivialIntersection ↔
      ∀ ⦃g x : G⦄, g ∉ normalizer (H : Set G) → x ∈ H → g * x * g⁻¹ ∈ H → x = 1 := by
  rw [isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer]
  refine ⟨fun hH g x hg hx hgx ↦ ?_, fun hH g hg ↦ (Subgroup.eq_bot_iff_forall _).mpr fun y hy ↦
    hH (g := g⁻¹) (fun h ↦ hg (by simpa using (normalizer (H : Set G)).inv_mem h)) hy.1
      (by simpa using mem_conj_smul_iff.mp hy.2)⟩
  have hmem : g * x * g⁻¹ ∈ H ⊓ MulAut.conj g • H :=
    ⟨hgx, mem_conj_smul_iff.mpr (by simpa [mul_assoc] using hx)⟩
  exact mul_eq_left.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hH g hg ▸ hmem)))

/-- Disjointness-or-equality characterization of `Subgroup.IsTrivialIntersection`: $H$ is a
TI-subgroup if and only if every conjugate $g H g^{-1}$ is either disjoint from $H$ or equal to
$H$. -/
theorem isTrivialIntersection_iff_disjoint_or_conj_smul_eq {H : Subgroup G} :
    H.IsTrivialIntersection ↔
      ∀ g : G, Disjoint H (MulAut.conj g • H) ∨ MulAut.conj g • H = H := by
  rw [isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer]
  refine ⟨fun hH g ↦ ?_, fun hH g hg ↦ ?_⟩
  · by_cases hg : g ∈ normalizer (H : Set G)
    · exact Or.inr (mem_normalizer_iff_conj_smul_eq.mp hg)
    · exact Or.inl (disjoint_iff.mpr (hH g hg))
  · exact (hH g).elim disjoint_iff.mp fun heq ↦ absurd (mem_normalizer_iff_conj_smul_eq.mpr heq) hg

/-- Four-way unconditional equivalence (`List.TFAE`) characterizing trivial-intersection subgroups
`Subgroup.IsTrivialIntersection H`. -/
theorem isTrivialIntersection_tfae (H : Subgroup G) :
    List.TFAE
      [ H.IsTrivialIntersection
      , ∀ g : G, g ∉ normalizer (H : Set G) → H ⊓ MulAut.conj g • H = ⊥
      , ∀ ⦃g x : G⦄, g ∉ normalizer (H : Set G) → x ∈ H → g * x * g⁻¹ ∈ H → x = 1
      , ∀ g : G, Disjoint H (MulAut.conj g • H) ∨ MulAut.conj g • H = H ] := by
  tfae_have 1 ↔ 2 := isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer
  tfae_have 1 ↔ 3 := isTrivialIntersection_iff_eq_one_of_notMem_normalizer
  tfae_have 1 ↔ 4 := isTrivialIntersection_iff_disjoint_or_conj_smul_eq
  tfae_finish

/-- Every normal subgroup is a trivial-intersection subgroup. -/
theorem isTrivialIntersection_of_normal (H : Subgroup G) [H.Normal] :
    H.IsTrivialIntersection :=
  isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer.mpr fun g hg ↦
    absurd (Subgroup.normalizer_eq_top_iff.mpr ‹H.Normal› ▸ Subgroup.mem_top g) hg

/-- The trivial subgroup $\bot$ is a trivial-intersection subgroup. -/
theorem isTrivialIntersection_bot : (⊥ : Subgroup G).IsTrivialIntersection :=
  isTrivialIntersection_of_normal ⊥

/-- The whole group $\top$ is a trivial-intersection subgroup. -/
theorem isTrivialIntersection_top : (⊤ : Subgroup G).IsTrivialIntersection :=
  isTrivialIntersection_of_normal ⊤

/-- Every malnormal subgroup (`TauCeti.IsTISubgroup`) is a trivial-intersection subgroup. -/
theorem IsTrivialIntersection.of_tauCeti_isTISubgroup {H : Subgroup G}
    (hH : TauCeti.IsTISubgroup H) : H.IsTrivialIntersection :=
  isTrivialIntersection_iff_eq_one_of_notMem_normalizer.mpr fun _ _ hg hx hgx ↦
    hH.eq_one (fun hgH ↦ hg (Subgroup.le_normalizer hgH)) hx hgx

/-- For a self-normalizing subgroup ($N_G(H) = H$), being a trivial-intersection subgroup is
equivalent to being malnormal (`TauCeti.IsTISubgroup`). -/
theorem isTrivialIntersection_iff_isTISubgroup_of_normalizer_eq_self {H : Subgroup G}
    (hnorm : normalizer (H : Set G) = H) :
    H.IsTrivialIntersection ↔ TauCeti.IsTISubgroup H := by
  rw [isTrivialIntersection_iff_eq_one_of_notMem_normalizer, TauCeti.isTISubgroup_iff, hnorm]

/-- If a TI-subgroup $H$ contains a nontrivial normal subgroup $N$ of $G$, then $H$ is normal
in $G$. -/
theorem IsTrivialIntersection.normal_of_nontrivial_normal_le {H N : Subgroup G}
    (hH : H.IsTrivialIntersection) [N.Normal] (hN : N ≠ ⊥) (hNH : N ≤ H) :
    H.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff]
  refine eq_top_iff.mpr fun g _ ↦ by_contra fun hg ↦ ?_
  have hinf := isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer.mp hH g hg
  have hNle : N ≤ H ⊓ MulAut.conj g • H :=
    le_inf hNH fun x hx ↦ mem_conj_smul_iff.mpr (hNH (‹N.Normal›.conj_mem' x hx g))
  exact hN (le_bot_iff.mp (hinf ▸ hNle))

/-- Restricting a TI-subgroup $H$ to any subgroup $K$ yields a TI-subgroup of $K$ (in particular
when $H \le K$). -/
theorem IsTrivialIntersection.subgroupOf {H : Subgroup G}
    (hH : H.IsTrivialIntersection) (K : Subgroup G) :
    (H.subgroupOf K).IsTrivialIntersection := by
  by_cases hbot : H.subgroupOf K = ⊥
  · exact hbot ▸ isTrivialIntersection_bot
  · rw [isTrivialIntersection_iff_eq_one_of_notMem_normalizer]
    intro g x hg hx hgx
    by_cases hgG : (g : G) ∈ normalizer (H : Set G)
    · refine absurd (Subgroup.mem_normalizer_iff.mpr fun y ↦ ?_) hg
      simpa [Subgroup.mem_subgroupOf] using Subgroup.mem_normalizer_iff.mp hgG (y : G)
    · exact Subtype.ext (isTrivialIntersection_iff_eq_one_of_notMem_normalizer.mp hH hgG hx
        (by simpa [Subgroup.mem_subgroupOf] using hgx))

/-- Conjugating a TI-subgroup by any $g \in G$ produces a TI-subgroup. -/
theorem IsTrivialIntersection.conj_smul {H : Subgroup G}
    (hH : H.IsTrivialIntersection) (g : G) :
    (MulAut.conj g • H).IsTrivialIntersection := by
  rw [isTrivialIntersection_iff_disjoint_or_conj_smul_eq] at hH ⊢
  intro a
  have hrw (y : G) : (g⁻¹ * a * g)⁻¹ * (g⁻¹ * y * g) * (g⁻¹ * a * g) =
      g⁻¹ * (a⁻¹ * y * a) * g := by group
  rcases hH (g⁻¹ * a * g) with hdisj | heq
  · left
    rw [disjoint_iff] at hdisj ⊢
    refine (Subgroup.eq_bot_iff_forall _).mpr fun y hy ↦ ?_
    have hy1 : g⁻¹ * y * g ∈ H := mem_conj_smul_iff.mp hy.1
    have hy2 : g⁻¹ * y * g ∈ MulAut.conj (g⁻¹ * a * g) • H := by
      rw [mem_conj_smul_iff, hrw]; exact mem_conj_smul_iff.mp (mem_conj_smul_iff.mp hy.2)
    have hconj : g⁻¹ * y * (g⁻¹)⁻¹ = 1 := by simpa using Subgroup.mem_bot.mp (hdisj ▸ ⟨hy1, hy2⟩)
    exact conj_eq_one_iff.mp hconj
  · right
    ext y; rw [mem_conj_smul_iff, mem_conj_smul_iff, mem_conj_smul_iff]
    have h1 : g⁻¹ * y * g ∈ MulAut.conj (g⁻¹ * a * g) • H ↔ g⁻¹ * y * g ∈ H := by rw [heq]
    rwa [mem_conj_smul_iff, hrw] at h1

end Subgroup

private lemma isTrivialIntersection_map_aux (e : G ≃* G') (H : Subgroup G)
    (hH : H.IsTrivialIntersection) : (H.map e.toMonoidHom).IsTrivialIntersection := by
  rw [Subgroup.isTrivialIntersection_iff_disjoint_or_conj_smul_eq] at hH ⊢
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  have hconj_map : MulAut.conj (e a) • H.map e.toMonoidHom =
      (MulAut.conj a • H).map e.toMonoidHom := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Subgroup.mem_conj_smul_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hez⟩
      refine ⟨a * z * a⁻¹, by simpa [mul_assoc] using hz, ?_⟩
      calc e (a * z * a⁻¹) = e a * e z * (e a)⁻¹ := by simp [mul_assoc]
        _ = e a * ((e a)⁻¹ * e x * e a) * (e a)⁻¹ := by rw [hez]
        _ = e x := by group
    · rintro ⟨z, hz, hez⟩
      exact ⟨a⁻¹ * z * a, hz, by simp [mul_assoc, hez]⟩
  rw [hconj_map]
  rcases hH a with hdisj | heq
  · exact Or.inl (by rw [disjoint_iff, ← Subgroup.map_inf _ _ e.toMonoidHom e.injective,
      disjoint_iff.mp hdisj, Subgroup.map_bot])
  · exact Or.inr (by rw [heq])

/-- Transport of `Subgroup.IsTrivialIntersection` along a group isomorphism `e : G ≃* G'`. -/
theorem MulEquiv.isTrivialIntersection_map_iff (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).IsTrivialIntersection ↔ H.IsTrivialIntersection := by
  refine ⟨fun h ↦ ?_, isTrivialIntersection_map_aux e H⟩
  have hback := isTrivialIntersection_map_aux e.symm (H.map e.toMonoidHom) h
  have hcomp : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
    rw [Subgroup.map_map]; convert Subgroup.map_id H; ext x; exact e.symm_apply_apply x
  rwa [hcomp] at hback

/-- **Maximal TI-subgroup dichotomy**: a maximal subgroup $M$ (`IsCoatom M`) of an arbitrary group
$G$ is a trivial-intersection subgroup if and only if $M$ is either normal in $G$ or a Frobenius
complement (`TauCeti.IsFrobeniusComplement M`). -/
theorem IsCoatom.isTrivialIntersection_iff_normal_or_isFrobeniusComplement {M : Subgroup G}
    (hM : IsCoatom M) :
    M.IsTrivialIntersection ↔ M.Normal ∨ TauCeti.IsFrobeniusComplement M := by
  constructor
  · intro hTI
    by_cases hnorm : M.Normal
    · exact Or.inl hnorm
    · right
      have hnorm_ne_top : Subgroup.normalizer (M : Set G) ≠ ⊤ := fun htop ↦
        hnorm (Subgroup.normalizer_eq_top_iff.mp htop)
      have hnorm_eq : Subgroup.normalizer (M : Set G) = M :=
        (eq_or_lt_of_le (Subgroup.le_normalizer (H := M))).elim Eq.symm fun hlt ↦
          absurd (hM.2 (Subgroup.normalizer (M : Set G)) hlt) hnorm_ne_top
      have hbot : M ≠ ⊥ := fun hbot ↦ hnorm (hbot ▸ (inferInstance : (⊥ : Subgroup G).Normal))
      exact ⟨hbot, hM.1,
        (Subgroup.isTrivialIntersection_iff_isTISubgroup_of_normalizer_eq_self hnorm_eq).mp hTI⟩
  · rintro (hnorm | hFrob)
    · exact Subgroup.isTrivialIntersection_of_normal M
    · exact Subgroup.IsTrivialIntersection.of_tauCeti_isTISubgroup hFrob.isTISubgroup

end TrivialIntersection

/-! ### 2. Frobenius Complement Sylow Structure and Kernel Structure -/

section FrobeniusStructure

variable {G : Type*} [Group G]

/-- No Klein four-group $C_2 \times C_2$ can act fixed-point-freely by automorphisms on a
nontrivial finite $q$-group $Q$ for an odd prime $q$. -/
private lemma no_kleinFour_fixedPointFree_act {q : ℕ} [hq : Fact q.Prime]
    {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q] (hQ : IsPGroup q Q)
    (ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* MulAut Q)
    (hfpf : ∀ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      g ≠ 1 → ∀ x : Q, ψ g x = x → x = 1) : False := by
  let E := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let e₁ : E := (Multiplicative.ofAdd 1, 1)
  let e₂ : E := (1, Multiplicative.ofAdd 1)
  let e₃ : E := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hsq : ∀ g : E, g * g = 1 := by decide
  have h12 : e₁ * e₂ = e₃ := by decide
  have hinv_e : ∀ g : E, g ≠ 1 → Function.Involutive (ψ g) := fun g _ x ↦ by
    change (ψ g * ψ g) x = x; rw [← map_mul, hsq g, map_one, MulAut.one_apply]
  have h1 : ∀ x : Q, ψ e₁ x = x⁻¹ := fun x ↦ congrFun
    (MonoidHom.FixedPointFree.coe_eq_inv_of_involutive (hfpf e₁ (by decide))
      (hinv_e e₁ (by decide))) x
  have h2 : ∀ x : Q, ψ e₂ x = x⁻¹ := fun x ↦ congrFun
    (MonoidHom.FixedPointFree.coe_eq_inv_of_involutive (hfpf e₂ (by decide))
      (hinv_e e₂ (by decide))) x
  obtain ⟨v, _, hv_ord⟩ := hQ.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  have hv1 : v ≠ 1 := fun hv ↦ hq.out.ne_one (hv_ord.symm.trans (hv ▸ orderOf_one))
  exact hv1 (hfpf e₃ (by decide) v (by rw [← h12, map_mul, MulAut.mul_apply, h2, h1, inv_inv]))

private lemma frobenius_sylow_no_elemAbelian_sq [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p M) :
    ∀ H : Subgroup P, ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  intro H ⟨e⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hP_ne : (P : Subgroup M) ≠ ⊥ := fun hbot ↦ by
    let x₁ : H := e.symm (Multiplicative.ofAdd (1 : ZMod p), 1)
    let x₂ : H := e.symm (1, 1)
    have hval1 : (x₁.val : M) = 1 := Subgroup.mem_bot.mp (hbot ▸ x₁.val.property)
    have hval2 : (x₂.val : M) = 1 := Subgroup.mem_bot.mp (hbot ▸ x₂.val.property)
    have heq : x₁ = x₂ := Subtype.ext (Subtype.ext (hval1.trans hval2.symm))
    exact one_ne_zero (congrArg (fun q ↦ Multiplicative.toAdd q.1) (e.symm.injective heq))
  let N := TauCeti.frobeniusKernelSubgroup hM.isTISubgroup
  have hN_norm : N.Normal := TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  have hN_one_lt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr
    (TauCeti.frobeniusKernelSubgroup_ne_bot hM.isTISubgroup hM.ne_top)
  let q := (Nat.card N).minFac
  have hq : q.Prime := Nat.minFac_prime hN_one_lt.ne'
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd_N : q ∣ Nat.card N := Nat.minFac_dvd (Nat.card N)
  have hcop := TauCeti.coprime_card_card_frobeniusKernelSubgroup hM.isTISubgroup
  have hp_dvd_M : p ∣ Nat.card M := by
    have hP_one_lt : 1 < Nat.card P := (P : Subgroup M).one_lt_card_iff_ne_bot.mpr hP_ne
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk; omega
    exact (dvd_pow_self p hk_ne).trans (hk ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup M))
  have hp_not_dvd_N : ¬ p ∣ Nat.card N := fun hpN ↦
    hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_M hpN)
  have hpq : p ≠ q := fun heq ↦ hp_not_dvd_N (heq ▸ hq_dvd_N)
  let conjN : P →* MulAut N :=
    { toFun := fun g ↦ MulAut.conjNormal (H := N) ((g : M) : G)
      map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by
        change (1 : G) * (x : G) * (1 : G)⁻¹ = (x : G); simp)
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun x ↦ Subtype.ext (by
        change ((g₁ : M) : G) * ((g₂ : M) : G) * (x : G) *
          (((g₁ : M) : G) * ((g₂ : M) : G))⁻¹ = _; simp [mul_assoc]) }
  let _ : MulDistribMulAction P N := MulDistribMulAction.compHom N conjN
  have hmod := P.isPGroup.card_modEq_card_fixedPoints (Sylow q N)
  have hnot_dvd_sylow : ¬ p ∣ Nat.card (Sylow q N) := fun hdvd ↦
    hp_not_dvd_N (hdvd.trans (((default : Sylow q N).card_dvd_index).trans
      (Subgroup.index_dvd_card _)))
  have hfix_ne_zero : Nat.card (MulAction.fixedPoints P (Sylow q N)) ≠ 0 := fun h0 ↦
    hnot_dvd_sylow (Nat.modEq_zero_iff_dvd.mp (h0 ▸ hmod))
  obtain ⟨⟨Q, hQ_fix⟩⟩ : Nonempty (MulAction.fixedPoints P (Sylow q N)) :=
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne_zero)).1
  have hQ_nt : Nontrivial Q :=
    (Subgroup.nontrivial_iff_ne_bot (Q : Subgroup N)).mpr (Q.ne_bot_of_dvd_card hq_dvd_N)
  have hQ_inv : ∀ (g : P) (x : N), x ∈ (Q : Subgroup N) ↔ conjN g x ∈ (Q : Subgroup N) := by
    intro g x
    have hsmul : g • (Q : Subgroup N) = (Q : Subgroup N) :=
      congrArg (fun S : Sylow q N ↦ (S : Subgroup N)) (hQ_fix g)
    refine ⟨fun hx ↦ hsmul ▸ Subgroup.smul_mem_pointwise_smul x g (Q : Subgroup N) hx, fun hgx ↦ ?_⟩
    rw [← hsmul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgx
    have hcancel : conjN g⁻¹ (conjN g x) = x := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    exact hcancel ▸ hgx
  let φ : P →* MulAut Q :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨conjN g x.val, (hQ_inv g x.val).mp x.property⟩
          invFun := fun x ↦ ⟨(conjN g).symm x.val, (hQ_inv g _).mpr (by simp)⟩
          left_inv := fun x ↦ Subtype.ext ((conjN g).symm_apply_apply x.val)
          right_inv := fun x ↦ Subtype.ext ((conjN g).apply_symm_apply x.val)
          map_mul' := fun x y ↦ Subtype.ext (map_mul (conjN g) x.val y.val) }
      map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun x ↦ Subtype.ext (by simp [map_mul]) }
  have hfpf : ∀ g : P, g ≠ 1 → ∀ x : Q, φ g x = x → x = 1 := fun g hg1 x hfix ↦ by
    by_contra hx1
    have hgG : ((g : M) : G) ≠ 1 := fun h1 ↦ hg1 (Subtype.ext (Subtype.ext h1))
    have hxG : ((x : N) : G) ≠ 1 := fun h1 ↦ hx1 (Subtype.ext (Subtype.ext h1))
    have hxK : ((x : N) : G) ∈ TauCeti.frobeniusKernel M :=
      TauCeti.coe_frobeniusKernelSubgroup hM.isTISubgroup ▸ x.val.property
    have hconj_eq : ((g : M) : G) * ((x : N) : G) * ((g : M) : G)⁻¹ = ((x : N) : G) := by
      simpa [φ, conjN, MulAut.conjNormal_apply] using congrArg (fun y : Q ↦ ((y : N) : G)) hfix
    exact hM.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel g.val.property hgG hxK hxG hconj_eq
  let ψ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* MulAut Q :=
    φ.comp (H.subtype.comp e.symm.toMonoidHom)
  have hψ_fpf : ∀ g : Multiplicative (ZMod p) × Multiplicative (ZMod p),
      g ≠ 1 → ∀ x : Q, ψ g x = x → x = 1 := fun g hg x hx ↦
    hfpf (e.symm g).val (fun h1 ↦ hg (e.symm.injective (Subtype.ext (by simpa using h1)))) x hx
  by_cases hp2 : p = 2
  · subst hp2; exact no_kleinFour_fixedPointFree_act Q.isPGroup ψ hψ_fpf
  · have : NeZero p := ⟨hp.out.ne_zero⟩
    have hpow_zmod : ∀ u : Multiplicative (ZMod p), u ^ p = 1 := fun u ↦ by
      rw [← ofAdd_toAdd u, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p) p, ZMod.natCast_self,
        zero_smul, ofAdd_zero]
    have hpow_p : ∀ x : Multiplicative (ZMod p) × Multiplicative (ZMod p), x ^ p = 1 :=
      fun ⟨a, b⟩ ↦ by rw [Prod.pow_def, hpow_zmod a, hpow_zmod b]; rfl
    have hE_p : IsPGroup p (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := fun x ↦
      ⟨1, by rw [pow_one, hpow_p]⟩
    have hcrit := IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act hpq hE_p Q.isPGroup
      ψ hψ_fpf
    have hcardE : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = p * p := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rcases hcrit with hcyc | ⟨n, _, ⟨f⟩⟩ | ⟨n, hn, ⟨f⟩⟩
    · obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
      have hord : orderOf g = p * p := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcardE]
      have hle : p * p ≤ p := Nat.le_of_dvd hp.out.pos (hord ▸ orderOf_dvd_of_pow_eq_one (hpow_p g))
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      nlinarith
    · have hc := Nat.card_congr f.toEquiv
      rw [hcardE, DihedralGroup.nat_card] at hc
      have h2p : 2 ∣ p := ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨n, hc⟩).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm
    · have : NeZero n := ⟨by omega⟩
      have hc := Nat.card_congr f.toEquiv
      rw [hcardE, Nat.card_eq_fintype_card, QuaternionGroup.card] at hc
      have h2p : 2 ∣ p := ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨2 * n, by omega⟩).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm

/-- For any odd prime $p$ (`p ≠ 2`), every Sylow $p$-subgroup of a Frobenius complement in a finite
group is cyclic. -/
theorem TauCeti.IsFrobeniusComplement.isCyclic_sylow_of_odd [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (P : Sylow p M) : IsCyclic P :=
  IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq hp P.isPGroup
    (frobenius_sylow_no_elemAbelian_sq hM P)

/-- Every Sylow $2$-subgroup of a Frobenius complement in a finite group is either cyclic or
isomorphic to a generalized quaternion group $Q_{2^k}$ ($k \ge 1$). -/
theorem TauCeti.IsFrobeniusComplement.isCyclic_or_quaternion_sylow_two [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) (P : Sylow 2 M) :
    IsCyclic P ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) :=
  IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq P.isPGroup
    (frobenius_sylow_no_elemAbelian_sq hM P)

/-- Every subgroup $K \le M$ of odd order inside a Frobenius complement $M$ of a finite group is a
Z-group (all of its Sylow subgroups are cyclic). -/
theorem TauCeti.IsFrobeniusComplement.isZGroup_subgroup_of_odd_card [Finite G] {M K : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) (hKM : K ≤ M) (hodd : Odd (Nat.card K)) :
    IsZGroup K := by
  refine ⟨fun p hp P ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hP_bot : (P : Subgroup K) = ⊥ := by
      by_contra hne
      have h1lt : 1 < Nat.card P := (P : Subgroup K).one_lt_card_iff_ne_bot.mpr hne
      obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk; omega
      have h2_dvd : 2 ∣ Nat.card K :=
        (dvd_pow_self 2 hk_ne).trans (hk ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup K))
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2_dvd)
    have hcard1 : Nat.card P = 1 := (Subgroup.eq_bot_iff_card (P : Subgroup K)).mp hP_bot
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcard1).1
    infer_instance
  · let f : K →* M := Subgroup.inclusion hKM
    have hf : Function.Injective f := Subgroup.inclusion_injective hKM
    obtain ⟨Q, hQ⟩ := P.exists_comap_eq_of_injective hf
    have hQ_cyc : IsCyclic Q := hM.isCyclic_sylow_of_odd hp2 Q
    have hle : Subgroup.map f P ≤ Q := hQ ▸ Subgroup.map_comap_le f (Q : Subgroup M)
    have hsub_cyc : IsCyclic ((Subgroup.map f P).subgroupOf (Q : Subgroup M)) := Subgroup.isCyclic _
    have hmap_cyc : IsCyclic (Subgroup.map f P) :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective
    exact isCyclic_of_surjective _ (Subgroup.equivMapOfInjective P f hf).symm.surjective

/-- Every Frobenius complement of odd order in a finite group is a Z-group. -/
theorem TauCeti.IsFrobeniusComplement.isZGroup_of_odd_card [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) (hodd : Odd (Nat.card M)) :
    IsZGroup M :=
  hM.isZGroup_subgroup_of_odd_card le_rfl hodd

private lemma exists_fixedPointFree_involution_frobeniusKernel [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) (heven : Even (Nat.card M)) :
    let _ : (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup).Normal :=
      TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
    ∃ φ : MulAut (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup),
      MonoidHom.FixedPointFree φ ∧ Function.Involutive φ := by
  let N := TauCeti.frobeniusKernelSubgroup hM.isTISubgroup
  let _ : N.Normal := TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  let _ := Fintype.ofFinite M
  have h2 : 2 ∣ Fintype.card M := by
    rw [← Nat.card_eq_fintype_card]; exact even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 h2
  have ht_ne : (t : G) ≠ 1 := fun h1 ↦ by
    have : t = 1 := Subtype.ext h1; rw [this, orderOf_one] at ht_ord; omega
  have ht_sq : (t : G) * (t : G) = 1 := by
    simpa [sq] using congrArg Subtype.val (ht_ord ▸ pow_orderOf_eq_one t : t ^ 2 = 1)
  refine ⟨MulAut.conjNormal (H := N) (t : G), fun x hx ↦ ?_, fun x ↦ ?_⟩
  · by_contra hx1
    have hxG : (x : G) ≠ 1 := fun h1 ↦ hx1 (Subtype.ext h1)
    have hxK : (x : G) ∈ TauCeti.frobeniusKernel M :=
      TauCeti.coe_frobeniusKernelSubgroup hM.isTISubgroup ▸ x.property
    exact hM.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel t.property ht_ne hxK hxG
      (congrArg Subtype.val hx)
  · apply Subtype.ext
    change (t : G) * ((t : G) * (x : G) * (t : G)⁻¹) * (t : G)⁻¹ = (x : G)
    calc (t : G) * ((t : G) * (x : G) * (t : G)⁻¹) * (t : G)⁻¹
        = ((t : G) * (t : G)) * (x : G) * ((t : G) * (t : G))⁻¹ := by group
      _ = (x : G) := by rw [ht_sq]; group

/-- **Burnside's theorem on even-order Frobenius complements (commutativity)**: if a Frobenius
complement $M$ of a finite group $G$ has even order, then its Frobenius kernel subgroup is
commutative. -/
theorem TauCeti.IsFrobeniusComplement.isMulCommutative_frobeniusKernelSubgroup_of_even_card
    [Finite G] {M : Subgroup G} (hM : TauCeti.IsFrobeniusComplement M)
    (heven : Even (Nat.card M)) :
    IsMulCommutative (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup) := by
  let _ : (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup).Normal :=
    TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  obtain ⟨φ, hfpf, hinv⟩ := exists_fixedPointFree_involution_frobeniusKernel hM heven
  exact ⟨⟨hfpf.commute_all_of_involutive hinv⟩⟩

/-- **Burnside's theorem on even-order Frobenius complements (odd kernel order)**: if a Frobenius
complement $M$ of a finite group $G$ has even order, then its Frobenius kernel subgroup has odd
order. -/
theorem TauCeti.IsFrobeniusComplement.odd_card_frobeniusKernelSubgroup_of_even_card
    [Finite G] {M : Subgroup G} (hM : TauCeti.IsFrobeniusComplement M)
    (heven : Even (Nat.card M)) :
    Odd (Nat.card (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup)) := by
  let _ : (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup).Normal :=
    TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  obtain ⟨φ, hfpf, hinv⟩ := exists_fixedPointFree_involution_frobeniusKernel hM heven
  exact hfpf.odd_card_of_involutive hinv

/-- Every finite commutative minimal normal subgroup $N$ of an arbitrary group $G$ is an elementary
abelian $p$-subgroup (`N.IsElemAbelian p`) for some prime $p$. -/
theorem PaperLib.Subgroup.IsMinimalNormal.exists_prime_isElemAbelian_of_isMulCommutative
    {N : Subgroup G} [Finite N] [hcomm : IsMulCommutative N]
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ N.IsElemAbelian p := by
  have hnorm : N.Normal := hN.normal
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime (N.one_lt_card_iff_ne_bot.mpr hN.ne_bot).ne'
  have : Fact p.Prime := ⟨hp⟩
  let fpow : N →* N :=
    { toFun := fun x ↦ x ^ p
      map_one' := one_pow p
      map_mul' := fun a b ↦ Commute.mul_pow ((commute_iff_eq a b).mpr (mul_comm' a b)) p }
  let E : Subgroup N := fpow.ker
  have hEchar : E.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun ϕ x hx ↦ by
    change (ϕ x) ^ p = 1; rw [← map_pow]
    exact (congrArg ϕ (MonoidHom.mem_ker.mp hx)).trans (map_one ϕ)
  have hEmap_norm : (E.map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hEne : E.map N.subtype ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
    have hxE : x ∈ E := by change x ^ p = 1; rw [← hx, pow_orderOf_eq_one]
    intro hbot
    have hx1 : x = 1 :=
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype hxE))
    exact hp.ne_one (hx.symm.trans (hx1 ▸ orderOf_one))
  have hEeq : E.map N.subtype = N :=
    (hN.eq_bot_or_eq_self hEmap_norm (Subgroup.map_subtype_le E)).resolve_left hEne
  refine ⟨p, hp, hcomm, fun x hx ↦ ?_⟩
  obtain ⟨y, hyE, rfl⟩ := Subgroup.mem_map.mp (hEeq.symm ▸ hx)
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp hyE)

namespace TauCeti.IsFrobeniusComplement

/-- If a Frobenius complement $M$ of a finite group $G$ is a maximal subgroup (`IsCoatom M`), then
its Frobenius kernel subgroup is a minimal normal subgroup of $G$. -/
theorem isMinimalNormal_frobeniusKernelSubgroup_of_isCoatom
    [Finite G] {M : Subgroup G} (hM : TauCeti.IsFrobeniusComplement M) (hmax : IsCoatom M) :
    PaperLib.Subgroup.IsMinimalNormal (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup) := by
  let N := TauCeti.frobeniusKernelSubgroup hM.isTISubgroup
  have hN_norm : N.Normal := TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  have hN_ne_bot : N ≠ ⊥ := TauCeti.frobeniusKernelSubgroup_ne_bot hM.isTISubgroup hM.ne_top
  have hNM : N.IsComplement' M := TauCeti.frobeniusKernel_isComplement' hM.isTISubgroup
  refine ⟨hN_norm, hN_ne_bot, fun K hK hKN ↦ ?_⟩
  by_cases hKM_le : K ≤ M
  · have hbot : K ≤ N ⊓ M := le_inf hKN hKM_le
    rw [disjoint_iff.mp hNM.disjoint] at hbot
    exact Or.inl (le_bot_iff.mp hbot)
  · right
    have hlt : M < K ⊔ M :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hKM_le (le_sup_left.trans heq.symm.le)
    have hmod : (N ⊓ M) ⊔ K = N ⊓ (M ⊔ K) :=
      Subgroup.inf_sup_assoc_of_le (Subgroup.mul_normal M K) hKN
    rw [disjoint_iff.mp hNM.disjoint, bot_sup_eq, sup_comm M K, hmax.2 (K ⊔ M) hlt,
      inf_top_eq] at hmod
    exact hmod

/-- If a Frobenius complement $M$ of a finite group $G$ is a maximal subgroup (`IsCoatom M`) of
even order, then its Frobenius kernel subgroup is an elementary abelian $p$-subgroup for some odd
prime $p$. -/
theorem exists_prime_isElemAbelian_frobeniusKernelSubgroup_of_isCoatom_of_even_card
    [Finite G] {M : Subgroup G} (hM : TauCeti.IsFrobeniusComplement M) (hmax : IsCoatom M)
    (heven : Even (Nat.card M)) :
    ∃ p : ℕ, p.Prime ∧ (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup).IsElemAbelian p := by
  have : IsMulCommutative (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup) :=
    hM.isMulCommutative_frobeniusKernelSubgroup_of_even_card heven
  exact (hM.isMinimalNormal_frobeniusKernelSubgroup_of_isCoatom
    hmax).exists_prime_isElemAbelian_of_isMulCommutative

end TauCeti.IsFrobeniusComplement

end FrobeniusStructure

/-! ### 3. Semidirect Overgroup Correspondence and Prime-Order Frobenius $N/C$ Bound -/

section SemidirectAndNCBound

variable {G : Type*} [Group G]

namespace Subgroup.IsComplement'

/-- Dedekind modularity for semidirect overgroups: if $N \trianglelefteq G$ complements $M$ and
$K \le M$, then $(N \⊔ K) \⊓ M = K$. -/
theorem sup_inf_right_eq {N M K : Subgroup G} [N.Normal] (hNM : N.IsComplement' M)
    (hKM : K ≤ M) : (N ⊔ K) ⊓ M = K := by
  rw [inf_comm, ← Subgroup.inf_sup_assoc_of_le (Subgroup.normal_mul N K) hKM,
    inf_comm M N, disjoint_iff.mp hNM.disjoint, bot_sup_eq]

/-- If $N \trianglelefteq G$ complements $M$ and $K \le M$, then $N$ and $K$ are local complements
in $N \⊔ K$. -/
theorem isLocalComplement_sup {N M K : Subgroup G} (hNM : N.IsComplement' M) (hKM : K ≤ M) :
    N.IsLocalComplement K (N ⊔ K) :=
  ⟨disjoint_iff.mp (hNM.disjoint.mono_right hKM), rfl⟩

/-- If $N \trianglelefteq G$ complements $M$ and $K \le M$, then `N.subgroupOf (N ⊔ K)` complements
`K.subgroupOf (N ⊔ K)` inside `N ⊔ K`. -/
theorem isComplement'_subgroupOf_sup {N M K : Subgroup G} [N.Normal] (hNM : N.IsComplement' M)
    (hKM : K ≤ M) :
    (N.subgroupOf (N ⊔ K)).IsComplement' (K.subgroupOf (N ⊔ K)) :=
  (hNM.isLocalComplement_sup hKM).isComplement'_subgroupOf

/-- Unconditional `Nat.card` product formula for $N \⊔ K$ when $N \trianglelefteq G$ complements $M$
and $K \le M$. -/
theorem card_sup_eq_mul {N M K : Subgroup G} [N.Normal] (hNM : N.IsComplement' M)
    (hKM : K ≤ M) : Nat.card ↥(N ⊔ K) = Nat.card N * Nat.card K :=
  (hNM.isLocalComplement_sup hKM).card_mul_card.symm

/-- **Maximality correspondence for semidirect overgroups**: if $N \trianglelefteq G$ complements
$M$ and $K \le M$, then $N \⊔ K$ is a maximal subgroup of $G$ (`IsCoatom (N ⊔ K)`) if and only if
`K.subgroupOf M` is a maximal subgroup of $M$. -/
theorem isCoatom_sup_iff {N M K : Subgroup G} [N.Normal] (hNM : N.IsComplement' M)
    (hKM : K ≤ M) : IsCoatom (N ⊔ K) ↔ IsCoatom (K.subgroupOf M) := by
  constructor
  · rintro ⟨hne_top, hmax⟩
    refine ⟨?_, fun L' hlt ↦ ?_⟩
    · intro hKtop
      have hKM_eq : K = M := by
        have hm := congrArg (Subgroup.map M.subtype) hKtop
        rwa [Subgroup.map_subgroupOf_eq_of_le hKM, Subgroup.map_top, Subgroup.range_subtype] at hm
      exact hne_top (hKM_eq ▸ hNM.sup_eq_top)
    · let L : Subgroup G := L'.map M.subtype
      have hLM : L ≤ M := Subgroup.map_subtype_le L'
      have hKL : K < L := by
        refine lt_of_le_of_ne ?_ fun heq ↦ hlt.ne ?_
        · rw [← Subgroup.map_subgroupOf_eq_of_le hKM]
          exact Subgroup.map_mono hlt.le
        · apply Subgroup.map_injective M.subtype_injective
          rwa [Subgroup.map_subgroupOf_eq_of_le hKM]
      have hsup_lt : N ⊔ K < N ⊔ L := by
        refine lt_of_le_of_ne (sup_le_sup_left hKL.le N) fun heq ↦ hKL.ne ?_
        calc K = (N ⊔ K) ⊓ M := (hNM.sup_inf_right_eq hKM).symm
          _ = (N ⊔ L) ⊓ M := by rw [heq]
          _ = L := hNM.sup_inf_right_eq hLM
      have htop : N ⊔ L = ⊤ := hmax (N ⊔ L) hsup_lt
      have hLM_eq : L = M := by
        calc L = (N ⊔ L) ⊓ M := (hNM.sup_inf_right_eq hLM).symm
          _ = ⊤ ⊓ M := by rw [htop]
          _ = M := top_inf_eq M
      apply Subgroup.map_injective M.subtype_injective
      change L = Subgroup.map M.subtype ⊤
      rw [hLM_eq, Subgroup.map_top, Subgroup.range_subtype]
  · rintro ⟨hne_top, hmax⟩
    refine ⟨?_, fun H hlt ↦ ?_⟩
    · intro hsup_top
      have hKM_eq : K = M := by
        calc K = (N ⊔ K) ⊓ M := (hNM.sup_inf_right_eq hKM).symm
          _ = ⊤ ⊓ M := by rw [hsup_top]
          _ = M := top_inf_eq M
      exact hne_top (hKM_eq ▸ M.subgroupOf_self)
    · have hNH : N ≤ H := le_sup_left.trans hlt.le
      have hHM_eq : N ⊔ (H ⊓ M) = H := by
        calc N ⊔ (H ⊓ M) = (H ⊓ M) ⊔ N := sup_comm _ _
          _ = H ⊓ (M ⊔ N) := Subgroup.inf_sup_assoc_of_le (Subgroup.mul_normal M N) hNH
          _ = H ⊓ ⊤ := by rw [sup_comm M N, hNM.sup_eq_top]
          _ = H := inf_top_eq H
      have hK_lt_HM : K < H ⊓ M := by
        refine lt_of_le_of_ne (le_inf (le_sup_right.trans hlt.le) hKM) fun heq ↦ hlt.ne ?_
        rw [← hHM_eq, ← heq]
      have hsub_lt : K.subgroupOf M < (H ⊓ M).subgroupOf M := by
        refine lt_of_le_of_ne (Subgroup.subgroupOf_mono M hK_lt_HM.le) fun heq ↦ hK_lt_HM.ne ?_
        have hm := congrArg (Subgroup.map M.subtype) heq
        rwa [Subgroup.map_subgroupOf_eq_of_le hKM,
          Subgroup.map_subgroupOf_eq_of_le inf_le_right] at hm
      have hsub_top : (H ⊓ M).subgroupOf M = ⊤ := hmax _ hsub_lt
      have hHM_eq_M : H ⊓ M = M := by
        have hm := congrArg (Subgroup.map M.subtype) hsub_top
        rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right, Subgroup.map_top,
          Subgroup.range_subtype] at hm
      rw [← hHM_eq, hHM_eq_M, hNM.sup_eq_top]

/-- **Normality correspondence for semidirect overgroups**: if $N \trianglelefteq G$ complements $M$
and $K \le M$, then $N \⊔ K$ is normal in $G$ if and only if `K.subgroupOf M` is normal in $M$. -/
theorem normal_sup_iff {N M K : Subgroup G} [hN : N.Normal] (hNM : N.IsComplement' M)
    (hKM : K ≤ M) : (N ⊔ K).Normal ↔ (K.subgroupOf M).Normal := by
  constructor
  · intro hsup_norm
    have hinf_norm : ((N ⊔ K).subgroupOf M).Normal := inferInstance
    have heq : (N ⊔ K).subgroupOf M = K.subgroupOf M := by
      ext x
      simp only [Subgroup.mem_subgroupOf]
      exact ⟨fun hx ↦ hNM.sup_inf_right_eq hKM ▸ ⟨hx, x.property⟩,
        fun hx ↦ (le_sup_right : K ≤ N ⊔ K) hx⟩
    rwa [heq] at hinf_norm
  · intro hK_norm
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hNM.sup_eq_top, sup_le_iff]
    refine ⟨fun n hn ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_,
      fun m hm ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_⟩
    · constructor <;> intro hx
      · exact (N ⊔ K).mul_mem ((N ⊔ K).mul_mem ((le_sup_left : N ≤ N ⊔ K) hn) hx)
          ((le_sup_left : N ≤ N ⊔ K) (N.inv_mem hn))
      · have h1 := (N ⊔ K).mul_mem ((N ⊔ K).mul_mem ((le_sup_left : N ≤ N ⊔ K) (N.inv_mem hn)) hx)
          ((le_sup_left : N ≤ N ⊔ K) hn)
        simpa [mul_assoc] using h1
    · have conj_mem_sup : ∀ (u : M) {y : G}, y ∈ N ⊔ K → (u : G) * y * (u : G)⁻¹ ∈ N ⊔ K := by
        intro u y hy
        have hy_set : y ∈ (N : Set G) * (K : Set G) := by
          rw [← Subgroup.normal_mul N K]
          exact hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hy_set
        have ha' : (u : G) * a * (u : G)⁻¹ ∈ N := hN.conj_mem a ha (u : G)
        have hb' : (u : G) * b * (u : G)⁻¹ ∈ K := by
          have hb_sub : (⟨b, hKM hb⟩ : M) ∈ K.subgroupOf M := hb
          exact hK_norm.conj_mem _ hb_sub u
        have hprod : ((u : G) * a * (u : G)⁻¹) * ((u : G) * b * (u : G)⁻¹) =
            (u : G) * (a * b) * (u : G)⁻¹ := by group
        rw [← hprod]
        exact Subgroup.mul_mem_sup ha' hb'
      constructor <;> intro hx
      · exact conj_mem_sup ⟨m, hm⟩ hx
      · have h1 := conj_mem_sup ⟨m⁻¹, M.inv_mem hm⟩ hx
        simpa [mul_assoc] using h1

end Subgroup.IsComplement'

/-- If $M$ is a malnormal subgroup (`TauCeti.IsTISubgroup M`), $N_0 \le G$ is a nontrivial subgroup
whose carrier lies in `TauCeti.frobeniusKernel M`, and $K \le M$ normalizes $N_0$, then conjugation
induces an injective homomorphism `K →* MulAut N₀`. -/
theorem TauCeti.IsTISubgroup.conjNormalHom_injective_of_subset_frobeniusKernel
    {M N₀ K : Subgroup G} (hM : TauCeti.IsTISubgroup M) (hKM : K ≤ M)
    (hN₀ : (N₀ : Set G) ⊆ TauCeti.frobeniusKernel M) (hN₀_ne : N₀ ≠ ⊥)
    (hKN₀ : K ≤ Subgroup.normalizer (N₀ : Set G)) :
    Function.Injective (N₀.normalizerMonoidHom.comp (Subgroup.inclusion hKN₀)) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  by_contra hk1
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN₀_ne
  have hyG : y ≠ 1 := fun h1 ↦ hy1 (Subtype.ext h1)
  have hkG : (k : G) ≠ 1 := fun h1 ↦ hk1 (Subtype.ext h1)
  have hfix : (k : G) * y * (k : G)⁻¹ = y := by
    have heval := congrArg (fun φ : MulAut N₀ ↦ (φ ⟨y, hy⟩ : G)) hk
    exact heval
  exact hM.conj_ne_self_of_mem_frobeniusKernel (hKM k.property) hkG (hN₀ hy) hyG hfix

/-- **Frobenius prime-order $N/C$ bound**: if $M$ is a malnormal subgroup (`TauCeti.IsTISubgroup M`)
of a group $G$, $N_0 \le G$ has prime cardinality $p$ with
`(N₀ : Set G) ⊆ TauCeti.frobeniusKernel M`, and $K \le M$ normalizes $N_0$, then $K$ is cyclic and
$|K| \mid |N_0| - 1$. -/
theorem TauCeti.IsTISubgroup.isCyclic_and_card_dvd_sub_one_of_prime_card_normal
    {M N₀ K : Subgroup G} (hM : TauCeti.IsTISubgroup M) (hKM : K ≤ M)
    (hN₀ : (N₀ : Set G) ⊆ TauCeti.frobeniusKernel M)
    (hKN₀ : K ≤ Subgroup.normalizer (N₀ : Set G)) (hp : (Nat.card N₀).Prime) :
    IsCyclic K ∧ Nat.card K ∣ Nat.card N₀ - 1 := by
  have : Fact (Nat.card N₀).Prime := ⟨hp⟩
  have : Finite N₀ := Nat.finite_of_card_ne_zero hp.ne_zero
  have hN₀_ne : N₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hp
    exact hp.ne_one rfl
  let ψ : K →* MulAut N₀ := N₀.normalizerMonoidHom.comp (Subgroup.inclusion hKN₀)
  have hψ_inj : Function.Injective ψ :=
    hM.conjNormalHom_injective_of_subset_frobeniusKernel hKM hN₀ hN₀_ne hKN₀
  have hN₀_cyc : IsCyclic N₀ := isCyclic_of_prime_card rfl
  let eAut : MulAut N₀ ≃* (ZMod (Nat.card N₀))ˣ := IsCyclic.mulAutMulEquiv N₀
  have : IsCyclic (ZMod (Nat.card N₀))ˣ := ZMod.isCyclic_units_prime hp
  have hAut_cyc : IsCyclic (MulAut N₀) := isCyclic_of_surjective eAut.symm eAut.symm.surjective
  have hK_cyc : IsCyclic K := isCyclic_of_injective ψ hψ_inj
  have hAut_fin : Finite (MulAut N₀) := Finite.of_equiv _ eAut.symm.toEquiv
  have : Finite K := Finite.of_injective ψ hψ_inj
  have hdvd_aut : Nat.card K ∣ Nat.card (MulAut N₀) := by
    have hcard_range : Nat.card K = Nat.card ψ.range :=
      Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
        ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩)
    rw [hcard_range]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  rw [IsCyclic.card_mulAut, Nat.totient_prime hp] at hdvd_aut
  exact ⟨hK_cyc, hdvd_aut⟩

end SemidirectAndNCBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Positive normal TI witness: in $\mathrm{Sym}(3)$, the alternating subgroup $A_3$ is a
nontrivial trivial-intersection subgroup. -/
theorem Subgroup.isTrivialIntersection_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).IsTrivialIntersection :=
  Subgroup.isTrivialIntersection_of_normal (alternatingGroup (Fin 3))

/-- Separation from `TauCeti.IsTISubgroup`: in $\mathrm{Sym}(3)$, the normal subgroup $A_3$ is
*not* malnormal (`¬ TauCeti.IsTISubgroup (alternatingGroup (Fin 3))`). -/
theorem Subgroup.not_isTISubgroup_alternatingGroup_fin_three :
    ¬ TauCeti.IsTISubgroup (alternatingGroup (Fin 3)) := by
  intro hmal
  have hnorm_eq : Subgroup.normalizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) :=
    hmal.normalizer_eq_self PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.ne_bot
  have htop : Subgroup.normalizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  have hA3_top : alternatingGroup (Fin 3) = ⊤ := hnorm_eq.symm.trans htop
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) :=
    hA3_top ▸ Subgroup.mem_top _
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp hmem
  revert hsign
  decide

private lemma zpowers_swap_zero_one_eq_stabilizer_two :
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    decide
  · intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg
    have hcases : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases hcases g hg with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- Positive Frobenius complement witness: in $\mathrm{Sym}(3)$, the order-$2$ subgroup generated
by the transposition $(0\ 1)$ is a Frobenius complement. -/
theorem Subgroup.isFrobeniusComplement_zpowers_swap_fin_three :
    TauCeti.IsFrobeniusComplement (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  rw [zpowers_swap_zero_one_eq_stabilizer_two]
  exact TauCeti.isFrobeniusComplement_stabilizer_perm_fin_three (2 : Fin 3)

/-- Positive non-normal TI witness: in $\mathrm{Sym}(3)$, the subgroup generated by $(0\ 1)$ is a
trivial-intersection subgroup. -/
theorem Subgroup.isTrivialIntersection_zpowers_swap_fin_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsTrivialIntersection :=
  Subgroup.IsTrivialIntersection.of_tauCeti_isTISubgroup
    Subgroup.isFrobeniusComplement_zpowers_swap_fin_three.isTISubgroup

/-- Negative `[Nontrivial]` witness: in $\mathrm{Sym}(4)$, the point stabilizer of $0$ is *not* a
trivial-intersection subgroup (conjugating by $(0\ 1)$ yields a distinct conjugate meeting it in
$\langle (2\ 3) \rangle \neq \bot$). -/
theorem Subgroup.not_isTrivialIntersection_stabilizer_perm_fin_four :
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)).IsTrivialIntersection := by
  intro hTI
  let H := MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let x : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hg_not_norm : g ∉ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) := by
    intro hmem
    let y : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hy : y ∈ H := by
      rw [MulAction.mem_stabilizer_iff]
      decide
    have hgy : g * y * g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hmem y).mp hy
    rw [MulAction.mem_stabilizer_iff] at hgy
    revert hgy
    decide
  have hxH : x ∈ H := by
    rw [MulAction.mem_stabilizer_iff]
    decide
  have hgxH : g * x * g⁻¹ ∈ H := by
    rw [MulAction.mem_stabilizer_iff]
    decide
  have hx1 : x = 1 :=
    Subgroup.isTrivialIntersection_iff_eq_one_of_notMem_normalizer.mp hTI hg_not_norm hxH hgxH
  have heval : x 2 = (1 : Equiv.Perm (Fin 4)) 2 := Equiv.ext_iff.mp hx1 2
  revert heval
  decide

end ConcreteWitnesses

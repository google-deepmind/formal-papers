module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Frobenius Groups, Semidirect Characterizations, and Subgroup Trichotomy

This module develops the intrinsic group-level and subgroup-level theory of Frobenius groups under
standard Lean axioms on top of `TauCeti.IsFrobeniusComplement` and
`TauCeti.frobeniusKernelSubgroup`.

A group $G$ is a **Frobenius group** (`Group.IsFrobeniusGroup G`) if it is finite and admits a
Frobenius complement $H \le G$ (`TauCeti.IsFrobeniusComplement H`). A subgroup $N \le G$ of a
finite group is a **Frobenius kernel** (`Subgroup.IsFrobeniusKernel N`) if it arises as
`TauCeti.frobeniusKernelSubgroup hH.isTISubgroup` for some Frobenius complement $H \le G$.

## Main declarations

- `Group.IsFrobeniusGroup`, `Subgroup.IsFrobeniusKernel`: group-level Frobenius predicate,
  subgroup-level Frobenius kernel predicate, non-commutativity, and `MulEquiv` invariance.
- `Subgroup.isFrobeniusComplement_and_frobeniusKernelSubgroup_eq_iff`,
  `Subgroup.isFrobeniusComplement_kernel_eq_iff_disjoint_centralizer`,
  `Subgroup.isFrobeniusComplement_kernel_eq_iff_fixedPointFree`,
  `SemidirectProduct.isFrobeniusComplement_range_inr`,
  `SemidirectProduct.isFrobeniusGroup_of_fixedPointFree`,
  `SemidirectProduct.card_dvd_card_sub_one_of_fixedPointFree`: internal and external semidirect
  fixed-point-free characterizations and order divisibility $|H| \mid |N| - 1$.
- `TauCeti.IsFrobeniusComplement.subgroup_trichotomy`,
  `Subgroup.IsFrobeniusKernel.subgroup_trichotomy`, `Subgroup.IsFrobeniusKernel.card_dvd_sub_one`:
  Frobenius subgroup trichotomy theorem and complement-order divisibility.
- `Group.not_isFrobeniusGroup_multiplicative_zmod_six`, `Group.isFrobeniusGroup_perm_fin_three`:
  order-$6$ separation between $\mathbb{Z}/6\mathbb{Z}$ and $S_3$.

## References

* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped IsMulCommutative

/-! ### 1. Frobenius Groups and Frobenius Kernels -/

section FrobeniusGroupAndKernel

namespace Group

/-- A group $G$ is a **Frobenius group** if it is finite and admits a Frobenius complement
`H : Subgroup G` (`TauCeti.IsFrobeniusComplement H`). -/
def IsFrobeniusGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H

/-- Definitional expansion of `Group.IsFrobeniusGroup`. -/
theorem isFrobeniusGroup_def (G : Type*) [Group G] :
    IsFrobeniusGroup G =
      (Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H) := by
  rfl

/-- Logical characterization unfolding `Group.IsFrobeniusGroup`. -/
@[simp, grind =]
theorem isFrobeniusGroup_iff (G : Type*) [Group G] :
    IsFrobeniusGroup G ↔
      Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H :=
  eq_iff_iff.mp (isFrobeniusGroup_def G)

/-- A Frobenius group is finite. -/
theorem IsFrobeniusGroup.finite {G : Type*} [Group G] (hG : IsFrobeniusGroup G) :
    Finite G :=
  hG.1

/-- No infinite group is a Frobenius group. -/
theorem not_isFrobeniusGroup_of_infinite (G : Type*) [Group G] [Infinite G] :
    ¬ IsFrobeniusGroup G :=
  fun hG ↦ not_finite_iff_infinite.mpr inferInstance hG.1

/-- No commutative group is a Frobenius group, since a Frobenius complement cannot be normal. -/
theorem not_isFrobeniusGroup_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G] :
    ¬ IsFrobeniusGroup G := by
  rintro ⟨_, H, hH⟩
  have hnorm : H.Normal := ⟨fun h hh g ↦ by
    simpa [mul_comm' g h, mul_assoc] using hh⟩
  exact hH.not_normal hnorm

end Group

namespace TauCeti.IsFrobeniusComplement

variable {G G' : Type*} [Group G] [Group G']

/-- Pulling back a Frobenius complement along a group isomorphism yields a Frobenius
complement. -/
theorem comap {H : Subgroup G} (hH : TauCeti.IsFrobeniusComplement H) (e : G' ≃* G) :
    TauCeti.IsFrobeniusComplement (H.comap e.toMonoidHom) where
  ne_bot := fun hbot ↦ hH.ne_bot <| (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ by
    have hmem : e.symm x ∈ H.comap e.toMonoidHom := by
      simpa [Subgroup.mem_comap] using hx
    have he1 : e.symm x = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    simpa using congrArg e he1
  ne_top := fun htop ↦ hH.ne_top <| (Subgroup.eq_top_iff' H).mpr fun x ↦ by
    have hmem : e.symm x ∈ H.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
    simpa [Subgroup.mem_comap] using hmem
  isTISubgroup := hH.isTISubgroup.comap e.toMonoidHom e.injective

end TauCeti.IsFrobeniusComplement

namespace MulEquiv

variable {G G' : Type*} [Group G] [Group G']

/-- Transport of `TauCeti.IsFrobeniusComplement` along a group isomorphism `e : G ≃* G'`. -/
theorem isFrobeniusComplement_map_iff (e : G ≃* G') (H : Subgroup G) :
    TauCeti.IsFrobeniusComplement (H.map e.toMonoidHom) ↔ TauCeti.IsFrobeniusComplement H := by
  have hmap : H.map e.toMonoidHom = H.comap e.symm.toMonoidHom := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ hmap ▸ h.comap e.symm⟩
  have hcomap := h.comap e
  have heq : (H.map e.toMonoidHom).comap e.toMonoidHom = H := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rwa [heq] at hcomap

/-- Transport of `Group.IsFrobeniusGroup` along a group isomorphism `e : G ≃* G'`. -/
theorem isFrobeniusGroup_congr (e : G ≃* G') :
    Group.IsFrobeniusGroup G ↔ Group.IsFrobeniusGroup G' := by
  simp only [Group.isFrobeniusGroup_iff]
  refine ⟨fun ⟨_, H, hH⟩ ↦ ?_, fun ⟨_, H', hH'⟩ ↦ ?_⟩
  · exact ⟨Finite.of_equiv G e.toEquiv, H.map e.toMonoidHom,
      (e.isFrobeniusComplement_map_iff H).mpr hH⟩
  · exact ⟨Finite.of_equiv G' e.symm.toEquiv, H'.map e.symm.toMonoidHom,
      (e.symm.isFrobeniusComplement_map_iff H').mpr hH'⟩

end MulEquiv

namespace Subgroup

variable {G : Type*} [Group G]

/-- A subgroup $N \le G$ of a finite group $G$ is a **Frobenius kernel** if it equals
`TauCeti.frobeniusKernelSubgroup hH.isTISubgroup` for some Frobenius complement $H \le G$. -/
def IsFrobeniusKernel [Finite G] (N : Subgroup G) : Prop :=
  ∃ H : Subgroup G, ∃ hH : TauCeti.IsFrobeniusComplement H,
    TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N

/-- Definitional expansion of `Subgroup.IsFrobeniusKernel`. -/
theorem isFrobeniusKernel_def [Finite G] (N : Subgroup G) :
    N.IsFrobeniusKernel =
      (∃ H : Subgroup G, ∃ hH : TauCeti.IsFrobeniusComplement H,
        TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N) := by
  rfl

/-- Logical characterization unfolding `Subgroup.IsFrobeniusKernel`. -/
@[simp, grind =]
theorem isFrobeniusKernel_iff [Finite G] {N : Subgroup G} :
    N.IsFrobeniusKernel ↔
      ∃ H : Subgroup G, ∃ hH : TauCeti.IsFrobeniusComplement H,
        TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N :=
  eq_iff_iff.mp (isFrobeniusKernel_def N)

/-- Every Frobenius kernel is normal in the ambient group. -/
theorem IsFrobeniusKernel.normal [Finite G] {N : Subgroup G} (hN : N.IsFrobeniusKernel) :
    N.Normal := by
  obtain ⟨_, hH, rfl⟩ := hN
  exact TauCeti.frobeniusKernelSubgroup_normal hH.isTISubgroup

/-- Every Frobenius kernel is nontrivial. -/
theorem IsFrobeniusKernel.ne_bot [Finite G] {N : Subgroup G} (hN : N.IsFrobeniusKernel) :
    N ≠ ⊥ := by
  obtain ⟨_, hH, rfl⟩ := hN
  exact TauCeti.frobeniusKernelSubgroup_ne_bot hH.isTISubgroup hH.ne_top

/-- Every Frobenius kernel is a proper subgroup. -/
theorem IsFrobeniusKernel.ne_top [Finite G] {N : Subgroup G} (hN : N.IsFrobeniusKernel) :
    N ≠ ⊤ := by
  obtain ⟨_, hH, rfl⟩ := hN
  exact TauCeti.frobeniusKernelSubgroup_ne_top hH.isTISubgroup hH.ne_bot

/-- Any finite group admitting a Frobenius kernel is a Frobenius group. -/
theorem IsFrobeniusKernel.isFrobeniusGroup [Finite G] {N : Subgroup G}
    (hN : N.IsFrobeniusKernel) : Group.IsFrobeniusGroup G := by
  obtain ⟨H, hH, _⟩ := hN
  exact ⟨inferInstance, H, hH⟩

end Subgroup

end FrobeniusGroupAndKernel

/-! ### 2. Semidirect Fixed-Point-Free Characterization -/

section SemidirectCharacterization

namespace Subgroup

variable {G : Type*} [Group G]

/-- Characterization of when a subgroup $H \le G$ is a Frobenius complement with Frobenius kernel
$N \le G$: $N$ is a normal complement to $H$, $H$ is proper and nontrivial, and conjugation by
every nonidentity element of $H$ fixes only $1$ in $N$. -/
theorem isFrobeniusComplement_and_frobeniusKernelSubgroup_eq_iff [Finite G] {N H : Subgroup G} :
    (∃ hH : TauCeti.IsFrobeniusComplement H,
      TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N) ↔
      N.Normal ∧ N.IsComplement' H ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
        ∀ h ∈ H, h ≠ 1 → ∀ n ∈ N, h * n * h⁻¹ = n → n = 1 := by
  constructor
  · rintro ⟨hH, rfl⟩
    refine ⟨TauCeti.frobeniusKernelSubgroup_normal hH.isTISubgroup,
      TauCeti.frobeniusKernel_isComplement' hH.isTISubgroup, hH.ne_bot, hH.ne_top,
      fun h hh hh1 n hn hconj ↦ ?_⟩
    by_contra hn1
    have hnK : n ∈ TauCeti.frobeniusKernel H :=
      TauCeti.coe_frobeniusKernelSubgroup hH.isTISubgroup ▸ SetLike.mem_coe.mpr hn
    exact hH.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel hh hh1 hnK hn1 hconj
  · rintro ⟨_, hNH, hbot, htop, hfpf⟩
    have hfpf_aut : ∀ h : H, h ≠ 1 →
        MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut N) := by
      intro h hh1 n hn
      apply Subtype.ext
      have hconj : (h : G) * (n : G) * (h : G)⁻¹ = (n : G) :=
        (MulAut.conjNormal_apply (h : G) n).symm.trans (congrArg Subtype.val hn)
      exact hfpf (h : G) h.property (fun h1 ↦ hh1 (Subtype.ext h1)) (n : G) n.property hconj
    refine ⟨TauCeti.isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree hNH.sup_eq_top
      hbot htop hfpf_aut, ?_⟩
    exact TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' _ hNH

/-- Centralizer-disjointness form of the semidirect Frobenius characterization: $H$ is a Frobenius
complement with kernel $N$ if and only if $N$ is a normal complement to $H$, $H$ is proper and
nontrivial, and $C_G(h) \cap N = \bot$ for every $1 \ne h \in H$. -/
theorem isFrobeniusComplement_kernel_eq_iff_disjoint_centralizer [Finite G]
    {N H : Subgroup G} :
    (∃ hH : TauCeti.IsFrobeniusComplement H,
      TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N) ↔
      N.Normal ∧ N.IsComplement' H ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
        ∀ h ∈ H, h ≠ 1 → Disjoint (Subgroup.centralizer {h}) N := by
  rw [isFrobeniusComplement_and_frobeniusKernelSubgroup_eq_iff]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
  refine forall_congr' fun h ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Subgroup.disjoint_def]
  refine ⟨fun hfpf n hnc hnN ↦ ?_, fun hdisj n hnN hconj ↦ ?_⟩
  · rw [Subgroup.mem_centralizer_singleton_iff] at hnc
    exact hfpf n hnN (by rw [← hnc]; group)
  · refine hdisj ?_ hnN
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    nth_rw 1 [← hconj]
    group

/-- Fixed-point-free `MulAut.conjNormal` form of the semidirect Frobenius characterization when
`N.Normal` is already given. -/
theorem isFrobeniusComplement_kernel_eq_iff_fixedPointFree [Finite G]
    {N H : Subgroup G} [N.Normal] :
    (∃ hH : TauCeti.IsFrobeniusComplement H,
      TauCeti.frobeniusKernelSubgroup hH.isTISubgroup = N) ↔
      N.IsComplement' H ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
        ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut N) := by
  constructor
  · intro h
    obtain ⟨_, hNH, hbot, htop, hfpf⟩ :=
      isFrobeniusComplement_and_frobeniusKernelSubgroup_eq_iff.mp h
    refine ⟨hNH, hbot, htop, fun x hx1 n hn ↦ Subtype.ext ?_⟩
    have hconj : (x : G) * (n : G) * (x : G)⁻¹ = (n : G) :=
      (MulAut.conjNormal_apply (x : G) n).symm.trans (congrArg Subtype.val hn)
    exact hfpf (x : G) x.property (fun h1 ↦ hx1 (Subtype.ext h1)) (n : G) n.property hconj
  · rintro ⟨hNH, hbot, htop, hfpf⟩
    have hH := TauCeti.isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree hNH.sup_eq_top
      hbot htop hfpf
    exact ⟨hH, TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hH.isTISubgroup hNH⟩

end Subgroup

namespace SemidirectProduct

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

private lemma isComplement'_range_inl_range_inr :
    (inl : N →* N ⋊[φ] H).range.IsComplement' (inr : H →* N ⋊[φ] H).range := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · refine Subgroup.disjoint_def.mpr ?_
    rintro _ ⟨n, rfl⟩ ⟨h, hh⟩
    have hn1 : n = 1 := by simpa using congrArg SemidirectProduct.left hh.symm
    subst hn1
    simp
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    rw [Set.mem_mul]
    exact ⟨inl x.left, ⟨x.left, rfl⟩, inr x.right, ⟨x.right, rfl⟩, inl_left_mul_inr_right x⟩

private lemma normal_range_inl : (inl : N →* N ⋊[φ] H).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance

private lemma fixedPointFree_conjNormal_range_inr
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    let _ : (inl : N →* N ⋊[φ] H).range.Normal := normal_range_inl
    ∀ k : (inr : H →* N ⋊[φ] H).range, k ≠ 1 →
      MonoidHom.FixedPointFree
        (MulAut.conjNormal (k : N ⋊[φ] H) : MulAut (inl : N →* N ⋊[φ] H).range) := by
  intro _ k hk1 x hx
  rcases k.property with ⟨h, hh⟩
  rcases x.property with ⟨n, hn⟩
  have hh1 : h ≠ 1 := fun h1 ↦ hk1 (Subtype.ext (by simpa [h1] using hh.symm))
  have hfix_inl : (inl (φ h n) : N ⋊[φ] H) = inl n := by
    have hconj : (k : N ⋊[φ] H) * (x : N ⋊[φ] H) * (k : N ⋊[φ] H)⁻¹ = x :=
      (MulAut.conjNormal_apply (k : N ⋊[φ] H) x).symm.trans (congrArg Subtype.val hx)
    rw [← hh, ← hn, ← map_inv, ← inl_aut] at hconj
    exact hconj
  have hn1 : n = 1 := hfpf h hh1 n (inl_injective hfix_inl)
  exact Subtype.ext (by rw [← hn, hn1, map_one]; rfl)

/-- If every nonidentity element of $H$ acts fixed-point-freely on $N$ via $\varphi$, then the
right factor `(SemidirectProduct.inr : H →* N ⋊[φ] H).range` is a malnormal (TI) subgroup of
$N \rtimes_\varphi H$. -/
theorem isTISubgroup_range_inr
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    TauCeti.IsTISubgroup (inr : H →* N ⋊[φ] H).range := by
  let _ : (inl : N →* N ⋊[φ] H).range.Normal := normal_range_inl
  exact TauCeti.isTISubgroup_of_sup_eq_top_of_fixedPointFree
    isComplement'_range_inl_range_inr.sup_eq_top (fixedPointFree_conjNormal_range_inr hfpf)

/-- If $N$ and $H$ are nontrivial and every nonidentity element of $H$ acts fixed-point-freely on
$N$ via $\varphi$, then `(SemidirectProduct.inr : H →* N ⋊[φ] H).range` is a Frobenius complement
in $N \rtimes_\varphi H$. -/
theorem isFrobeniusComplement_range_inr [Nontrivial N] [Nontrivial H]
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    TauCeti.IsFrobeniusComplement (inr : H →* N ⋊[φ] H).range := by
  let _ : (inl : N →* N ⋊[φ] H).range.Normal := normal_range_inl
  refine TauCeti.isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree
    isComplement'_range_inl_range_inr.sup_eq_top ?_ ?_ (fixedPointFree_conjNormal_range_inr hfpf)
  · intro hbot
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    have hmem : inr h ∈ (inr : H →* N ⋊[φ] H).range := ⟨h, rfl⟩
    have h1 : (inr h : N ⋊[φ] H) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    exact hh (inr_injective (h1.trans (map_one inr).symm))
  · intro htop
    obtain ⟨n, hn⟩ := exists_ne (1 : N)
    have hmem : inl n ∈ (inr : H →* N ⋊[φ] H).range := htop ▸ Subgroup.mem_top _
    obtain ⟨h, hh⟩ := hmem
    have hn1 : n = 1 := by simpa using congrArg SemidirectProduct.left hh.symm
    exact hn hn1

/-- For finite nontrivial groups $N$ and $H$ with fixed-point-free action $\varphi$, the Frobenius
kernel of `(SemidirectProduct.inr : H →* N ⋊[φ] H).range` is the left factor
`(SemidirectProduct.inl : N →* N ⋊[φ] H).range`. -/
theorem frobeniusKernelSubgroup_range_inr [Finite N] [Finite H] [Nontrivial N] [Nontrivial H]
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    @TauCeti.frobeniusKernelSubgroup (N ⋊[φ] H) _
      (Finite.of_equiv (N × H) equivProd.symm) _
      (isFrobeniusComplement_range_inr hfpf).isTISubgroup =
      (inl : N →* N ⋊[φ] H).range := by
  let _ : Finite (N ⋊[φ] H) := Finite.of_equiv (N × H) equivProd.symm
  exact TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' _ isComplement'_range_inl_range_inr

/-- An external semidirect product $N \rtimes_\varphi H$ of finite nontrivial groups with
fixed-point-free action is a Frobenius group. -/
theorem isFrobeniusGroup_of_fixedPointFree [Finite N] [Finite H] [Nontrivial N] [Nontrivial H]
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    Group.IsFrobeniusGroup (N ⋊[φ] H) :=
  ⟨Finite.of_equiv (N × H) equivProd.symm, _, isFrobeniusComplement_range_inr hfpf⟩

/-- If $H$ acts fixed-point-freely on $N$ via $\varphi$ with $N, H$ finite, then $|H|$ divides
$|N| - 1$. -/
theorem card_dvd_card_sub_one_of_fixedPointFree [Finite N] [Finite H]
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (φ h)) :
    Nat.card H ∣ Nat.card N - 1 := by
  let _ : Finite (N ⋊[φ] H) := Finite.of_equiv (N × H) equivProd.symm
  have hTI : TauCeti.IsTISubgroup (inr : H →* N ⋊[φ] H).range := isTISubgroup_range_inr hfpf
  have hdvd := TauCeti.card_dvd_card_frobeniusKernelSubgroup_sub_one hTI
  have hker : TauCeti.frobeniusKernelSubgroup hTI = (inl : N →* N ⋊[φ] H).range :=
    TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hTI isComplement'_range_inl_range_inr
  have hcardH : Nat.card (inr : H →* N ⋊[φ] H).range = Nat.card H :=
    Nat.card_congr (MonoidHom.ofInjective (f := (inr : H →* N ⋊[φ] H))
      inr_injective).toEquiv.symm
  have hcardN : Nat.card (inl : N →* N ⋊[φ] H).range = Nat.card N :=
    Nat.card_congr (MonoidHom.ofInjective (f := (inl : N →* N ⋊[φ] H))
      inl_injective).toEquiv.symm
  rwa [hker, hcardH, hcardN] at hdvd

end SemidirectProduct

end SemidirectCharacterization

/-! ### 3. Subgroup Trichotomy and Complement-Order Divisibility -/

section SubgroupTrichotomy

namespace TauCeti.IsFrobeniusComplement

variable {G : Type*} [Group G]

/-- **Subgroup trichotomy (Frobenius subgroup theorem)**: for any Frobenius complement $M \le G$
in a finite group $G$ with Frobenius kernel $N$, every subgroup $K \le G$ satisfies one of three
alternatives:
1. $K \le N$;
2. $K \cap N = \bot$; or
3. $K$ is itself a Frobenius group with Frobenius kernel $N \cap K$ (realized via a complement
   $H \le K$). -/
theorem subgroup_trichotomy [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) (K : Subgroup G) :
    K ≤ TauCeti.frobeniusKernelSubgroup hM.isTISubgroup ∨
      Disjoint K (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup) ∨
      ∃ (H : Subgroup K) (hH : TauCeti.IsFrobeniusComplement H),
        TauCeti.frobeniusKernelSubgroup hH.isTISubgroup =
          (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup).subgroupOf K := by
  by_cases hle : K ≤ TauCeti.frobeniusKernelSubgroup hM.isTISubgroup
  · exact Or.inl hle
  by_cases hdisj : Disjoint K (TauCeti.frobeniusKernelSubgroup hM.isTISubgroup)
  · exact Or.inr (Or.inl hdisj)
  right; right
  set N := TauCeti.frobeniusKernelSubgroup hM.isTISubgroup
  have hN_norm : N.Normal := TauCeti.frobeniusKernelSubgroup_normal hM.isTISubgroup
  let NK : Subgroup K := N.subgroupOf K
  have hNK_norm : NK.Normal := inferInstance
  have hNK_ne_bot : NK ≠ ⊥ := by
    intro hbot
    apply hdisj
    refine Subgroup.disjoint_def.mpr fun {x} hxK hxN ↦ ?_
    have hmem : (⟨x, hxK⟩ : K) ∈ NK := hxN
    exact congrArg (fun z : K ↦ (z : G)) (Subgroup.mem_bot.mp (hbot ▸ hmem))
  have hNK_ne_top : NK ≠ ⊤ := by
    intro htop
    apply hle
    intro k hk
    have hmem : (⟨k, hk⟩ : K) ∈ NK := htop ▸ Subgroup.mem_top _
    exact hmem
  have hdvd_N : Nat.card NK ∣ Nat.card N :=
    Subgroup.card_comap_dvd_of_injective N K.subtype Subtype.coe_injective
  have hdvd_M : NK.index ∣ Nat.card M := by
    let f : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
    have hker : f.ker = NK := by
      ext k
      simp only [f, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.coe_subtype]
      exact Subgroup.mem_subgroupOf.symm
    have e : K ⧸ NK ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange f)
    have hidx : NK.index = Nat.card f.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr e.toEquiv
    have hq_card : Nat.card (G ⧸ N) = Nat.card M := by
      rw [← Subgroup.index_eq_card]
      exact (TauCeti.frobeniusKernel_isComplement' hM.isTISubgroup).symm.index_eq_card
    rw [hidx, ← hq_card]
    exact Subgroup.card_subgroup_dvd_card f.range
  have hcop : Nat.Coprime (Nat.card NK) NK.index :=
    (TauCeti.coprime_card_card_frobeniusKernelSubgroup hM.isTISubgroup).symm.coprime_dvd_left
      hdvd_N |>.coprime_dvd_right hdvd_M
  obtain ⟨H, hNH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    apply hNK_ne_top
    simpa [hbot] using hNH.sup_eq_top
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    apply hNK_ne_bot
    simpa [htop] using disjoint_iff.mp hNH.disjoint
  have hfpf : ∀ h : H, h ≠ 1 →
      MonoidHom.FixedPointFree (MulAut.conjNormal (h : K) : MulAut NK) := by
    intro h hh1 n hn
    by_contra hn1
    have hnG : ((n : K) : G) ∈ TauCeti.frobeniusKernel M :=
      TauCeti.coe_frobeniusKernelSubgroup hM.isTISubgroup ▸ n.property
    have hnG1 : ((n : K) : G) ≠ 1 := fun h1 ↦ hn1 (Subtype.ext (Subtype.ext h1))
    have hconj : ((h : K) : G) * ((n : K) : G) * ((h : K) : G)⁻¹ = ((n : K) : G) := by
      have hk := (MulAut.conjNormal_apply (h : K) n).symm.trans (congrArg Subtype.val hn)
      exact congrArg Subtype.val hk
    have hhK : ((h : K) : G) ∈ TauCeti.frobeniusKernel M :=
      hM.isTISubgroup.mem_frobeniusKernel_of_conj_eq_self hnG hnG1 hconj
    have hhNK : (h : K) ∈ NK := by
      change ((h : K) : G) ∈ N
      rw [← SetLike.mem_coe, TauCeti.coe_frobeniusKernelSubgroup hM.isTISubgroup]
      exact hhK
    have hh_one : (h : K) = 1 := Subgroup.disjoint_def.mp hNH.disjoint hhNK h.property
    exact hh1 (Subtype.ext hh_one)
  have hH := TauCeti.isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree hNH.sup_eq_top
    hH_ne_bot hH_ne_top hfpf
  exact ⟨H, hH, TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hH.isTISubgroup hNH⟩

end TauCeti.IsFrobeniusComplement

namespace Subgroup

variable {G : Type*} [Group G]

/-- Bundled subgroup trichotomy for a Frobenius kernel $N \le G$ of a finite group $G$: every
subgroup $K \le G$ satisfies $K \le N$, $K \cap N = \bot$, or $K$ is a Frobenius group with
Frobenius kernel $N \cap K$. -/
theorem IsFrobeniusKernel.subgroup_trichotomy [Finite G] {N : Subgroup G}
    (hN : N.IsFrobeniusKernel) (K : Subgroup G) :
    K ≤ N ∨ Disjoint K N ∨ ((N.subgroupOf K).IsFrobeniusKernel ∧ Group.IsFrobeniusGroup K) := by
  obtain ⟨M, hM, rfl⟩ := hN
  rcases hM.subgroup_trichotomy K with hle | hdisj | ⟨H, hH, heq⟩
  · exact Or.inl hle
  · exact Or.inr (Or.inl hdisj)
  · exact Or.inr (Or.inr ⟨⟨H, hH, heq⟩, ⟨inferInstance, H, hH⟩⟩)

/-- Every complement $H \le G$ to a Frobenius kernel $N \le G$ satisfies $|H| \mid |N| - 1$. -/
theorem IsFrobeniusKernel.card_dvd_sub_one [Finite G] {N H : Subgroup G}
    (hN : N.IsFrobeniusKernel) (hNH : N.IsComplement' H) :
    Nat.card H ∣ Nat.card N - 1 := by
  obtain ⟨M, hM, rfl⟩ := hN
  have hM_card : Nat.card M = Nat.card H := by
    rw [← hNH.symm.index_eq_card]
    exact (TauCeti.frobeniusKernel_isComplement' hM.isTISubgroup).symm.index_eq_card.symm
  rw [← hM_card]
  exact TauCeti.card_dvd_card_frobeniusKernelSubgroup_sub_one hM.isTISubgroup

end Subgroup

end SubgroupTrichotomy

/-! ### 4. Order-6 Separation Witnesses -/

namespace Group

/-- Negative non-Frobenius witness: the finite nontrivial abelian group `Multiplicative (ZMod 6)`
of order $6$ is not a Frobenius group. -/
theorem not_isFrobeniusGroup_multiplicative_zmod_six :
    ¬ IsFrobeniusGroup (Multiplicative (ZMod 6)) :=
  not_isFrobeniusGroup_of_isMulCommutative (Multiplicative (ZMod 6))

/-- Positive order-$6$ contrast witness: the symmetric group $S_3$ (`Equiv.Perm (Fin 3)`) is a
Frobenius group. -/
theorem isFrobeniusGroup_perm_fin_three :
    IsFrobeniusGroup (Equiv.Perm (Fin 3)) :=
  ⟨inferInstance, _, TauCeti.isFrobeniusComplement_stabilizer_perm_fin_three (0 : Fin 3)⟩

end Group

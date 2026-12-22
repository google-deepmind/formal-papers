module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinFour.Alternating
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Residuals, the Upper $p$-Series, $p$-Nilpotent Groups, and $p$-Length

This module develops the $\pi$-residual $O^\pi(G)$, Sylow generation of $O^{p'}(G)$, Hall and
Higman's upper $p$-series $O_n^{(p)}(G)$, characterizations of finite $p$-nilpotent groups and
abelian Sylow $p$-subgroups, $p$-solvability and $p$-length at most $1$, the
commutator–$p'$-residual squeeze theorems for $[G, G] \sqcup O^{p'}(G)$, and `[Nontrivial]`
separation witnesses on $\mathrm{Sym}(3)$, $Q_8$, $\mathrm{Sym}(4)$, and $A_5$.

## Main declarations

- `Subgroup.piResidual`, `MulEquiv.map_piResidual`, `Subgroup.piResidual_le_iff_isPiGroup_quotient`,
  `Subgroup.piResidual_compl_singleton_eq_iSup_sylow`,
  `Subgroup.piResidual_compl_singleton_eq_closure_isPGroup`: $\pi$-residuals and Sylow generation.
- `Subgroup.upperPSeries`, `Subgroup.upperPSeries_one`, `Subgroup.upperPSeries_two`,
  `Subgroup.upperPSeries_three`, `MulEquiv.map_upperPSeries`, `Subgroup.upperPSeries_mono`,
  `Subgroup.isPGroup_upperPSeries_two_quotient_piCore`: the upper $p$-series $O_n^{(p)}(G)$.
- `Group.IsPNilpotent`, `Group.isPNilpotent_tfae`, `Group.IsPNilpotent.subgroup`,
  `Group.isPNilpotent_and_forall_sylow_isMulCommutative_iff_commutator_le_piCore`: $p$-nilpotency,
  normal $p$-complements, and abelian Sylow $p$-subgroups.
- `Group.IsPSolvable`, `Group.IsPLengthAtMostOne`,
  `Subgroup.commutator_sup_piResidual_le_upperPSeries_two_iff`,
  `Subgroup.commutator_sup_piResidual_le_pCore_iff`: $p$-solvability, $p$-length at most $1$, and
  commutator–$p'$-residual squeeze theorems.
-/

public section

open scoped Pointwise IsMulCommutative

private lemma eq_bot_of_subsingleton_subgroup {G : Type*} [Group G] {H : Subgroup G}
    (h : Subsingleton H) : H = ⊥ :=
  eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr (congrArg Subtype.val (h.elim ⟨y, hy⟩ 1))

private lemma comap_mk'_congr {G : Type*} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (heq : H₁ = H₂) (F : ∀ (N : Subgroup G) [N.Normal], Subgroup (G ⧸ N)) :
    (F H₁).comap (QuotientGroup.mk' H₁) = (F H₂).comap (QuotientGroup.mk' H₂) := by subst heq; rfl

private lemma map_mk'_eq_top_of_sup_eq_top {G : Type*} [Group G] {N P : Subgroup G} [N.Normal]
    (h : N ⊔ P = ⊤) : P.map (QuotientGroup.mk' N) = ⊤ := by
  have hc : (P.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = ⊤ := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm, h]
  rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)
    (P.map (QuotientGroup.mk' N)), hc, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]

private lemma mem_iff_apply_mem_of_map_eq {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    {K : Subgroup A} {L : Subgroup B} (hKL : K.map (e : A →* B) = L) (a : A) :
    a ∈ K ↔ e a ∈ L := by
  rw [← hKL]; exact ⟨fun h ↦ Subgroup.mem_map_of_mem (e : A →* B) h,
    fun h ↦ by obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp h; exact e.injective hxe ▸ hx⟩

private lemma map_equiv_eq_top_iff {A B : Type*} [Group A] [Group B] (e : A ≃* B) (K : Subgroup A) :
    K.map (e : A →* B) = ⊤ ↔ K = ⊤ :=
  ⟨fun h ↦ by rw [← Subgroup.comap_map_eq_self_of_injective (f := (e : A →* B)) e.injective K,
      h, Subgroup.comap_top],
   fun h ↦ by rw [h, Subgroup.map_top, MonoidHom.range_eq_top.mpr e.surjective]⟩

/-! ### 1. The $\pi$-residual $O^\pi(G)$ and Sylow generation of $O^{p'}(G)$ -/

namespace Subgroup

/-- The *$\pi$-residual* $O^\pi(G) = \bigcap \{N \trianglelefteq G \mid G/N \text{ is }\pi\}$. -/
def piResidual (π : Set ℕ) (G : Type*) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | ∃ (_ : N.Normal), IsPiGroup π (G ⧸ N)}

/-- Definitional expansion of `Subgroup.piResidual`. -/
theorem piResidual_def (π : Set ℕ) (G : Type*) [Group G] :
    piResidual π G = sInf {N : Subgroup G | ∃ (_ : N.Normal), IsPiGroup π (G ⧸ N)} := by rfl

section PiResidual

variable {π : Set ℕ} {G G' : Type*} [Group G] [Group G']

/-- For any normal subgroup $N \trianglelefteq G$ with $G / N$ a $\pi$-group, $O^\pi(G) \le N$. -/
theorem piResidual_le_of_isPiGroup_quotient {N : Subgroup G} [hN : N.Normal]
    (hQ : IsPiGroup π (G ⧸ N)) : piResidual π G ≤ N := sInf_le ⟨hN, hQ⟩

private lemma map_piResidual_le (π : Set ℕ) (e : G ≃* G') :
    (piResidual π G).map (e : G →* G') ≤ piResidual π G' := by
  rw [piResidual_def π G', le_sInf_iff]; rintro N' ⟨hN', hQ'⟩
  have : (N'.comap (e : G →* G')).Normal := hN'.comap _
  have hker : ((QuotientGroup.mk' N').comp (e : G →* G')).ker = N'.comap (e : G →* G') := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let qEquiv : G ⧸ N'.comap (e : G →* G') ≃* G' ⧸ N' :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        ((QuotientGroup.mk'_surjective N').comp e.surjective))
  exact map_le_iff_le_comap.mpr (piResidual_le_of_isPiGroup_quotient (hQ'.of_equiv qEquiv.symm))

end PiResidual

end Subgroup

namespace MulEquiv

/-- Group isomorphisms preserve the $\pi$-residual: $e(O^\pi(G)) = O^\pi(G')$. -/
@[simp, grind =]
theorem map_piResidual {G G' : Type*} [Group G] [Group G'] (π : Set ℕ) (e : G ≃* G') :
    (Subgroup.piResidual π G).map (e : G →* G') = Subgroup.piResidual π G' :=
  le_antisymm (Subgroup.map_piResidual_le π e) <| calc
    Subgroup.piResidual π G' =
        ((Subgroup.piResidual π G').map (e.symm : G' →* G)).map (e : G →* G') := by
      simp [Subgroup.map_map]
    _ ≤ (Subgroup.piResidual π G).map (e : G →* G') :=
      Subgroup.map_mono (Subgroup.map_piResidual_le π e.symm)

end MulEquiv

namespace Subgroup

section PiResidual

variable {π : Set ℕ} {G G' : Type*} [Group G] [Group G']

variable (π G) in
/-- The $\pi$-residual $O^\pi(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicPiResidual : (piResidual π G).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_piResidual π

variable (π G) in
/-- The $\pi$-residual $O^\pi(G)$ is a normal subgroup of $G$. -/
instance instNormalPiResidual : (piResidual π G).Normal := normal_of_characteristic _

variable [Finite G]

variable (π G) in
/-- In a finite group $G$, the quotient $G / O^\pi(G)$ by the $\pi$-residual is a $\pi$-group. -/
theorem isPiGroup_quotient_piResidual : IsPiGroup π (G ⧸ piResidual π G) := by
  let S : Set (Subgroup G) := {N : Subgroup G | ∃ (_ : N.Normal), IsPiGroup π (G ⧸ N)}
  let Q : S → Type _ := fun N ↦ @HasQuotient.Quotient G (Subgroup G) _ N.val
  let instGrp : ∀ N : S, Group (Q N) :=
      fun N ↦ @QuotientGroup.Quotient.group G _ N.val N.property.choose
  let δ : G →* ∀ N : S, Q N := MonoidHom.pi fun N ↦ @QuotientGroup.mk' G _ N.val N.property.choose
  have hker : δ.ker = piResidual π G := by
    ext g; rw [MonoidHom.mem_ker, piResidual_def, mem_sInf]
    exact ⟨fun hg N hN ↦ (@QuotientGroup.eq_one_iff G _ N hN.choose g).mp (congrFun hg ⟨N, hN⟩),
      fun hg ↦ funext fun ⟨N, hN⟩ ↦ (@QuotientGroup.eq_one_iff G _ N hN.choose g).mpr (hg N hN)⟩
  have hprod : IsPiGroup π (∀ N : S, Q N) := IsPiGroup.pi fun N ↦ N.property.choose_spec
  exact ((hprod.of_injective δ.range.subtype δ.range.subtype_injective).of_equiv
    (QuotientGroup.quotientKerEquivRange δ).symm).of_equiv (QuotientGroup.quotientMulEquivOfEq hker)

/-- In finite $G$ with $N \trianglelefteq G$, $O^\pi(G) \le N$ iff $G / N$ is a $\pi$-group. -/
@[simp, grind =]
theorem piResidual_le_iff_isPiGroup_quotient {N : Subgroup G} [N.Normal] :
    piResidual π G ≤ N ↔ IsPiGroup π (G ⧸ N) := by
  refine ⟨fun hle ↦ ?_, piResidual_le_of_isPiGroup_quotient⟩
  let φ : G ⧸ piResidual π G →* G ⧸ N :=
    QuotientGroup.map (piResidual π G) N (MonoidHom.id G) (show piResidual π G ≤ _ from hle)
  refine (isPiGroup_quotient_piResidual π G).of_surjective φ fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact ⟨QuotientGroup.mk' (piResidual π G) g, rfl⟩

/-- In a finite group $G$, $O^\pi(G) = \bot$ if and only if $G$ is a $\pi$-group. -/
@[simp, grind =]
theorem piResidual_eq_bot_iff : piResidual π G = ⊥ ↔ IsPiGroup π G := by
  rw [← le_bot_iff, piResidual_le_iff_isPiGroup_quotient]
  exact (QuotientGroup.quotientBot (G := G)).isPiGroup_congr

/-- **Sylow generation of $O^{p'}(G)$**: $O^{p'}(G) = \bigvee_{P \in \mathrm{Syl}_p(G)} P$. -/
theorem piResidual_compl_singleton_eq_iSup_sylow {p : ℕ} (hp : p.Prime) :
    piResidual ({p}ᶜ : Set ℕ) G = ⨆ P : Sylow p G, (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Subgroup G := ⨆ P : Sylow p G, (P : Subgroup G)
  have : S.Normal := ⟨fun x hx g ↦ by
    have hmap : S.map (MulAut.conj g).toMonoidHom ≤ S := map_le_iff_le_comap.mpr
      (iSup_le fun P ↦ map_le_iff_le_comap.mp (le_iSup_of_le (g • P) le_rfl))
    exact hmap (mem_map_of_mem (MulAut.conj g).toMonoidHom hx)⟩
  apply le_antisymm
  · obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    have hdvd := index_dvd_of_le (le_iSup (fun P : Sylow p G ↦ (P : Subgroup G)) P₀)
    refine piResidual_le_of_isPiGroup_quotient
      (isPiGroup_iff_prime_dvd_card.mpr fun q _ hqdvd hqp ↦ P₀.not_dvd_index ?_)
    rw [← index_eq_card, Set.mem_singleton_iff.mp hqp] at hqdvd; exact hqdvd.trans hdvd
  · refine iSup_le fun P ↦ ?_
    let q := QuotientGroup.mk' (piResidual ({p}ᶜ : Set ℕ) G)
    have hbot := eq_bot_of_subsingleton_subgroup <|
      IsPiGroup.subsingleton_of_disjoint disjoint_compl_right
        ((isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).map q)
        ((isPiGroup_quotient_piResidual ({p}ᶜ : Set ℕ) G).to_subgroup _)
    rwa [map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- **Elementwise $p$-element generation of $O^{p'}(G)$** for finite $G$ and prime $p$. -/
theorem piResidual_compl_singleton_eq_closure_isPGroup {p : ℕ} (hp : p.Prime) :
    piResidual ({p}ᶜ : Set ℕ) G = closure {g : G | IsPGroup p (zpowers g)} := by
  have : Fact p.Prime := ⟨hp⟩
  rw [piResidual_compl_singleton_eq_iSup_sylow hp]
  refine le_antisymm
    (iSup_le fun P _ hg ↦ subset_closure (P.isPGroup.to_le (zpowers_le.mpr hg)))
    ((closure_le _).mpr fun g hg ↦ ?_)
  obtain ⟨P, hP⟩ := hg.exists_le_sylow
  exact (le_iSup (fun Q : Sylow p G ↦ (Q : Subgroup G)) P) (hP (mem_zpowers g))

end PiResidual

/-! ### 2. The upper $p$-series $O_n^{(p)}(G)$ -/

private def upperPSeriesAux (p : ℕ) (G : Type*) [Group G] : ℕ → {H : Subgroup G // H.Normal}
  | 0 => ⟨⊥, inferInstance⟩
  | n + 1 =>
    let prev := upperPSeriesAux p G n; have : prev.val.Normal := prev.property
    let q := QuotientGroup.mk' prev.val
    if n % 2 = 0 then ⟨(piCore ({p}ᶜ : Set ℕ) (G ⧸ prev.val)).comap q, inferInstance⟩
    else ⟨(pCore p (G ⧸ prev.val)).comap q, inferInstance⟩

/-- The *upper $p$-series* $O_n^{(p)}(G)$, alternating $O_{p'}$ and $O_p$ in quotients. -/
def upperPSeries (p : ℕ) (G : Type*) [Group G] (n : ℕ) : Subgroup G := (upperPSeriesAux p G n).val

/-- Every term $O_n^{(p)}(G)$ of the upper $p$-series is a normal subgroup of $G$. -/
instance instNormalUpperPSeries (p : ℕ) (G : Type*) [Group G] (n : ℕ) :
    (upperPSeries p G n).Normal := (upperPSeriesAux p G n).property

/-- Zeroth term of the upper $p$-series: $O_0^{(p)}(G) = \bot$. -/
@[simp, grind =]
theorem upperPSeries_zero (p : ℕ) (G : Type*) [Group G] : upperPSeries p G 0 = ⊥ := by rfl

/-- Recursive step of `Subgroup.upperPSeries`. -/
theorem upperPSeries_succ (p : ℕ) (G : Type*) [Group G] (n : ℕ) :
    upperPSeries p G (n + 1) =
      if n % 2 = 0 then
        (piCore ({p}ᶜ : Set ℕ) (G ⧸ upperPSeries p G n)).comap
          (QuotientGroup.mk' (upperPSeries p G n))
      else
        (pCore p (G ⧸ upperPSeries p G n)).comap (QuotientGroup.mk' (upperPSeries p G n)) := by
  by_cases h : n % 2 = 0 <;> (simp only [upperPSeries, upperPSeriesAux, h, ↓reduceIte]; rfl)

/-- First term of the upper $p$-series: $O_1^{(p)}(G) = O_{p'}(G)$. -/
@[simp, grind =]
theorem upperPSeries_one (p : ℕ) (G : Type*) [Group G] :
    upperPSeries p G 1 = piCore ({p}ᶜ : Set ℕ) G := by
  rw [upperPSeries_succ]; simp only [Nat.zero_mod, ↓reduceIte]
  rw [comap_mk'_congr (upperPSeries_zero p G) (fun N _ ↦ piCore ({p}ᶜ : Set ℕ) (G ⧸ N))]
  have hmap := (QuotientGroup.quotientBot (G := G)).symm.map_piCore ({p}ᶜ : Set ℕ)
  change (piCore ({p}ᶜ : Set ℕ) G).map (QuotientGroup.mk' (⊥ : Subgroup G)) = _ at hmap
  rw [← hmap, comap_map_eq, QuotientGroup.ker_mk', sup_bot_eq]

/-- Second term $O_{p',p}(G) = O_2^{(p)}(G)$ as the preimage of $O_p(G / O_{p'}(G))$. -/
theorem upperPSeries_two (p : ℕ) (G : Type*) [Group G] :
    upperPSeries p G 2 =
      (pCore p (G ⧸ piCore ({p}ᶜ : Set ℕ) G)).comap
        (QuotientGroup.mk' (piCore ({p}ᶜ : Set ℕ) G)) := by
  rw [upperPSeries_succ]; simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
  exact comap_mk'_congr (upperPSeries_one p G) (fun N _ ↦ pCore p (G ⧸ N))

/-- Third term $O_{p',p,p'}(G) = O_3^{(p)}(G)$ as the preimage of $O_{p'}(G / O_{p',p}(G))$. -/
theorem upperPSeries_three (p : ℕ) (G : Type*) [Group G] :
    upperPSeries p G 3 =
      (piCore ({p}ᶜ : Set ℕ) (G ⧸ upperPSeries p G 2)).comap
        (QuotientGroup.mk' (upperPSeries p G 2)) := by rw [upperPSeries_succ]; simp

end Subgroup

namespace MulEquiv

/-- Group isomorphisms preserve every term of the upper $p$-series. -/
@[simp, grind =]
theorem map_upperPSeries {G G' : Type*} [Group G] [Group G'] (p : ℕ) (e : G ≃* G') (n : ℕ) :
    (Subgroup.upperPSeries p G n).map (e : G →* G') = Subgroup.upperPSeries p G' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let N := Subgroup.upperPSeries p G n; let N' := Subgroup.upperPSeries p G' n
    let qe : G ⧸ N ≃* G' ⧸ N' := QuotientGroup.congr N N' e ih
    have hcomm : ∀ g : G, qe (QuotientGroup.mk' N g) = QuotientGroup.mk' N' (e g) := fun _ ↦ rfl
    rw [Subgroup.upperPSeries_succ, Subgroup.upperPSeries_succ]; split_ifs
    · ext y; obtain ⟨x, rfl⟩ := e.surjective y
      rw [← mem_iff_apply_mem_of_map_eq e rfl, Subgroup.mem_comap, Subgroup.mem_comap, ← hcomm x]
      exact mem_iff_apply_mem_of_map_eq qe (qe.map_piCore ({p}ᶜ : Set ℕ)) _
    · ext y; obtain ⟨x, rfl⟩ := e.surjective y
      rw [← mem_iff_apply_mem_of_map_eq e rfl, Subgroup.mem_comap, Subgroup.mem_comap, ← hcomm x]
      exact mem_iff_apply_mem_of_map_eq qe (qe.map_pCore p) _

end MulEquiv

namespace Subgroup

section UpperPSeries

variable {p : ℕ} {G G' : Type*} [Group G] [Group G']

variable (p G) in
/-- Every term $O_n^{(p)}(G)$ of the upper $p$-series is a characteristic subgroup of $G$. -/
instance instCharacteristicUpperPSeries (n : ℕ) : (upperPSeries p G n).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_upperPSeries p n

variable (p G) in
/-- The upper $p$-series $n \mapsto O_n^{(p)}(G)$ is monotone increasing. -/
theorem upperPSeries_mono : Monotone (upperPSeries p G) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_; rw [upperPSeries_succ]; split_ifs <;>
    exact (QuotientGroup.ker_mk' (upperPSeries p G n)).symm.le.trans (MonoidHom.ker_le_comap _ _)

/-- For $N \trianglelefteq G$, $N \le O_{p',p}(G)$ iff $N O_{p'}(G) / O_{p'}(G)$ is a $p$-group. -/
@[simp, grind =]
theorem le_upperPSeries_two_iff_of_normal {N : Subgroup G} [N.Normal] :
    N ≤ upperPSeries p G 2 ↔ IsPGroup p (N.map (QuotientGroup.mk' (piCore ({p}ᶜ : Set ℕ) G))) := by
  let O := piCore ({p}ᶜ : Set ℕ) G
  have : (N.map (QuotientGroup.mk' O)).Normal := Normal.map ‹_› _ (QuotientGroup.mk'_surjective O)
  rw [upperPSeries_two, ← map_le_iff_le_comap, le_pCore_iff_of_normal]

variable (p G) in
/-- The factor $O_{p',p}(G) / O_{p'}(G)$ of the upper $p$-series is a $p$-group. -/
theorem isPGroup_upperPSeries_two_quotient_piCore :
    IsPGroup p
      (↥(upperPSeries p G 2) ⧸ (piCore ({p}ᶜ : Set ℕ) G).subgroupOf (upperPSeries p G 2)) := by
  let O := piCore ({p}ᶜ : Set ℕ) G; let U := upperPSeries p G 2
  let f : U →* G ⧸ O := (QuotientGroup.mk' O).comp U.subtype
  have hker : f.ker = O.subgroupOf U := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  have hrange : f.range = pCore p (G ⧸ O) := by
    rw [MonoidHom.range_comp, range_subtype, show U = _ from upperPSeries_two p G,
      map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O)]
  exact (hrange ▸ isPGroup_pCore p (G ⧸ O)).of_equiv ((QuotientGroup.quotientMulEquivOfEq
    hker.symm).trans (QuotientGroup.quotientKerEquivRange f)).symm

variable [Finite G]

/-- For $N \trianglelefteq G$, $N \le O_{p',p,p'}(G)$ iff $N O_{p',p}(G)/O_{p',p}(G)$ is $p'$. -/
@[simp, grind =]
theorem le_upperPSeries_three_iff_of_normal {N : Subgroup G} [N.Normal] :
    N ≤ upperPSeries p G 3 ↔
      IsPiGroup ({p}ᶜ : Set ℕ) (N.map (QuotientGroup.mk' (upperPSeries p G 2))) := by
  let U := upperPSeries p G 2
  have : (N.map (QuotientGroup.mk' U)).Normal := Normal.map ‹_› _ (QuotientGroup.mk'_surjective U)
  rw [upperPSeries_three, ← map_le_iff_le_comap, le_piCore_iff_of_normal]

/-- In a finite group $G$, $G / O_{p',p}(G)$ is a $p'$-group iff $O_{p',p,p'}(G) = \top$. -/
theorem isPiGroup_quotient_upperPSeries_two_iff :
    IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ upperPSeries p G 2) ↔ upperPSeries p G 3 = ⊤ := by
  rw [← top_le_iff, le_upperPSeries_three_iff_of_normal, map_top,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (upperPSeries p G 2))]
  exact topEquiv.symm.isPiGroup_congr

end UpperPSeries

end Subgroup

/-! ### 3. $p$-Nilpotent groups, normal $p$-complements, and abelian Sylow $p$-subgroups -/

namespace Group

/-- A group $G$ is *$p$-nilpotent* (`Group.IsPNilpotent p G`) if $O_{p',p}(G) = \top$. -/
def IsPNilpotent (p : ℕ) (G : Type*) [Group G] : Prop := Subgroup.upperPSeries p G 2 = ⊤

/-- Definitional expansion of `Group.IsPNilpotent`. -/
theorem isPNilpotent_def (p : ℕ) (G : Type*) [Group G] :
    IsPNilpotent p G = (Subgroup.upperPSeries p G 2 = ⊤) := by rfl

/-- Characterization of `Group.IsPNilpotent` as $O_{p',p}(G) = \top$. -/
@[simp, grind =]
theorem isPNilpotent_iff (p : ℕ) (G : Type*) [Group G] :
    IsPNilpotent p G ↔ Subgroup.upperPSeries p G 2 = ⊤ := Iff.rfl

section PNilpotent

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- In any group $G$, $G$ is $p$-nilpotent if and only if $G / O_{p'}(G)$ is a $p$-group. -/
theorem isPNilpotent_iff_isPGroup_quotient_piCore :
    IsPNilpotent p G ↔ IsPGroup p (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  rw [isPNilpotent_iff, Subgroup.upperPSeries_two, ← top_le_iff, ← Subgroup.map_le_iff_le_comap,
    Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective O), top_le_iff,
    Subgroup.pCore_eq_top_iff]

/-- Surjective group homomorphisms preserve $p$-nilpotency. -/
theorem IsPNilpotent.of_surjective (hG : IsPNilpotent p G) (f : G →* H)
    (hf : Function.Surjective f) : IsPNilpotent p H := by
  rw [isPNilpotent_iff_isPGroup_quotient_piCore] at hG ⊢
  let OG := Subgroup.piCore ({p}ᶜ : Set ℕ) G; let OH := Subgroup.piCore ({p}ᶜ : Set ℕ) H
  have hmap : OG.map f ≤ OH := by
    rw [Subgroup.map_le_iff_le_comap, show OG = Subgroup.piCore ({p}ᶜ : Set ℕ) G from rfl,
      Subgroup.piCore_def, sSup_le_iff]
    rintro N ⟨hNnorm, hNpi⟩; have : (N.map f).Normal := hNnorm.map f hf
    exact Subgroup.map_le_iff_le_comap.mp (Subgroup.le_piCore_of_isPiGroup (hNpi.map f))
  have hker : OG ≤ ((QuotientGroup.mk' OH).comp f).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← Subgroup.map_le_iff_le_comap]; exact hmap
  refine hG.of_surjective (QuotientGroup.lift OG _ hker) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective OH q; obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' OG x, rfl⟩

/-- Every quotient $G / N$ of a $p$-nilpotent group $G$ is $p$-nilpotent. -/
theorem IsPNilpotent.quotient (hG : IsPNilpotent p G) (N : Subgroup G) [N.Normal] :
    IsPNilpotent p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

end PNilpotent

end Group

namespace MulEquiv

/-- Group isomorphisms preserve $p$-nilpotency. -/
theorem isPNilpotent_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsPNilpotent p G ↔ Group.IsPNilpotent p H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end MulEquiv

namespace Group

section PNilpotent

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

/-- Every subgroup $K$ of a finite $p$-nilpotent group $G$ is $p$-nilpotent. -/
theorem IsPNilpotent.subgroup (hG : IsPNilpotent p G) (K : Subgroup G) : IsPNilpotent p K := by
  rw [isPNilpotent_iff_isPGroup_quotient_piCore] at hG ⊢
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G; let OK := Subgroup.piCore ({p}ᶜ : Set ℕ) K
  let ι : ↥(O.subgroupOf K) →* O := ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hle : O.subgroupOf K ≤ OK := Subgroup.le_piCore_of_isPiGroup
    ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G).of_injective ι fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : O ↦ (z : G)) h)))
  let f : K →* G ⧸ O := (QuotientGroup.mk' O).comp K.subtype
  have hf_ker : f.ker = O.subgroupOf K := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  refine ((hG.to_subgroup f.range).of_equiv ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange f)).symm).of_surjective
      (QuotientGroup.map (O.subgroupOf K) OK (MonoidHom.id K) (show O.subgroupOf K ≤ _ from hle))
      fun q ↦ ?_
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective OK q
  exact ⟨QuotientGroup.mk' (O.subgroupOf K) k, rfl⟩

/-- A normal $p'$-complement to a Sylow $p$-subgroup equals $O_{p'}(G)$, with $G/N$ a $p$-group. -/
theorem eq_piCore_of_normal_of_isComplement'_sylow (hp : p.Prime) {N : Subgroup G} [N.Normal]
    (hN : IsPiGroup ({p}ᶜ : Set ℕ) N) {P : Sylow p G} (hNP : Subgroup.IsComplement' N P) :
    N = Subgroup.piCore ({p}ᶜ : Set ℕ) G ∧ IsPGroup p (G ⧸ N) := by
  have : Fact p.Prime := ⟨hp⟩
  have hQN : IsPGroup p (G ⧸ N) := by
    have h1 := P.isPGroup.map (QuotientGroup.mk' N)
    rw [map_mk'_eq_top_of_sup_eq_top hNP.sup_eq_top] at h1; exact h1.of_equiv Subgroup.topEquiv
  refine ⟨le_antisymm (Subgroup.le_piCore_of_isPiGroup hN) ?_, hQN⟩
  have hbot := eq_bot_of_subsingleton_subgroup <|
    IsPiGroup.subsingleton_of_disjoint disjoint_compl_left
      ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G).map (QuotientGroup.mk' N))
      ((isPiGroup_singleton_iff_isPGroup.mpr hQN).to_subgroup _)
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- **Four-way characterization of finite $p$-nilpotent groups** at a prime $p$. -/
theorem isPNilpotent_tfae (hp : p.Prime) :
    List.TFAE
      [IsPNilpotent p G, IsPGroup p (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G),
       (Subgroup.piCore ({p}ᶜ : Set ℕ) G).IsHallPiSubgroup ({p}ᶜ : Set ℕ),
       ∃ N : Subgroup G, N.Normal ∧ IsPiGroup ({p}ᶜ : Set ℕ) N ∧
         ∀ P : Sylow p G, Subgroup.IsComplement' N (P : Subgroup G)] := by
  have : Fact p.Prime := ⟨hp⟩
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  tfae_have 1 ↔ 2 := isPNilpotent_iff_isPGroup_quotient_piCore
  tfae_have 2 → 3 := fun hQ ↦ by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G, fun q hq hqp hdvd ↦ hqp ?_⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ; rw [O.index_eq_card, hk] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
  tfae_have 3 → 4 := fun hHall ↦ by
    classical
    refine ⟨O, inferInstance, hHall.isPiGroup, fun P ↦ ?_⟩
    have hP : (P : Subgroup G).IsHallPiSubgroup {p} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
    have hcard : Nat.card O * Nat.card P = Nat.card G := by
      rw [hHall.natCard_eq_prod, hP.natCard_eq_prod]
      have hcompl : (Nat.card G).primeFactors.filter (· ∈ ({p}ᶜ : Set ℕ)) =
          (Nat.card G).primeFactors.filter (fun q ↦ q ∉ ({p} : Set ℕ)) := by ext q; simp
      rw [hcompl, mul_comm, Finset.prod_filter_mul_prod_filter_not]
      exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    exact Subgroup.isComplement'_of_card_mul_and_disjoint hcard
      (IsPiGroup.disjoint_of_disjoint disjoint_compl_left hHall.isPiGroup hP.isPiGroup)
  tfae_have 4 → 2 := by
    rintro ⟨N, hNnorm, hNpi, hcomp⟩; obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    obtain ⟨hNO, hQN⟩ :=
      @eq_piCore_of_normal_of_isComplement'_sylow p G _ _ hp N hNnorm hNpi P₀ (hcomp P₀)
    subst hNO; exact hQN
  tfae_finish

/-- For finite $G$ and prime $p$, $G$ is $p$-nilpotent iff $O_{p'}(G)$ is a Hall $p'$-subgroup. -/
theorem isPNilpotent_iff_isHallPiSubgroup_piCore (hp : p.Prime) :
    IsPNilpotent p G ↔ (Subgroup.piCore ({p}ᶜ : Set ℕ) G).IsHallPiSubgroup ({p}ᶜ : Set ℕ) :=
  (isPNilpotent_tfae (G := G) hp).out 1 3

/-- For finite $G$ and prime $p$, $G$ is $p$-nilpotent iff $G$ has a normal $p$-complement. -/
theorem isPNilpotent_iff_exists_normal_isComplement'_sylow (hp : p.Prime) :
    IsPNilpotent p G ↔ ∃ N : Subgroup G, N.Normal ∧ IsPiGroup ({p}ᶜ : Set ℕ) N ∧
      ∀ P : Sylow p G, Subgroup.IsComplement' N (P : Subgroup G) :=
  (isPNilpotent_tfae (G := G) hp).out 1 4

end PNilpotent

end Group

namespace Sylow

/-- In finite $G$ at prime $p$, all Sylow $p$-subgroups are commutative iff one is commutative. -/
theorem forall_isMulCommutative_iff_exists {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) :
    (∀ P : Sylow p G, IsMulCommutative P) ↔ ∃ P : Sylow p G, IsMulCommutative P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
  refine ⟨fun h ↦ ⟨P₀, h P₀⟩, fun ⟨P, hP⟩ Q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  let e : P ≃* ↥(g • P : Sylow p G) := (MulAut.conj g).subgroupMap (P : Subgroup G)
  exact ⟨⟨fun a b ↦ e.symm.injective (by simp [map_mul, mul_comm'])⟩⟩

end Sylow

namespace Group

section PNilpotent

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

/-- Universal vs existential Sylow commutativity in a finite $p$-nilpotent group. -/
theorem isPNilpotent_and_forall_sylow_isMulCommutative_iff_exists (hp : p.Prime) :
    (IsPNilpotent p G ∧ ∀ P : Sylow p G, IsMulCommutative P) ↔
      (IsPNilpotent p G ∧ ∃ P : Sylow p G, IsMulCommutative P) :=
  and_congr_right' (Sylow.forall_isMulCommutative_iff_exists hp)

/-- $G$ is $p$-nilpotent with abelian Sylow $p$-subgroups iff $[G, G] \le O_{p'}(G)$. -/
theorem isPNilpotent_and_forall_sylow_isMulCommutative_iff_commutator_le_piCore (hp : p.Prime) :
    (IsPNilpotent p G ∧ ∀ P : Sylow p G, IsMulCommutative P) ↔
      commutator G ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  constructor
  · rintro ⟨hG, hPcomm⟩
    obtain ⟨N, hNnorm, hNpi, hcomp⟩ := (isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hG
    obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    obtain ⟨hNO, -⟩ :=
      @eq_piCore_of_normal_of_isComplement'_sylow p G _ _ hp N hNnorm hNpi P₀ (hcomp P₀)
    have hmap := map_mk'_eq_top_of_sup_eq_top
      ((hNO ▸ hcomp P₀ : (Subgroup.piCore ({p}ᶜ : Set ℕ) G).IsComplement' P₀)).sup_eq_top
    have : IsMulCommutative P₀ := hPcomm P₀
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top a)
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top b)
    have hxy : x * y = y * x := congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : P₀) ⟨y, hy⟩)
    rw [← map_mul, hxy, map_mul]
  · intro hQcomm
    let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
    have : IsNilpotent (G ⧸ O) := CommGroup.isNilpotent
    have hbot_hall : (⊥ : Subgroup (G ⧸ O)).IsHallPiSubgroup ({p}ᶜ : Set ℕ) := by
      have h := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p}ᶜ : Set ℕ) (G ⧸ O)
      rwa [Subgroup.piCore_quotient_piCore_eq_bot] at h
    have hQp : IsPGroup p (G ⧸ O) := isPiGroup_singleton_iff_isPGroup.mp <|
      isPiGroup_iff_prime_dvd_card.mpr fun q hq hdvd ↦ by
        by_contra hqp; exact hbot_hall.not_dvd_index hq hqp (Subgroup.index_bot (G := G ⧸ O) ▸ hdvd)
    refine ⟨isPNilpotent_iff_isPGroup_quotient_piCore.mpr hQp, fun P ↦ ?_⟩
    let φ : P →* G ⧸ O := (QuotientGroup.mk' O).comp (P : Subgroup G).subtype
    have hdisj : Disjoint O (P : Subgroup G) := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
      (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G) (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup)
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      have hφ1 : φ (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
      have hmem : ((a * b⁻¹ : P) : G) ∈ O := (QuotientGroup.eq_one_iff _).mp hφ1
      exact mul_inv_eq_one.mp (Subtype.ext (Subgroup.disjoint_def.mp hdisj hmem (a * b⁻¹).property))
    exact ⟨⟨fun a b ↦ hφ_inj (by rw [map_mul, mul_comm' (φ a) (φ b), map_mul])⟩⟩

/-- Existential Sylow variant of the commutator criterion $[G, G] \le O_{p'}(G)$. -/
theorem isPNilpotent_and_exists_sylow_isMulCommutative_iff_commutator_le_piCore (hp : p.Prime) :
    (IsPNilpotent p G ∧ ∃ P : Sylow p G, IsMulCommutative P) ↔
      commutator G ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G := by
  rw [← isPNilpotent_and_forall_sylow_isMulCommutative_iff_exists hp,
    isPNilpotent_and_forall_sylow_isMulCommutative_iff_commutator_le_piCore hp]

end PNilpotent

/-! ### 4. $p$-Solvability, $p$-length at most $1$, and the commutator–$p'$-residual squeeze -/

/-- A group $G$ is *$p$-solvable* if $O_n^{(p)}(G) = \top$ for some $n \in \mathbb{N}$. -/
def IsPSolvable (p : ℕ) (G : Type*) [Group G] : Prop := ∃ n : ℕ, Subgroup.upperPSeries p G n = ⊤

/-- Definitional expansion of `Group.IsPSolvable`. -/
theorem isPSolvable_def (p : ℕ) (G : Type*) [Group G] :
    IsPSolvable p G = (∃ n : ℕ, Subgroup.upperPSeries p G n = ⊤) := by rfl

/-- Characterization of `Group.IsPSolvable` as $O_n^{(p)}(G) = \top$ for some $n \in \mathbb{N}$. -/
@[grind =]
theorem isPSolvable_iff (p : ℕ) (G : Type*) [Group G] :
    IsPSolvable p G ↔ ∃ n : ℕ, Subgroup.upperPSeries p G n = ⊤ := Iff.rfl

/-- A group $G$ has *$p$-length at most $1$* if $O_{p',p,p'}(G) = \top$. -/
def IsPLengthAtMostOne (p : ℕ) (G : Type*) [Group G] : Prop := Subgroup.upperPSeries p G 3 = ⊤

/-- Definitional expansion of `Group.IsPLengthAtMostOne`. -/
theorem isPLengthAtMostOne_def (p : ℕ) (G : Type*) [Group G] :
    IsPLengthAtMostOne p G = (Subgroup.upperPSeries p G 3 = ⊤) := by rfl

/-- Characterization of `Group.IsPLengthAtMostOne` as $O_{p',p,p'}(G) = \top$. -/
@[simp, grind =]
theorem isPLengthAtMostOne_iff (p : ℕ) (G : Type*) [Group G] :
    IsPLengthAtMostOne p G ↔ Subgroup.upperPSeries p G 3 = ⊤ := Iff.rfl

section PSolvable

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Every $p$-nilpotent group has $p$-length at most $1$. -/
theorem IsPNilpotent.isPLengthAtMostOne (hG : IsPNilpotent p G) : IsPLengthAtMostOne p G :=
  top_le_iff.mp (hG ▸ Subgroup.upperPSeries_mono p G (by decide : 2 ≤ 3))

/-- Every group of $p$-length at most $1$ is $p$-solvable. -/
theorem IsPLengthAtMostOne.isPSolvable (hG : IsPLengthAtMostOne p G) : IsPSolvable p G := ⟨3, hG⟩

/-- Every $p$-nilpotent group is $p$-solvable. -/
theorem IsPNilpotent.isPSolvable (hG : IsPNilpotent p G) : IsPSolvable p G := ⟨2, hG⟩

end PSolvable

end Group

namespace MulEquiv

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Group isomorphisms preserve having $p$-length at most $1$. -/
theorem isPLengthAtMostOne_congr (e : G ≃* H) :
    Group.IsPLengthAtMostOne p G ↔ Group.IsPLengthAtMostOne p H := by
  rw [Group.isPLengthAtMostOne_iff, Group.isPLengthAtMostOne_iff, ← e.map_upperPSeries p 3]
  exact (map_equiv_eq_top_iff e (Subgroup.upperPSeries p G 3)).symm

/-- Group isomorphisms preserve $p$-solvability. -/
theorem isPSolvable_congr (e : G ≃* H) : Group.IsPSolvable p G ↔ Group.IsPSolvable p H :=
  exists_congr fun n ↦ by
    rw [← e.map_upperPSeries p n]; exact (map_equiv_eq_top_iff e (Subgroup.upperPSeries p G n)).symm

end MulEquiv

namespace Group

/-- In a finite group $G$, $G / O_{p',p}(G)$ is a $p'$-group iff $G$ has $p$-length at most $1$. -/
theorem isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne {p : ℕ} {G : Type*} [Group G]
    [Finite G] :
    IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.upperPSeries p G 2) ↔ IsPLengthAtMostOne p G :=
  Subgroup.isPiGroup_quotient_upperPSeries_two_iff

end Group

namespace Subgroup

/-- For any group $G$, the quotient $G / ([G, G] \sqcup O^\pi(G))$ is commutative. -/
theorem isMulCommutative_quotient_commutator_sup_piResidual (π : Set ℕ) (G : Type*) [Group G] :
    IsMulCommutative (G ⧸ (_root_.commutator G ⊔ piResidual π G)) :=
  Normal.quotient_commutative_iff_commutator_le.mpr le_sup_left

/-- For any finite group $G$, the quotient $G / ([G, G] \sqcup O^\pi(G))$ is a $\pi$-group. -/
theorem isPiGroup_quotient_commutator_sup_piResidual (π : Set ℕ) (G : Type*) [Group G] [Finite G] :
    IsPiGroup π (G ⧸ (_root_.commutator G ⊔ piResidual π G)) :=
  piResidual_le_iff_isPiGroup_quotient.mp le_sup_right

section Squeeze

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

private lemma commutator_sup_piResidual_squeeze_aux (hp : p.Prime)
    (hle : _root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G ≤ upperPSeries p G 2) :
    (_root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G) ⊔ piCore ({p}ᶜ : Set ℕ) G =
      upperPSeries p G 2 ∧ Group.IsPLengthAtMostOne p G := by
  have : Fact p.Prime := ⟨hp⟩
  let H := _root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G
  let O := piCore ({p}ᶜ : Set ℕ) G; let U := upperPSeries p G 2; let K := H ⊔ O
  have hOU : O ≤ U := by
    change piCore ({p}ᶜ : Set ℕ) G ≤ upperPSeries p G 2
    rw [← upperPSeries_one p G]; exact upperPSeries_mono p G (by decide)
  have hlen : Group.IsPLengthAtMostOne p G := by
    rw [← Group.isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne,
      ← piResidual_le_iff_isPiGroup_quotient]; exact le_sup_right.trans hle
  refine ⟨le_antisymm (sup_le hle hOU) ?_, hlen⟩
  have hGK_pi : IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ K) :=
    piResidual_le_iff_isPiGroup_quotient.mp (le_sup_right.trans (le_sup_left : H ≤ K))
  let πOK : G ⧸ O →* G ⧸ K :=
    QuotientGroup.map O K (MonoidHom.id G) (show O ≤ K.comap (MonoidHom.id G) from le_sup_right)
  have hUK_p : IsPiGroup {p} (U.map (QuotientGroup.mk' K)) := by
    rw [show U.map (QuotientGroup.mk' K) = (U.map (QuotientGroup.mk' O)).map πOK by
      rw [map_map]; rfl]
    exact isPiGroup_singleton_iff_isPGroup.mpr
      ((le_upperPSeries_two_iff_of_normal.mp le_rfl).map πOK)
  have hbot := eq_bot_of_subsingleton_subgroup
    (IsPiGroup.subsingleton_of_disjoint disjoint_compl_left (hGK_pi.to_subgroup _) hUK_p)
  rwa [map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- **Commutator–$p'$-residual squeeze equivalence** at $O_{p',p}(G)$. -/
theorem commutator_sup_piResidual_le_upperPSeries_two_iff (hp : p.Prime) :
    _root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G ≤ upperPSeries p G 2 ↔
      (_root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G) ⊔ piCore ({p}ᶜ : Set ℕ) G =
        upperPSeries p G 2 :=
  ⟨fun h ↦ (commutator_sup_piResidual_squeeze_aux hp h).1, fun h ↦ le_sup_left.trans h.le⟩

/-- **Commutator–$p'$-residual squeeze equivalence** including $p$-length at most $1$. -/
theorem commutator_sup_piResidual_le_upperPSeries_two_iff_and_isPLengthAtMostOne (hp : p.Prime) :
    _root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G ≤ upperPSeries p G 2 ↔
      (_root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G) ⊔ piCore ({p}ᶜ : Set ℕ) G =
        upperPSeries p G 2 ∧ Group.IsPLengthAtMostOne p G :=
  ⟨commutator_sup_piResidual_squeeze_aux hp, fun h ↦ le_sup_left.trans h.1.le⟩

/-- $[G, G] \sqcup O^{p'}(G) \le O_p(G)$ iff $G$ has a normal Sylow $P$ with $G/P$ abelian. -/
theorem commutator_sup_piResidual_le_pCore_iff (hp : p.Prime) :
    _root_.commutator G ⊔ piResidual ({p}ᶜ : Set ℕ) G ≤ pCore p G ↔
      ∃ P : Sylow p G,
        ∃ (_ : (P : Subgroup G).Normal), IsMulCommutative (G ⧸ (P : Subgroup G)) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hle
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP_le : (P : Subgroup G) ≤ pCore p G := by
      rw [piResidual_compl_singleton_eq_iSup_sylow hp] at hle
      exact (le_iSup (fun Q : Sylow p G ↦ (Q : Subgroup G)) P).trans (le_sup_right.trans hle)
    have hP_eq : (P : Subgroup G) = pCore p G :=
      le_antisymm hP_le (pCore_eq_normalCore_sylow P ▸ (P : Subgroup G).normalCore_le)
    have hPn : (P : Subgroup G).Normal := hP_eq.symm ▸ inferInstance
    exact ⟨P, hPn, Normal.quotient_commutative_iff_commutator_le.mpr
      (hP_eq.symm ▸ (le_sup_left.trans hle))⟩
  · rintro ⟨P, hP_norm, hQ_comm⟩
    have hP_le : (P : Subgroup G) ≤ pCore p G := le_pCore_of_normal_of_isPGroup P.isPGroup
    have hres : piResidual ({p}ᶜ : Set ℕ) G ≤ pCore p G := by
      refine (piResidual_le_of_isPiGroup_quotient
        (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦ P.not_dvd_index ?_)).trans hP_le
      rwa [← index_eq_card, Set.mem_singleton_iff.mp hqp] at hdvd
    exact sup_le ((Normal.quotient_commutative_iff_commutator_le.mp hQ_comm).trans hP_le) hres

end Squeeze

end Subgroup

/-! ### 5. Domain-authentic `[Nontrivial]` separation witnesses -/

section ConcreteWitnesses

/-- In $\mathrm{Sym}(3)$, the $2'$-core $O_{2'}(\mathrm{Sym}(3))$ equals $A_3$. -/
theorem Subgroup.piCore_compl_two_perm_fin_three :
    Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  have hA3_pi : IsPiGroup ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 3)) :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      rw [TauCeti.card_alternatingGroup_fin_three] at hdvd
      simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd]
  have hdvd := Subgroup.index_dvd_of_le (Subgroup.le_piCore_of_isPiGroup hA3_pi)
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso; have hO_pi := Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 3))
    rw [Subgroup.index_eq_one.mp h1] at hO_pi
    exact (isPiGroup_iff_prime_dvd_card.mp (hO_pi.of_equiv Subgroup.topEquiv)) 2 Nat.prime_two
      (by rw [Nat.card_perm, Nat.card_fin]; decide) rfl
  · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2

/-- **Separation witness on $\mathrm{Sym}(3)$ at $p = 2$**: $2$-nilpotent with abelian Sylows. -/
theorem Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) ∧
      (∀ P : Sylow 2 (Equiv.Perm (Fin 3)), IsMulCommutative P) ∧
      ¬ (commutator (Equiv.Perm (Fin 3)) ⊔
          Subgroup.piResidual ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) ≤
          Subgroup.pCore 2 (Equiv.Perm (Fin 3))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcomm_le : commutator (Equiv.Perm (Fin 3)) ≤
      Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) := by
    rw [Subgroup.piCore_compl_two_perm_fin_three]
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      (isCyclic_of_prime_card alternatingGroup.index_eq_two).isMulCommutative
  obtain ⟨hpnil, hsylow⟩ :=
    (Group.isPNilpotent_and_forall_sylow_isMulCommutative_iff_commutator_le_piCore
      Nat.prime_two).mpr hcomm_le
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, hpnil, hsylow, fun hle ↦ ?_⟩
  obtain ⟨P, hP_norm, -⟩ := (Subgroup.commutator_sup_piResidual_le_pCore_iff Nat.prime_two).mp hle
  have hP_bot : (P : Subgroup (Equiv.Perm (Fin 3))) = ⊥ := le_bot_iff.mp <|
    Subgroup.piCore_two_perm_fin_three_eq_bot ▸
      Subgroup.le_piCore_of_isPiGroup (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup)
  exact P.not_dvd_index (by rw [hP_bot, Subgroup.index_bot, Nat.card_perm, Nat.card_fin]; decide)

/-- **Separation witness on $Q_8$ at $p = 2$**: $2$-nilpotent with non-abelian Sylows. -/
theorem Group.isPNilpotent_two_and_not_sylow_isMulCommutative_quaternionGroup_two :
    Nontrivial (QuaternionGroup 2) ∧ Group.IsPNilpotent 2 (QuaternionGroup 2) ∧
      ¬ ∀ P : Sylow 2 (QuaternionGroup 2), IsMulCommutative P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  refine ⟨inferInstance, Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    ((IsPGroup.iff_card.mpr ⟨3, hcardQ8⟩).to_quotient _), fun hall ↦ ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (QuaternionGroup 2)) := inferInstance
  have hP_card : Nat.card P = Nat.card (QuaternionGroup 2) := by
    rw [P.card_eq_multiplicity, hcardQ8, Nat.factorization_pow,
      smul_apply, Nat.Prime.factorization_self Nat.prime_two]; rfl
  have hP_top : (P : Subgroup (QuaternionGroup 2)) = ⊤ := Subgroup.eq_top_of_card_eq _ hP_card
  have ha : QuaternionGroup.a 1 ∈ (P : Subgroup (QuaternionGroup 2)) := hP_top ▸ Subgroup.mem_top _
  have hx : QuaternionGroup.xa 0 ∈ (P : Subgroup (QuaternionGroup 2)) := hP_top ▸ Subgroup.mem_top _
  have : IsMulCommutative P := hall P
  have hval : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
    congrArg Subtype.val (mul_comm' (⟨_, ha⟩ : P) ⟨_, hx⟩)
  revert hval; decide

private lemma pCore_three_perm_fin_three :
    Subgroup.pCore 3 (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA3_p : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, TauCeti.card_alternatingGroup_fin_three]⟩
  have hdvd := Subgroup.index_dvd_of_le (Subgroup.le_pCore_of_normal_of_isPGroup hA3_p)
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso; obtain ⟨k, hk⟩ :=
      IsPGroup.iff_card.mp (Subgroup.pCore_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    rw [show Nat.card (Equiv.Perm (Fin 3)) = 6 by rw [Nat.card_perm, Nat.card_fin]; rfl] at hk
    exact absurd (Nat.prime_two.dvd_of_dvd_pow (hk ▸ (by decide : 2 ∣ 6))) (by decide)
  · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2

/-- In $\mathrm{Sym}(4)$, $O_{3'}(\mathrm{Sym}(4))$ is the Klein four-subgroup $V_4$. -/
theorem Subgroup.piCore_compl_three_perm_fin_four :
    Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
  rw [← TauCeti.ker_symmetricGroupFourMatchingHom]
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  let q := TauCeti.symmetricGroupFourMatchingHom
  let O := Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4))
  apply le_antisymm
  · have : (O.map q).Normal :=
      Subgroup.Normal.map inferInstance q TauCeti.symmetricGroupFourMatchingHom_surjective
    have hM_pi3 := (Subgroup.isPiGroup_piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4))).map q
    have hp2 : ∀ p ≤ 6, Nat.Prime p → p ∣ 6 → p ≠ 3 → p = 2 := by decide
    have hM_pi2 : IsPiGroup ({2} : Set ℕ) (O.map q) :=
      isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
        have hdvd6 : p ∣ 6 :=
          hcardS3 ▸ hdvd.trans (Subgroup.card_subgroup_dvd_card _)
        exact Set.mem_singleton_iff.mpr (hp2 p (Nat.le_of_dvd (by decide) hdvd6) hp hdvd6
          ((isPiGroup_iff_prime_dvd_card.mp hM_pi3) p hp hdvd))
    have hbot : O.map q = ⊥ := le_bot_iff.mp
      ((Subgroup.le_piCore_of_isPiGroup hM_pi2).trans Subgroup.piCore_two_perm_fin_three_eq_bot.le)
    rwa [Subgroup.map_eq_bot_iff] at hbot
  · have hV_idx : q.ker.index = 6 := by
      rw [q.ker.index_eq_card,
        Nat.card_congr TauCeti.symmetricGroupFourQuotientMatchingEquiv.toEquiv,
        hcardS3]
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    have hV_card : Nat.card q.ker = 4 := by
      have hm := q.ker.card_mul_index; rw [hV_idx, hS4] at hm; omega
    refine Subgroup.le_piCore_of_isPiGroup (isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_)
    rw [hV_card] at hdvd
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hdvd)]

/-- In $\mathrm{Sym}(4)$, $O_{3',3}(\mathrm{Sym}(4)) = A_4$. -/
theorem Subgroup.upperPSeries_three_two_perm_fin_four :
    Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2 = alternatingGroup (Fin 4) := by
  let V := TauCeti.symmetricGroupFourMatchingHom.ker
  have hO_eq : Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) = V :=
    Subgroup.piCore_compl_three_perm_fin_four.trans TauCeti.ker_symmetricGroupFourMatchingHom.symm
  rw [Subgroup.upperPSeries_two,
    comap_mk'_congr hO_eq (fun N _ ↦ Subgroup.pCore 3 (Equiv.Perm (Fin 4) ⧸ N))]
  let e := TauCeti.symmetricGroupFourQuotientMatchingEquiv
  ext σ; rw [Subgroup.mem_comap, mem_iff_apply_mem_of_map_eq e
    ((e.map_pCore 3).trans pCore_three_perm_fin_three),
    show QuotientGroup.mk' V σ = (σ : Equiv.Perm (Fin 4) ⧸ V) from rfl,
    TauCeti.symmetricGroupFourQuotientMatchingEquiv_mk, Equiv.Perm.mem_alternatingGroup,
    Equiv.Perm.mem_alternatingGroup, TauCeti.sign_symmetricGroupFourMatchingHom]

/-- $\mathrm{Sym}(4)$ has $3$-length at most $1$ ($O_{3',3,3'}(\mathrm{Sym}(4)) = \top$). -/
theorem Group.isPLengthAtMostOne_three_perm_fin_four :
    Group.IsPLengthAtMostOne 3 (Equiv.Perm (Fin 4)) := by
  rw [← Group.isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne]
  refine isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_
  rw [← Subgroup.index_eq_card, Subgroup.upperPSeries_three_two_perm_fin_four,
    alternatingGroup.index_eq_two] at hdvd
  simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd]

/-- $\mathrm{Sym}(4)$ is not $3$-nilpotent ($O_{3',3}(\mathrm{Sym}(4)) = A_4 \ne \top$). -/
theorem Group.not_isPNilpotent_three_perm_fin_four :
    ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 4)) := by
  rw [Group.isPNilpotent_iff, Subgroup.upperPSeries_three_two_perm_fin_four]
  intro htop; have hidx := congrArg Subgroup.index htop
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

/-- Squeeze identity $([S_4, S_4] \sqcup O^{3'}(S_4)) \sqcup O_{3'}(S_4) = O_{3',3}(S_4)$. -/
theorem Subgroup.commutator_sup_piResidual_sup_piCore_three_perm_fin_four :
    (_root_.commutator (Equiv.Perm (Fin 4)) ⊔
        Subgroup.piResidual ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4))) ⊔
      Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) =
      Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2 := by
  rw [← Subgroup.commutator_sup_piResidual_le_upperPSeries_two_iff Nat.prime_three,
    Subgroup.upperPSeries_three_two_perm_fin_four]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQcard : Nat.card (Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 2 :=
    alternatingGroup.index_eq_two
  have hQpi : IsPiGroup ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      rw [hQcard] at hdvd; simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd]
  exact sup_le (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
    (isCyclic_of_prime_card hQcard).isMulCommutative)
    (Subgroup.piResidual_le_of_isPiGroup_quotient hQpi)

/-- Every term $O_n^{(2)}(A_5)$ of the upper $2$-series of $A_5$ is $\bot$. -/
theorem Subgroup.upperPSeries_two_alternatingGroup_fin_five (n : ℕ) :
    Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) n = ⊥ := by
  let A5 := alternatingGroup (Fin 5)
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hcardA5 : Nat.card A5 = 60 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin] at h2; change 2 * Nat.card A5 = 120 at h2; omega
  let B : Subgroup A5 := ⊥
  have top_of_comap (K : Subgroup (A5 ⧸ B)) (hK : K.comap (QuotientGroup.mk' B) = ⊤) : K = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) K, hK,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective B)]
  induction n with
  | zero => exact Subgroup.upperPSeries_zero 2 A5
  | succ n ih =>
    rcases (Subgroup.instNormalUpperPSeries 2 A5 (n + 1)).eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exfalso; have hstep := Subgroup.upperPSeries_succ 2 A5 n; rw [htop] at hstep
      split_ifs at hstep
      · rw [comap_mk'_congr ih (fun N _ ↦ Subgroup.piCore ({2}ᶜ : Set ℕ) (A5 ⧸ N))] at hstep
        have hA5_pi : IsPiGroup ({2}ᶜ : Set ℕ) A5 :=
          ((top_of_comap _ hstep.symm ▸ Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) _).of_equiv
            Subgroup.topEquiv).of_equiv QuotientGroup.quotientBot
        exact (isPiGroup_iff_prime_dvd_card.mp hA5_pi) 2 Nat.prime_two
          (by rw [hcardA5]; decide) rfl
      · rw [comap_mk'_congr ih (fun N _ ↦ Subgroup.pCore 2 (A5 ⧸ N))] at hstep
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp
          ((Subgroup.pCore_eq_top_iff.mp (top_of_comap _ hstep.symm)).of_equiv
            QuotientGroup.quotientBot)
        rw [hcardA5] at hk
        exact absurd (Nat.prime_three.dvd_of_dvd_pow (hk ▸ (by decide : 3 ∣ 60))) (by decide)

/-- The nontrivial alternating group $A_5$ is not $2$-solvable. -/
theorem Group.not_isPSolvable_two_alternatingGroup_fin_five :
    ¬ Group.IsPSolvable 2 (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  rintro ⟨n, hn⟩; exact bot_ne_top (Subgroup.upperPSeries_two_alternatingGroup_fin_five n ▸ hn)

end ConcreteWitnesses

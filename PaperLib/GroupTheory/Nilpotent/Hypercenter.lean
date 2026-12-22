module

public import PaperLib.GroupTheory.Finite.Fitting
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Abelianization.Basic
import PaperLib.GroupTheory.Nilpotent.CentralSeries
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

/-!
# Cyclic-Quotient Commutator Nakayama, the Hypercenter, and Hypercentral Subgroups

This module develops the commutator collapse across cyclic quotients, commutator Nakayama and
cyclic-abelianization criteria in nilpotent groups, and the structure of the hypercenter
$Z_\infty(G)$ and hypercentral subgroups:

1. **Cyclic-quotient commutator identity, nilpotent commutator Nakayama, and cyclic
   abelianization**:
   For any normal subgroup $N \trianglelefteq G$ with cyclic quotient $G / N$, the derived subgroup
   collapses as $[G, G] = [G, N] = [N, G]$ (`commutator_eq_commutator_top_of_isCyclic_quotient`,
   `commutator_eq_commutator_top_right_of_isCyclic_quotient`), with subgroup version
   `Subgroup.commutator_self_eq_commutator_of_isCyclic_quotient`. When $G$ is nilpotent,
   `Subgroup.le_sup_commutator_top_iff` proves $M \le K \sqcup [G, M] \iff M \le K$ for any normal
   $K \trianglelefteq G$ and subgroup $M \le G$ (specializing to
   `Subgroup.le_commutator_top_iff_eq_bot`), complementing Hall's abelianization generation and
   surjectivity criteria (`Abelianization.closure_eq_top_iff_closure_image_of_eq_top`,
   `Abelianization.surjective_iff_map_surjective`, and
   `Subgroup.closure_eq_top_iff_closure_image_mk'_commutator_eq_top`). Combining both yields the
   equivalence of $N \le [G, G]$, $N = [G, G]$, $[G, G] = N$, and $N = \bot$ when $G / N$ is
   cyclic (`Subgroup.le_commutator_tfae_of_isCyclic_quotient`) and the nilpotent cyclicity test
   `Group.IsNilpotent.isCyclic_iff_isCyclic_abelianization`.
2. **The hypercenter and hypercentral subgroups**:
   `Subgroup.hypercenter G := ⨆ n : ℕ, Subgroup.upperCentralSeries G n` and the predicate
   `Subgroup.IsHypercentral P := P ≤ Subgroup.hypercenter G`, together with characteristicity,
   directed membership, isomorphism invariance, center-quotient correspondence, subgroup
   restriction `(Subgroup.hypercenter G).subgroupOf H ≤ Subgroup.hypercenter H`, finite-group
   stabilization `Subgroup.hypercenter_eq_upperCentralSeries_card`, nilpotency of finite
   hypercentral subgroups, and containment `Subgroup.hypercenter G ≤ Subgroup.fittingSubgroup G`.
3. **Nilpotency lifting, center intersection, Baer's $p$-automizer criterion, and witnesses**:
   Nilpotency lifting from $G / P$ (and from $H P / P$) when $P \le Z_m(G)$ or when $G$ is finite
   and $P$ is hypercentral, nontrivial center intersection
   `Subgroup.IsHypercentral.inf_center_ne_bot`,
   Baer's criterion `Subgroup.isHypercentral_of_isPGroup_quotient_centralizer` that a normal
   $p$-subgroup $P \trianglelefteq G$ of a finite group with $p$-group automizer $G / C_G(P)$ is
   hypercentral, and domain-authentic `[Nontrivial]` witnesses on `DihedralGroup 4` and
   `Equiv.Perm (Fin 3)`.

## Main declarations

- `commutator_eq_commutator_top_of_isCyclic_quotient`,
  `commutator_eq_commutator_top_right_of_isCyclic_quotient`,
  `Subgroup.commutator_self_eq_commutator_of_isCyclic_quotient`
- `Subgroup.eq_bot_of_le_commutator_top`, `Subgroup.le_commutator_top_iff_eq_bot`,
  `Subgroup.le_sup_commutator_top_iff`,
  `Subgroup.closure_eq_top_iff_closure_image_mk'_commutator_eq_top`
- `Subgroup.le_commutator_tfae_of_isCyclic_quotient`,
  `Subgroup.commutator_eq_bot_of_le_commutator_of_isCyclic_quotient`,
  `Subgroup.isCyclic_of_le_commutator_of_isCyclic_quotient`,
  `Subgroup.isMulCommutative_of_le_commutator_of_isCyclic_quotient`,
  `Group.IsNilpotent.isCyclic_iff_isCyclic_quotient_commutator`,
  `Group.IsNilpotent.isCyclic_iff_isCyclic_abelianization`
- `Subgroup.hypercenter`, `Subgroup.IsHypercentral`, `Subgroup.instCharacteristicHypercenter`,
  `Subgroup.instNormalHypercenter`, `Subgroup.comap_hypercenter_quotient_center`,
  `Subgroup.map_hypercenter_quotient_center`, `Subgroup.subgroupOf_hypercenter_le`,
  `Subgroup.hypercenter_eq_upperCentralSeries_card`, `Subgroup.IsHypercentral.isNilpotent`,
  `Subgroup.instIsNilpotentHypercenter`, `Subgroup.hypercenter_le_fittingSubgroup`
- `Group.isNilpotent_of_isNilpotent_quotient_of_le_upperCentralSeries`,
  `Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_le_upperCentralSeries`,
  `Group.isNilpotent_of_isNilpotent_quotient_of_isHypercentral`,
  `Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_isHypercentral`
- `Subgroup.IsHypercentral.inf_center_ne_bot`,
  `Subgroup.isHypercentral_of_isPGroup_quotient_centralizer`,
  `Subgroup.isHypercentral_of_isPGroup_quotient_centralizer_of_prime`
- `DihedralGroup.hypercenter_four_eq_top`, `DihedralGroup.isHypercentral_top_four`,
  `Equiv.Perm.hypercenter_fin_three_eq_bot`, `Equiv.Perm.not_isHypercentral_top_fin_three`
-/

@[expose] public section

open scoped commutatorElement

/-! ### Cyclic-quotient commutator identity, commutator Nakayama, and cyclic abelianization -/

section CyclicQuotientCommutator

variable {G : Type*} [Group G]

/-- If $N \trianglelefteq G$ is a normal subgroup with cyclic quotient $G / N$, then the derived
subgroup $[G, G]$ equals the mutual commutator $[G, N]$. -/
theorem commutator_eq_commutator_top_of_isCyclic_quotient (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] : _root_.commutator G = ⁅(⊤ : Subgroup G), N⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_rfl le_top)
  let L : Subgroup G := ⁅(⊤ : Subgroup G), N⁆
  have hLN : L ≤ N := Subgroup.commutator_le_right ⊤ N
  let Q := G ⧸ L
  let πL := QuotientGroup.mk' L
  have hNbar_le_Z : N.map πL ≤ Subgroup.center Q := by
    rintro _ ⟨n, hn, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.commute_mk_iff.mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hn)).eq
  let f : Q →* G ⧸ N := QuotientGroup.lift L (QuotientGroup.mk' N)
    (by rwa [QuotientGroup.ker_mk'])
  have hker : f.ker ≤ Subgroup.center Q := by
    refine le_trans ?_ hNbar_le_Z
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgN : g ∈ N := (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq)
    exact ⟨g, hgN, rfl⟩
  have hcommQ : IsMulCommutative Q := f.isMulCommutative_of_isCyclic_of_ker_le_center hker
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcommQ

/-- Symmetric form of `commutator_eq_commutator_top_of_isCyclic_quotient`: if $N \trianglelefteq G$
has cyclic quotient $G / N$, then $[G, G] = [N, G]$. -/
theorem commutator_eq_commutator_top_right_of_isCyclic_quotient (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] : _root_.commutator G = ⁅N, (⊤ : Subgroup G)⁆ :=
  (commutator_eq_commutator_top_of_isCyclic_quotient N).trans (Subgroup.commutator_comm ⊤ N)

/-- Subgroup version of the cyclic-quotient commutator identity: for subgroups $N \le P \le G$
such that $N$ is normal in $P$ and $P / N$ is cyclic, $[P, P] = [P, N]$. -/
theorem Subgroup.commutator_self_eq_commutator_of_isCyclic_quotient {P N : Subgroup G}
    (hNP : N ≤ P) [(N.subgroupOf P).Normal] [IsCyclic (↥P ⧸ N.subgroupOf P)] :
    ⁅P, P⁆ = ⁅P, N⁆ := by
  have hsub := commutator_eq_commutator_top_of_isCyclic_quotient (N.subgroupOf P)
  have hmap := congrArg (Subgroup.map P.subtype) hsub
  rwa [P.map_subtype_commutator, Subgroup.map_commutator, Subgroup.map_top, P.range_subtype,
    Subgroup.map_subgroupOf_eq_of_le hNP] at hmap

private lemma le_lowerCentralSeries_of_le_commutator_top {M : Subgroup G}
    (h : M ≤ ⁅(⊤ : Subgroup G), M⁆) : ∀ r : ℕ, M ≤ (⊤ : Subgroup G).lowerCentralSeries r
  | 0 => by
    rw [Subgroup.lowerCentralSeries_zero]
    exact le_top
  | r + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    refine h.trans ?_
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mono (le_lowerCentralSeries_of_le_commutator_top h r) le_rfl

/-- **Nilpotent commutator Nakayama lemma**: in a nilpotent group $G$, any subgroup $M \le G$
satisfying $M \le [G, M]$ is trivial. -/
theorem Subgroup.eq_bot_of_le_commutator_top [Group.IsNilpotent G] {M : Subgroup G}
    (h : M ≤ ⁅(⊤ : Subgroup G), M⁆) : M = ⊥ := by
  rw [← le_bot_iff, ← Subgroup.lowerCentralSeries_nilpotencyClass (G := G)]
  exact le_lowerCentralSeries_of_le_commutator_top h (Group.nilpotencyClass G)

/-- In a nilpotent group $G$, $M \le [G, M]$ holds if and only if $M = \bot$. -/
@[simp]
theorem Subgroup.le_commutator_top_iff_eq_bot [Group.IsNilpotent G] {M : Subgroup G} :
    M ≤ ⁅(⊤ : Subgroup G), M⁆ ↔ M = ⊥ :=
  ⟨Subgroup.eq_bot_of_le_commutator_top, fun h ↦ h ▸ bot_le⟩

/-- **Relative nilpotent commutator Nakayama lemma**: for any normal subgroup $K \trianglelefteq G$
and any subgroup $M \le G$ of a nilpotent group $G$, $M \le K \sqcup [G, M]$ holds if and only if
$M \le K$. -/
theorem Subgroup.le_sup_commutator_top_iff [Group.IsNilpotent G] {K M : Subgroup G} [K.Normal] :
    M ≤ K ⊔ ⁅(⊤ : Subgroup G), M⁆ ↔ M ≤ K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans le_sup_left⟩
  let π := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hmap : M.map π ≤ ⁅(⊤ : Subgroup (G ⧸ K)), M.map π⁆ := by
    calc M.map π ≤ (K ⊔ ⁅(⊤ : Subgroup G), M⁆).map π := Subgroup.map_mono h
      _ = K.map π ⊔ (⁅(⊤ : Subgroup G), M⁆).map π := Subgroup.map_sup _ _ _
      _ = ⊥ ⊔ ⁅(⊤ : Subgroup G).map π, M.map π⁆ := by
        rw [(Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).symm.le,
          Subgroup.map_commutator]
      _ = ⁅(⊤ : Subgroup (G ⧸ K)), M.map π⁆ := by
        rw [bot_sup_eq, Subgroup.map_top_of_surjective π hsurj]
  have hbot : M.map π = ⊥ := Subgroup.eq_bot_of_le_commutator_top hmap
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- Quotient-projection form of nilpotent abelianization generation: a subset $S$ of a nilpotent
group $G$ generates $G$ if and only if its image in $G / [G, G]$ generates $G / [G, G]$. -/
theorem Subgroup.closure_eq_top_iff_closure_image_mk'_commutator_eq_top [Group.IsNilpotent G]
    {S : Set G} :
    Subgroup.closure S = ⊤ ↔
      Subgroup.closure ((QuotientGroup.mk' (_root_.commutator G)) '' S) = ⊤ :=
  Abelianization.closure_eq_top_iff_closure_image_of_eq_top

/-- For a normal subgroup $N \trianglelefteq G$ of a nilpotent group $G$ with cyclic quotient
$G / N$, the conditions $N \le [G, G]$, $N = [G, G]$, $[G, G] = N$, and $N = \bot$ are
equivalent. -/
theorem Subgroup.le_commutator_tfae_of_isCyclic_quotient [Group.IsNilpotent G]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] :
    List.TFAE [N ≤ _root_.commutator G, N = _root_.commutator G, _root_.commutator G = N,
      N = ⊥] := by
  tfae_have 1 → 4 := fun h ↦ by
    rw [commutator_eq_commutator_top_of_isCyclic_quotient N] at h
    exact Subgroup.eq_bot_of_le_commutator_top h
  tfae_have 4 → 2 := fun h ↦ by
    rw [commutator_eq_commutator_top_of_isCyclic_quotient N, h, Subgroup.commutator_bot_right]
  tfae_have 2 → 3 := Eq.symm
  tfae_have 3 → 1 := fun h ↦ h.symm.le
  tfae_finish

/-- If $G$ is nilpotent and $N \trianglelefteq G$ satisfies $N \le [G, G]$ with $G / N$ cyclic,
then $[G, G] = \bot$. -/
theorem Subgroup.commutator_eq_bot_of_le_commutator_of_isCyclic_quotient [Group.IsNilpotent G]
    {N : Subgroup G} [N.Normal] [IsCyclic (G ⧸ N)] (hN : N ≤ _root_.commutator G) :
    _root_.commutator G = ⊥ := by
  have hNbot : N = ⊥ :=
    ((Subgroup.le_commutator_tfae_of_isCyclic_quotient N).out 1 4).mp hN
  have hcommN : _root_.commutator G = N :=
    ((Subgroup.le_commutator_tfae_of_isCyclic_quotient N).out 1 3).mp hN
  exact hcommN.trans hNbot

/-- If $G$ is nilpotent and $N \trianglelefteq G$ satisfies $N \le [G, G]$ with $G / N$ cyclic,
then $G$ is cyclic. -/
theorem Subgroup.isCyclic_of_le_commutator_of_isCyclic_quotient [Group.IsNilpotent G]
    {N : Subgroup G} [N.Normal] [IsCyclic (G ⧸ N)] (hN : N ≤ _root_.commutator G) :
    IsCyclic G := by
  have hNbot : N = ⊥ :=
    ((Subgroup.le_commutator_tfae_of_isCyclic_quotient N).out 1 4).mp hN
  let e : G ⧸ N ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/-- If $G$ is nilpotent and $N \trianglelefteq G$ satisfies $N \le [G, G]$ with $G / N$ cyclic,
then $G$ has commutative multiplication. -/
theorem Subgroup.isMulCommutative_of_le_commutator_of_isCyclic_quotient [Group.IsNilpotent G]
    {N : Subgroup G} [N.Normal] [IsCyclic (G ⧸ N)] (hN : N ≤ _root_.commutator G) :
    IsMulCommutative G := by
  have : IsCyclic G := Subgroup.isCyclic_of_le_commutator_of_isCyclic_quotient hN
  exact IsCyclic.isMulCommutative

/-- A nilpotent group $G$ is cyclic if and only if $G / [G, G]$ is cyclic. -/
theorem Group.IsNilpotent.isCyclic_iff_isCyclic_quotient_commutator [Group.IsNilpotent G] :
    IsCyclic G ↔ IsCyclic (G ⧸ _root_.commutator G) :=
  ⟨fun _ ↦ isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _),
   fun _ ↦ Subgroup.isCyclic_of_le_commutator_of_isCyclic_quotient le_rfl⟩

/-- A nilpotent group $G$ is cyclic if and only if its abelianization `Abelianization G` is
cyclic. -/
theorem Group.IsNilpotent.isCyclic_iff_isCyclic_abelianization [Group.IsNilpotent G] :
    IsCyclic G ↔ IsCyclic (Group.Abelianization G) :=
  Group.IsNilpotent.isCyclic_iff_isCyclic_quotient_commutator

end CyclicQuotientCommutator

/-! ### Definition and structural properties of the hypercenter -/

section HypercenterBasic

/-- The *hypercenter* $Z_\infty(G)$ of a group $G$, defined as the directed supremum of its upper
central series $\bigvee_{n \in \mathbb{N}} Z_n(G)$. -/
def Subgroup.hypercenter (G : Type*) [Group G] : Subgroup G :=
  ⨆ n : ℕ, Subgroup.upperCentralSeries G n

/-- Definitional unfolding of `Subgroup.hypercenter`. -/
theorem Subgroup.hypercenter_def (G : Type*) [Group G] :
    Subgroup.hypercenter G = ⨆ n : ℕ, Subgroup.upperCentralSeries G n :=
  rfl

/-- A subgroup $P \le G$ is *hypercentral* in $G$ if $P \le Z_\infty(G)$. -/
def Subgroup.IsHypercentral {G : Type*} [Group G] (P : Subgroup G) : Prop :=
  P ≤ Subgroup.hypercenter G

/-- Definitional unfolding of `Subgroup.IsHypercentral`. -/
theorem Subgroup.isHypercentral_def {G : Type*} [Group G] (P : Subgroup G) :
    P.IsHypercentral = (P ≤ Subgroup.hypercenter G) :=
  rfl

variable {G H : Type*} [Group G] [Group H]

/-- A subgroup $P \le G$ is hypercentral in $G$ if and only if $P \le Z_\infty(G)$. -/
@[simp, grind =]
theorem Subgroup.isHypercentral_iff {P : Subgroup G} :
    P.IsHypercentral ↔ P ≤ Subgroup.hypercenter G :=
  Iff.rfl

/-- Every term $Z_n(G)$ of the upper central series is contained in `Subgroup.hypercenter G`. -/
theorem Subgroup.upperCentralSeries_le_hypercenter (n : ℕ) :
    Subgroup.upperCentralSeries G n ≤ Subgroup.hypercenter G :=
  le_iSup (Subgroup.upperCentralSeries G) n

/-- The center $Z(G)$ is contained in `Subgroup.hypercenter G`. -/
theorem Subgroup.center_le_hypercenter :
    Subgroup.center G ≤ Subgroup.hypercenter G :=
  Subgroup.upperCentralSeries_one G ▸ Subgroup.upperCentralSeries_le_hypercenter 1

/-- Directed membership characterization of `Subgroup.hypercenter G`: $x \in Z_\infty(G)$ if and
only if $x \in Z_n(G)$ for some $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem Subgroup.mem_hypercenter_iff {x : G} :
    x ∈ Subgroup.hypercenter G ↔ ∃ n : ℕ, x ∈ Subgroup.upperCentralSeries G n :=
  Subgroup.mem_iSup_of_directed (Subgroup.upperCentralSeries_mono G).directed_le

/-- Pulling the hypercenter back along a group isomorphism yields the hypercenter of the domain. -/
@[simp, grind =]
theorem Subgroup.comap_hypercenter_mulEquiv (e : H ≃* G) :
    (Subgroup.hypercenter G).comap (e : H →* G) = Subgroup.hypercenter H := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_hypercenter_iff]
  refine exists_congr fun n ↦ ?_
  rw [← Subgroup.comap_upperCentralSeries e n, Subgroup.mem_comap]

/-- Pushing the hypercenter forward along a group isomorphism yields the hypercenter of the
codomain. -/
@[simp, grind =]
theorem Subgroup.map_hypercenter_mulEquiv (e : G ≃* H) :
    (Subgroup.hypercenter G).map (e : G →* H) = Subgroup.hypercenter H := by
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_hypercenter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_hypercenter_iff.mp hx
    refine ⟨n, ?_⟩
    rw [← Subgroup.comap_upperCentralSeries e.symm n, Subgroup.mem_comap]
    simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨e.symm y, Subgroup.mem_hypercenter_iff.mpr ⟨n, ?_⟩, e.apply_symm_apply y⟩
    rw [← Subgroup.comap_upperCentralSeries e n, Subgroup.mem_comap]
    simpa using hn

/-- Group isomorphisms preserve hypercentrality of subgroups. -/
@[grind =]
theorem MulEquiv.isHypercentral_map_iff (e : G ≃* H) {P : Subgroup G} :
    (P.map (e : G →* H)).IsHypercentral ↔ P.IsHypercentral := by
  rw [Subgroup.isHypercentral_iff, Subgroup.isHypercentral_iff,
    ← Subgroup.map_hypercenter_mulEquiv e, Subgroup.map_le_map_iff_of_injective e.injective]

namespace Subgroup

/-- The hypercenter $Z_\infty(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicHypercenter :
    (Subgroup.hypercenter G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr Subgroup.map_hypercenter_mulEquiv

/-- The hypercenter $Z_\infty(G)$ is a normal subgroup of $G$. -/
instance instNormalHypercenter :
    (Subgroup.hypercenter G).Normal :=
  Subgroup.normal_of_characteristic _

end Subgroup

/-- Under the canonical projection $\pi : G \to G / Z(G)$, the preimage of $Z_\infty(G / Z(G))$
equals $Z_\infty(G)$. -/
@[simp, grind =]
theorem Subgroup.comap_hypercenter_quotient_center :
    (Subgroup.hypercenter (G ⧸ Subgroup.center G)).comap
      (QuotientGroup.mk' (Subgroup.center G)) = Subgroup.hypercenter G := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_hypercenter_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [← Subgroup.comap_upperCentralSeries_quotient_center]
    exact hn
  · rintro ⟨n, hn⟩
    rcases n with _ | n
    · rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hn
      exact ⟨0, by simp [hn]⟩
    · refine ⟨n, ?_⟩
      change x ∈ (Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) n).comap
        (QuotientGroup.mk' (Subgroup.center G))
      rwa [Subgroup.comap_upperCentralSeries_quotient_center]

/-- Under the canonical projection $\pi : G \to G / Z(G)$, the image of $Z_\infty(G)$ equals
$Z_\infty(G / Z(G))$. -/
@[simp, grind =]
theorem Subgroup.map_hypercenter_quotient_center :
    (Subgroup.hypercenter G).map (QuotientGroup.mk' (Subgroup.center G)) =
      Subgroup.hypercenter (G ⧸ Subgroup.center G) := by
  rw [← Subgroup.comap_hypercenter_quotient_center,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]

/-- In any nilpotent group $G$, the hypercenter equals $\top$. -/
theorem Subgroup.isHypercentral_eq_top_of_isNilpotent [Group.IsNilpotent G] :
    Subgroup.hypercenter G = ⊤ := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  exact top_unique (hn ▸ Subgroup.upperCentralSeries_le_hypercenter n)

end HypercenterBasic

/-! ### Subgroup restriction, finite stabilization, and Fitting containment -/

section HypercenterSubgroupAndFinite

variable {G : Type*} [Group G]

private lemma subgroupOf_upperCentralSeries_le (K : Subgroup G) :
    ∀ n : ℕ, (Subgroup.upperCentralSeries G n).subgroupOf K ≤ Subgroup.upperCentralSeries K n
  | 0 => by simp
  | n + 1 => fun x hx ↦ by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    refine subgroupOf_upperCentralSeries_le K n ?_
    rw [Subgroup.mem_subgroupOf]
    simpa [commutatorElement_def] using Subgroup.mem_upperCentralSeries_succ_iff.mp hx y.val

/-- For every subgroup $H \le G$, intersecting the ambient hypercenter $Z_\infty(G)$ with $H$ lies
in $Z_\infty(H)$. -/
theorem Subgroup.subgroupOf_hypercenter_le (H : Subgroup G) :
    (Subgroup.hypercenter G).subgroupOf H ≤ Subgroup.hypercenter H := by
  intro x hx
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_hypercenter_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact Subgroup.mem_hypercenter_iff.mpr ⟨n, subgroupOf_upperCentralSeries_le H n hn⟩

section Finite

variable [Finite G]

private lemma card_upperCentralSeries_ge_of_strictMono {k : ℕ}
    (h : ∀ i < k, Subgroup.upperCentralSeries G i < Subgroup.upperCentralSeries G (i + 1)) :
    ∀ j ≤ k, j + 1 ≤ Nat.card ↥(Subgroup.upperCentralSeries G j)
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := card_upperCentralSeries_ge_of_strictMono h j (Nat.le_of_succ_le hj)
    have hlt := h j (Nat.lt_of_succ_le hj)
    have hcard_lt : Nat.card ↥(Subgroup.upperCentralSeries G j) <
        Nat.card ↥(Subgroup.upperCentralSeries G (j + 1)) := by
      by_contra! hge
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hge)
    omega

private lemma upperCentralSeries_eq_card_of_ge {n : ℕ} (hn : Nat.card G ≤ n) :
    Subgroup.upperCentralSeries G (Nat.card G) = Subgroup.upperCentralSeries G n := by
  classical
  by_cases hall : ∀ i < Nat.card G,
      Subgroup.upperCentralSeries G i < Subgroup.upperCentralSeries G (i + 1)
  · have hge := card_upperCentralSeries_ge_of_strictMono hall (Nat.card G) le_rfl
    have hle : Nat.card ↥(Subgroup.upperCentralSeries G (Nat.card G)) ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
    omega
  · push Not at hall
    obtain ⟨i, hi, hnotlt⟩ := hall
    have heq : Subgroup.upperCentralSeries G i = Subgroup.upperCentralSeries G (i + 1) :=
      eq_of_le_of_not_lt (Subgroup.upperCentralSeries_mono G (Nat.le_succ i)) hnotlt
    have h1 := Subgroup.upperCentralSeries.eq_ge_of_eq_succ hi.le heq
    have h2 := Subgroup.upperCentralSeries.eq_ge_of_eq_succ (hi.le.trans hn) heq
    exact h1.symm.trans h2

/-- In a finite group $G$, the upper central series stabilizes by step `Nat.card G`, so
$Z_\infty(G) = Z_{|G|}(G)$. -/
theorem Subgroup.hypercenter_eq_upperCentralSeries_card :
    Subgroup.hypercenter G = Subgroup.upperCentralSeries G (Nat.card G) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (Subgroup.upperCentralSeries_le_hypercenter _)
  rcases le_or_gt n (Nat.card G) with hle | hgt
  · exact Subgroup.upperCentralSeries_mono G hle
  · exact (upperCentralSeries_eq_card_of_ge hgt.le).symm.le

/-- In a finite group $G$, a subgroup $P \le G$ is hypercentral if and only if $P \le Z_n(G)$ for
some $n \in \mathbb{N}$. -/
theorem Subgroup.isHypercentral_iff_exists_le_upperCentralSeries {P : Subgroup G} :
    P.IsHypercentral ↔ ∃ n : ℕ, P ≤ Subgroup.upperCentralSeries G n := by
  rw [Subgroup.isHypercentral_iff, Subgroup.hypercenter_eq_upperCentralSeries_card]
  refine ⟨fun h ↦ ⟨Nat.card G, h⟩, fun ⟨n, hn⟩ ↦ hn.trans ?_⟩
  rw [← Subgroup.hypercenter_eq_upperCentralSeries_card]
  exact Subgroup.upperCentralSeries_le_hypercenter n

/-- Every hypercentral subgroup $P$ of a finite group $G$ is nilpotent. -/
theorem Subgroup.IsHypercentral.isNilpotent {P : Subgroup G} (hP : P.IsHypercentral) :
    Group.IsNilpotent P := by
  obtain ⟨n, hn⟩ := Subgroup.isHypercentral_iff_exists_le_upperCentralSeries.mp hP
  refine ⟨n, eq_top_iff.mpr ?_⟩
  refine le_trans ?_ (subgroupOf_upperCentralSeries_le P n)
  intro x _
  exact hn x.property

namespace Subgroup

/-- In a finite group $G$, the hypercenter $Z_\infty(G)$ is nilpotent. -/
instance instIsNilpotentHypercenter :
    Group.IsNilpotent ↥(Subgroup.hypercenter G) :=
  Subgroup.IsHypercentral.isNilpotent (Subgroup.isHypercentral_iff.mpr le_rfl)

end Subgroup

/-- In any finite group $G$, the hypercenter $Z_\infty(G)$ is contained in the Fitting subgroup
$F(G)$. -/
theorem Subgroup.hypercenter_le_fittingSubgroup :
    Subgroup.hypercenter G ≤ Subgroup.fittingSubgroup G :=
  Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

end Finite

/-! ### Nilpotency lifting across upper-central and hypercentral normal subgroups -/

private lemma comap_upperCentralSeries_quotient_le {P : Subgroup G} [P.Normal] {m : ℕ}
    (hP : P ≤ Subgroup.upperCentralSeries G m) :
    ∀ k : ℕ, (Subgroup.upperCentralSeries (G ⧸ P) k).comap (QuotientGroup.mk' P) ≤
      Subgroup.upperCentralSeries G (m + k)
  | 0 => by
    rw [Subgroup.upperCentralSeries_zero, MonoidHom.comap_bot, QuotientGroup.ker_mk', Nat.add_zero]
    exact hP
  | k + 1 => fun x hx ↦ by
    rw [Nat.add_succ, Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    refine comap_upperCentralSeries_quotient_le hP k ?_
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx (QuotientGroup.mk' P y)

/-- If $P \trianglelefteq G$ satisfies $P \le Z_m(G)$ and $G / P$ is nilpotent, then $G$ is
nilpotent. -/
theorem Group.isNilpotent_of_isNilpotent_quotient_of_le_upperCentralSeries
    {P : Subgroup G} [P.Normal] {m : ℕ} (hP : P ≤ Subgroup.upperCentralSeries G m)
    [Group.IsNilpotent (G ⧸ P)] : Group.IsNilpotent G := by
  obtain ⟨k, hk⟩ := Group.IsNilpotent.nilpotent (G ⧸ P)
  refine ⟨m + k, eq_top_iff.mpr ?_⟩
  calc (⊤ : Subgroup G) = (⊤ : Subgroup (G ⧸ P)).comap (QuotientGroup.mk' P) :=
        (Subgroup.comap_top _).symm
    _ = (Subgroup.upperCentralSeries (G ⧸ P) k).comap (QuotientGroup.mk' P) := by rw [hk]
    _ ≤ Subgroup.upperCentralSeries G (m + k) := comap_upperCentralSeries_quotient_le hP k

/-- If $P \trianglelefteq G$ satisfies $P \le Z_m(G)$ and the image of $H \le G$ in $G / P$ is
nilpotent, then $H$ is nilpotent. -/
theorem Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_le_upperCentralSeries
    {P H : Subgroup G} [P.Normal] {m : ℕ} (hP : P ≤ Subgroup.upperCentralSeries G m)
    [Group.IsNilpotent ↥(H.map (QuotientGroup.mk' P))] : Group.IsNilpotent H := by
  let K : Subgroup H := P.subgroupOf H
  have hKnorm : K.Normal := Subgroup.normal_subgroupOf
  have hK_le : K ≤ Subgroup.upperCentralSeries H m :=
    (Subgroup.subgroupOf_mono H hP).trans (subgroupOf_upperCentralSeries_le H m)
  let φ : H →* ↥(H.map (QuotientGroup.mk' P)) :=
    ((QuotientGroup.mk' P).comp H.subtype).codRestrict (H.map (QuotientGroup.mk' P))
      fun x ↦ ⟨x.val, x.property, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hφ_ker : φ.ker = K := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x.val
  have hQ_nil : Group.IsNilpotent (H ⧸ K) :=
    (Group.isNilpotent_congr
      ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj))).mpr inferInstance
  exact Group.isNilpotent_of_isNilpotent_quotient_of_le_upperCentralSeries hK_le

/-- In a finite group $G$, if $P \trianglelefteq G$ is hypercentral and $G / P$ is nilpotent, then
$G$ is nilpotent. -/
theorem Group.isNilpotent_of_isNilpotent_quotient_of_isHypercentral [Finite G]
    {P : Subgroup G} [P.Normal] (hP : P.IsHypercentral) [Group.IsNilpotent (G ⧸ P)] :
    Group.IsNilpotent G := by
  obtain ⟨m, hm⟩ := Subgroup.isHypercentral_iff_exists_le_upperCentralSeries.mp hP
  exact Group.isNilpotent_of_isNilpotent_quotient_of_le_upperCentralSeries hm

/-- In a finite group $G$, if $P \trianglelefteq G$ is hypercentral and the image of $H \le G$ in
$G / P$ is nilpotent, then $H$ is nilpotent. -/
theorem Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_isHypercentral [Finite G]
    {P H : Subgroup G} [P.Normal] (hP : P.IsHypercentral)
    [Group.IsNilpotent ↥(H.map (QuotientGroup.mk' P))] : Group.IsNilpotent H := by
  obtain ⟨m, hm⟩ := Subgroup.isHypercentral_iff_exists_le_upperCentralSeries.mp hP
  exact Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_le_upperCentralSeries hm

end HypercenterSubgroupAndFinite

/-! ### Center intersection and Baer's normal $p$-subgroup automizer criterion -/

section CenterIntersectionAndBaer

/-- Every nontrivial hypercentral normal subgroup $P \trianglelefteq G$ intersects the center
$Z(G)$ nontrivially. -/
theorem Subgroup.IsHypercentral.inf_center_ne_bot {G : Type*} [Group G]
    {P : Subgroup G} [P.Normal] (hP : P.IsHypercentral) (hne : P ≠ ⊥) :
    P ⊓ Subgroup.center G ≠ ⊥ := by
  intro hbot
  apply hne
  rw [eq_bot_iff]
  intro x hxP
  obtain ⟨n, hxZ⟩ := Subgroup.mem_hypercenter_iff.mp (hP hxP)
  have hmem : x ∈ P ⊓ Subgroup.upperCentralSeries G n := ⟨hxP, hxZ⟩
  rwa [Subgroup.inf_upperCentralSeries_eq_bot_of_inf_center_eq_bot hbot n] at hmem

private lemma exists_ne_one_mem_center_of_isPGroup_quotient_centralizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    (hQ : IsPGroup p (G ⧸ Subgroup.centralizer (P : Set G))) (hne : P ≠ ⊥) :
    ∃ z : G, z ∈ P ∧ z ∈ Subgroup.center G ∧ z ≠ 1 := by
  let C : Subgroup G := Subgroup.centralizer (P : Set G)
  let Q := G ⧸ C
  let ρ : Q →* MulAut P :=
    QuotientGroup.lift C (MulAut.conjNormal (H := P)) fun c hc ↦ by
      ext x
      change c * x.val * c⁻¹ = x.val
      have hxc : x.val * c = c * x.val := Subgroup.mem_centralizer_iff.mp hc x.val x.property
      calc c * x.val * c⁻¹ = (x.val * c) * c⁻¹ := by rw [hxc]
        _ = x.val := by group
  let _ : MulAction Q P := MulAction.compHom P ρ
  have h1_fixed : (1 : P) ∈ MulAction.fixedPoints Q P := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact map_one (MulAut.conjNormal g)
  have hP_nt : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hne
  have hp_dvd : p ∣ Nat.card P := by
    obtain ⟨k, hk_pos, hk⟩ := hP.nontrivial_iff_card.mp hP_nt
    exact hk.symm ▸ dvd_pow_self p hk_pos.ne'
  obtain ⟨x, hx_fix, hx_ne⟩ :=
    hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point P hp_dvd h1_fixed
  refine ⟨x.val, x.property, ?_, fun hval ↦ hx_ne (Subtype.ext hval.symm)⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have hfix_g : (QuotientGroup.mk' C g) • x = x := hx_fix (QuotientGroup.mk' C g)
  have hval : g * x.val * g⁻¹ = x.val := congrArg Subtype.val hfix_g
  calc g * x.val = (g * x.val * g⁻¹) * g := by group
    _ = x.val * g := by rw [hval]

private lemma isHypercentral_of_card_le {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) {G : Type*} [Group G] [Finite G] {P : Subgroup G} [P.Normal],
      Nat.card P ≤ m → IsPGroup p P →
      IsPGroup p (G ⧸ Subgroup.centralizer (P : Set G)) → P.IsHypercentral
  | 0, _, _, _, _, _, hm, _, _ => absurd hm (not_le_of_gt Nat.card_pos)
  | m + 1, G, _, _, P, _, hm, hP, hQ => by
    by_cases hbot : P = ⊥
    · rw [Subgroup.isHypercentral_iff, hbot]
      exact bot_le
    · obtain ⟨z, hzP, hzZ, hz_ne⟩ :=
        exists_ne_one_mem_center_of_isPGroup_quotient_centralizer hP hQ hbot
      let π := QuotientGroup.mk' (Subgroup.center G)
      have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
      let Pbar : Subgroup (G ⧸ Subgroup.center G) := P.map π
      have hPbar_norm : Pbar.Normal := Subgroup.Normal.map inferInstance π hsurj
      have hPbar_p : IsPGroup p Pbar := hP.map π
      let φ : P →* Pbar := (π.comp P.subtype).codRestrict Pbar fun x ↦ ⟨x.val, x.property, rfl⟩
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hz_ker : (⟨z, hzP⟩ : P) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        exact (QuotientGroup.eq_one_iff z).mpr hzZ
      have hker_nt : φ.ker ≠ ⊥ := by
        intro hker_bot
        rw [hker_bot, Subgroup.mem_bot, Subtype.ext_iff] at hz_ker
        exact hz_ne hz_ker
      have hcard_ker : 1 < Nat.card ↥φ.ker := φ.ker.one_lt_card_iff_ne_bot.mpr hker_nt
      have hcard_P_eq : Nat.card P = Nat.card Pbar * Nat.card ↥φ.ker := by
        rw [φ.ker.card_eq_card_quotient_mul_card_subgroup]
        congr 1
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      have hcard_lt : Nat.card Pbar < Nat.card P := by
        rw [hcard_P_eq]
        exact lt_mul_of_one_lt_right Nat.card_pos hcard_ker
      let C : Subgroup G := Subgroup.centralizer (P : Set G)
      let Cbar : Subgroup (G ⧸ Subgroup.center G) := Subgroup.centralizer (Pbar : Set _)
      have hC_le : C ≤ Cbar.comap π := by
        intro c hc
        rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        rintro _ ⟨x, hx, rfl⟩
        rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hc x hx]
      let ψ : G ⧸ C →* (G ⧸ Subgroup.center G) ⧸ Cbar :=
        QuotientGroup.lift C ((QuotientGroup.mk' Cbar).comp π) fun c hc ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff]
          exact hC_le hc
      have hψ_surj : Function.Surjective ψ := by
        intro u
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
        exact ⟨QuotientGroup.mk' C g, rfl⟩
      have hQbar : IsPGroup p ((G ⧸ Subgroup.center G) ⧸ Cbar) :=
        hQ.of_surjective ψ hψ_surj
      have hPbar_hyp : Pbar.IsHypercentral :=
        isHypercentral_of_card_le m (by omega) hPbar_p hQbar
      rw [Subgroup.isHypercentral_iff] at hPbar_hyp ⊢
      rw [← Subgroup.comap_hypercenter_quotient_center, ← Subgroup.map_le_iff_le_comap]
      exact hPbar_hyp

/-- **Baer's normal $p$-subgroup automizer criterion**: in a finite group $G$, if $p$ is prime,
$P \trianglelefteq G$ is a normal $p$-subgroup, and $G / C_G(P)$ is a $p$-group, then $P$ is
hypercentral in $G$. -/
theorem Subgroup.isHypercentral_of_isPGroup_quotient_centralizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    (hQ : IsPGroup p (G ⧸ Subgroup.centralizer (P : Set G))) : P.IsHypercentral :=
  isHypercentral_of_card_le (Nat.card P) le_rfl hP hQ

/-- Explicit-prime version of `Subgroup.isHypercentral_of_isPGroup_quotient_centralizer` taking
`(hp : p.Prime)` directly without requiring `[Fact p.Prime]`. -/
theorem Subgroup.isHypercentral_of_isPGroup_quotient_centralizer_of_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    (hQ : IsPGroup p (G ⧸ Subgroup.centralizer (P : Set G))) : P.IsHypercentral :=
  let _ : Fact p.Prime := ⟨hp⟩
  Subgroup.isHypercentral_of_isPGroup_quotient_centralizer hP hQ

end CenterIntersectionAndBaer

/-! ### Domain-authentic `[Nontrivial]` hypercentrality witnesses -/

namespace DihedralGroup

/-- Positive `[Nontrivial]` non-abelian witness: the dihedral group `DihedralGroup 4` of order $8$
has `Subgroup.hypercenter (DihedralGroup 4) = ⊤`. -/
@[simp]
theorem hypercenter_four_eq_top : Subgroup.hypercenter (DihedralGroup 4) = ⊤ := by
  have hZ2 : Subgroup.upperCentralSeries (DihedralGroup 4) 2 = ⊤ := by
    have hcomm_le : (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≤
        Subgroup.center (DihedralGroup 4) := by
      rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
      rintro x - y -
      rw [Subgroup.mem_center_iff]
      intro z
      exact (by decide : ∀ a b c : DihedralGroup 4, c * ⁅a, b⁆ = ⁅a, b⁆ * c) x y z
    exact Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp
      ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries_succ_eq_bot hcomm_le)
  exact top_unique (hZ2 ▸ Subgroup.upperCentralSeries_le_hypercenter 2)

/-- Positive `[Nontrivial]` witness for `Subgroup.IsHypercentral`: the full subgroup `⊤` of
`DihedralGroup 4` is hypercentral. -/
theorem isHypercentral_top_four : (⊤ : Subgroup (DihedralGroup 4)).IsHypercentral := by
  rw [Subgroup.isHypercentral_iff, hypercenter_four_eq_top]

end DihedralGroup

namespace Equiv.Perm

/-- Negative `[Nontrivial]` witness: the symmetric group `Equiv.Perm (Fin 3)` has trivial
hypercenter `Subgroup.hypercenter (Equiv.Perm (Fin 3)) = ⊥`. -/
@[simp]
theorem hypercenter_fin_three_eq_bot : Subgroup.hypercenter (Equiv.Perm (Fin 3)) = ⊥ := by
  have htop : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊓ Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [top_inf_eq, Equiv.Perm.center_fin_three_eq_bot]
  refine eq_bot_iff.mpr (iSup_le fun n ↦ ?_)
  have hn := Subgroup.inf_upperCentralSeries_eq_bot_of_inf_center_eq_bot htop n
  rw [top_inf_eq] at hn
  exact hn.le

/-- Negative `[Nontrivial]` witness for `Subgroup.IsHypercentral`: the full subgroup `⊤` of
`Equiv.Perm (Fin 3)` is not hypercentral. -/
theorem not_isHypercentral_top_fin_three :
    ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsHypercentral := by
  rw [Subgroup.isHypercentral_iff, hypercenter_fin_three_eq_bot, top_le_iff]
  exact (bot_ne_top : (⊥ : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊤)

end Equiv.Perm

end

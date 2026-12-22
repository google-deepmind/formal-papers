module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Commutator.GradedLie
import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Two-Step Centralizers and Blackburn's Fundamental Theorem in Maximal Class

For a group $G$ and $k \in \mathbb{N}$ (in Mathlib's $0$-indexed lower central series
$\gamma_0(G) = G$, $\gamma_1(G) = [G, G]$, $\gamma_{k+1}(G) = [\gamma_k(G), G]$), the $k$-th
*two-step centralizer* (`Group.twoStepCentralizer G k`) consists of the elements centralizing
$\gamma_k(G) / \gamma_{k+2}(G)$, and $P_1(G) \coloneqq \mathrm{twoStepCentralizer}(G, 1)$
(`Group.firstTwoStepCentralizer G`) is Blackburn's fundamental subgroup centralizing
$\gamma_1(G) / \gamma_3(G)$.

In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), every two-step centralizer
with $1 \le k \le n - 3$ has prime index $p$. When $p$ is an *odd* prime, Blackburn (1958; Huppert
III.14.13–14) proved $[P_1(G), \gamma_k(G)] \le \gamma_{k+2}(G)$ (so $\mathrm{twoStepCentralizer}(G,
k) = P_1(G)$) for all $1 \le k \le n - 4$, yielding uniform Blackburn generating pairs $(s, s_1)$.

## Main declarations

* `Subgroup.centralizerMod`, `Subgroup.centralizerMod_def`, `Subgroup.mem_centralizerMod_iff`,
  `Subgroup.mem_centralizerMod_iff_conj`, `Subgroup.le_centralizerMod_iff`,
  `Subgroup.centralizerMod_antitone_left`, `Subgroup.centralizerMod_mono_right`,
  `Subgroup.centralizerMod_bot`, `Subgroup.instNormalCentralizerMod`,
  `Subgroup.map_centralizerMod`.
* `Group.twoStepCentralizer`, `Group.twoStepCentralizer_eq_centralizerMod`,
  `Group.twoStepCentralizer_def`, `Group.mem_twoStepCentralizer_iff`,
  `Group.le_twoStepCentralizer_iff`, `Group.le_twoStepCentralizer_iff_commutator_le`,
  `Group.twoStepCentralizer_characteristic`, `Group.twoStepCentralizer_normal`,
  `Group.commutator_le_twoStepCentralizer`, `Group.twoStepCentralizer_eq_top_of_isMulCommutative`,
  `Group.comap_twoStepCentralizer_mk'`, `Group.map_twoStepCentralizer_mk'`.
* `Group.firstTwoStepCentralizer`, `Group.firstTwoStepCentralizer_def`,
  `Group.mem_firstTwoStepCentralizer_iff`, `Group.le_firstTwoStepCentralizer_iff`,
  `Group.firstTwoStepCentralizer_characteristic`, `Group.firstTwoStepCentralizer_normal`,
  `Group.commutator_le_firstTwoStepCentralizer`,
  `Group.firstTwoStepCentralizer_eq_top_of_isMulCommutative`,
  `Group.comap_firstTwoStepCentralizer_mk'`, `Group.map_firstTwoStepCentralizer_mk'`,
  `Group.blackburnSeq`, `Group.blackburnSeq_def`, `Group.blackburnSeq_zero`,
  `Group.blackburnSeq_succ`, `Group.blackburnSeq_mem_lowerCentralSeries`,
  `MonoidHom.map_blackburnSeq`.
* `IsMaximalClassPGroup.natCard_quotient_lowerCentralSeries`,
  `IsMaximalClassPGroup.nilpotencyClass_quotient_lowerCentralSeries`,
  `IsMaximalClassPGroup.quotient_lowerCentralSeries`,
  `IsMaximalClassPGroup.natCard_lowerCentralSeries_factor`,
  `IsMaximalClassPGroup.isCyclic_lowerCentralSeries_factor`,
  `IsMaximalClassPGroup.lowerCentralSeries_eq_sup_zpowers`,
  `IsMaximalClassPGroup.twoStepCentralizer_ne_top`,
  `IsMaximalClassPGroup.index_twoStepCentralizer`,
  `IsMaximalClassPGroup.natCard_twoStepCentralizer`,
  `IsMaximalClassPGroup.firstTwoStepCentralizer_ne_top`,
  `IsMaximalClassPGroup.index_firstTwoStepCentralizer`,
  `IsMaximalClassPGroup.natCard_firstTwoStepCentralizer`.
* `IsMaximalClassPGroup.commutator_firstTwoStepCentralizer_lowerCentralSeries_le`,
  `IsMaximalClassPGroup.twoStepCentralizer_eq_firstTwoStepCentralizer`,
  `IsMaximalClassPGroup.closure_pair_eq_top_of_firstTwoStepCentralizer`,
  `IsMaximalClassPGroup.blackburnSeq_mem_and_notMem_lowerCentralSeries`,
  `IsMaximalClassPGroup.exists_blackburn_generators`.
* `Group.UnipotentShiftFiveThree`, `Group.natCard_unipotentShiftFiveThree`,
  `Group.nilpotencyClass_unipotentShiftFiveThree`,
  `Group.isMaximalClassPGroup_five_unipotentShiftFiveThree`,
  `Group.index_firstTwoStepCentralizer_unipotentShiftFiveThree`,
  `Group.firstTwoStepCentralizer_unipotentShiftFiveThree_ne_top`,
  `Group.firstTwoStepCentralizer_fin_four_zmod_five`,
  `Group.firstTwoStepCentralizer_heisenbergGroup_zmod`.
-/

public section

open Subgroup PaperLib.Subgroup
open scoped commutatorElement

/-! ### 1. Modular Section Centralizers (`Subgroup.centralizerMod`) -/

namespace Subgroup

section CentralizerMod

variable {G : Type*} [Group G]

/-- Given subgroups $H, K \le G$ with $K \trianglelefteq G$, `centralizerMod H K` is the
modular (section) centralizer $C_G(H / K) = \{ g \in G \mid \forall h \in H,\; [g, h] \in K \}$,
defined as the preimage under $G \twoheadrightarrow G / K$ of the centralizer of $H K / K$ in
$G / K$. -/
@[expose] def centralizerMod (H K : Subgroup G) [K.Normal] : Subgroup G :=
  (centralizer ((H.map (QuotientGroup.mk' K)) : Set (G ⧸ K))).comap (QuotientGroup.mk' K)

/-- Unfolding equation for `Subgroup.centralizerMod`. -/
theorem centralizerMod_def (H K : Subgroup G) [K.Normal] :
    centralizerMod H K =
      (centralizer ((H.map (QuotientGroup.mk' K)) : Set (G ⧸ K))).comap (QuotientGroup.mk' K) :=
  rfl

/-- Commutator-form membership characterization for `Subgroup.centralizerMod`. -/
theorem mem_centralizerMod_iff {H K : Subgroup G} [K.Normal] {g : G} :
    g ∈ centralizerMod H K ↔ ∀ h ∈ H, ⁅g, h⁆ ∈ K := by
  simp only [centralizerMod, mem_comap, mem_centralizer_iff_commutator_eq_one', SetLike.mem_coe,
    mem_map, QuotientGroup.mk'_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun h _ ↦ ?_
  change (QuotientGroup.mk' K) g * (QuotientGroup.mk' K) h *
      ((QuotientGroup.mk' K) g)⁻¹ * ((QuotientGroup.mk' K) h)⁻¹ = 1 ↔ ⁅g, h⁆ ∈ K
  rw [← commutatorElement_def, ← map_commutatorElement, ← MonoidHom.mem_ker,
    QuotientGroup.ker_mk']

/-- Conjugation-form membership characterization for `Subgroup.centralizerMod`. -/
theorem mem_centralizerMod_iff_conj {H K : Subgroup G} [K.Normal] {g : G} :
    g ∈ centralizerMod H K ↔ ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ K := by
  simp only [mem_centralizerMod_iff, commutatorElement_def]

@[simp]
theorem le_centralizerMod_iff {L H K : Subgroup G} [K.Normal] :
    L ≤ centralizerMod H K ↔ ⁅L, H⁆ ≤ K := by
  rw [commutator_le]
  exact ⟨fun hL g hg h hh ↦ mem_centralizerMod_iff.mp (hL hg) h hh,
    fun hcomm g hg ↦ mem_centralizerMod_iff.mpr fun h hh ↦ hcomm g hg h hh⟩

/-- `Subgroup.centralizerMod` is antitone in its left (centralized) subgroup argument. -/
theorem centralizerMod_antitone_left {H₁ H₂ K : Subgroup G} [K.Normal] (h : H₁ ≤ H₂) :
    centralizerMod H₂ K ≤ centralizerMod H₁ K :=
  fun _ hg ↦ mem_centralizerMod_iff.mpr fun x hx ↦ mem_centralizerMod_iff.mp hg x (h hx)

/-- `Subgroup.centralizerMod` is monotone in its right (modulus) normal subgroup argument. -/
theorem centralizerMod_mono_right {H K₁ K₂ : Subgroup G} [K₁.Normal] [K₂.Normal] (h : K₁ ≤ K₂) :
    centralizerMod H K₁ ≤ centralizerMod H K₂ :=
  fun _ hg ↦ mem_centralizerMod_iff.mpr fun x hx ↦ h (mem_centralizerMod_iff.mp hg x hx)

@[simp]
theorem centralizerMod_bot (H : Subgroup G) :
    centralizerMod H (⊥ : Subgroup G) = centralizer (H : Set G) := by
  ext g
  simp [mem_centralizerMod_iff, mem_centralizer_iff_commutator_eq_one']

/-- If both $H$ and $K$ are normal in $G$, then `Subgroup.centralizerMod H K` is normal in $G$. -/
instance instNormalCentralizerMod {H K : Subgroup G} [H.Normal] [K.Normal] :
    (centralizerMod H K).Normal := by
  have : (H.map (QuotientGroup.mk' K)).Normal :=
    Normal.map ‹_› (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  exact Normal.comap inferInstance (QuotientGroup.mk' K)

/-- Transport of `Subgroup.centralizerMod` along a multiplicative group equivalence. -/
theorem map_centralizerMod {G' : Type*} [Group G'] (H K : Subgroup G) [K.Normal]
    (e : G ≃* G') [(K.map e.toMonoidHom).Normal] :
    (centralizerMod H K).map e.toMonoidHom =
      centralizerMod (H.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  ext x
  simp only [mem_map, MulEquiv.coe_toMonoidHom, mem_centralizerMod_iff]
  refine ⟨fun ⟨g, hg, hgx⟩ y ⟨h, hh, hhy⟩ ↦ ?_,
    fun hx ↦ ⟨e.symm x, fun h hh ↦ ?_, e.apply_symm_apply x⟩⟩
  · subst hgx hhy; rw [← map_commutatorElement]; exact ⟨⁅g, h⁆, hg h hh, rfl⟩
  · obtain ⟨k, hk, hkeq⟩ := hx (e h) ⟨h, hh, rfl⟩
    have hEq : ⁅e.symm x, h⁆ = k :=
      e.injective (by rw [map_commutatorElement, e.apply_symm_apply, ← hkeq])
    exact hEq ▸ hk

end CentralizerMod

end Subgroup

/-! ### 2. Two-Step Centralizers and Blackburn Commutator Sequences -/

namespace Group

section TwoStepCentralizer

/-- The $k$-th **two-step centralizer** of a group $G$ (`0`-indexed `lowerCentralSeries`):
the modular centralizer $C_G(\gamma_k(G) / \gamma_{k+2}(G))$ (`Subgroup.centralizerMod`),
consisting of elements $g \in G$ satisfying $[x, g] \in \gamma_{k+2}(G)$ for all
$x \in \gamma_k(G)$. -/
def twoStepCentralizer (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  Subgroup.centralizerMod ((⊤ : Subgroup G).lowerCentralSeries k)
    ((⊤ : Subgroup G).lowerCentralSeries (k + 2))

/-- Modular-centralizer unfolding for `Group.twoStepCentralizer`. -/
theorem twoStepCentralizer_eq_centralizerMod (G : Type*) [Group G] (k : ℕ) :
    twoStepCentralizer G k =
      Subgroup.centralizerMod ((⊤ : Subgroup G).lowerCentralSeries k)
        ((⊤ : Subgroup G).lowerCentralSeries (k + 2)) := by
  rw [twoStepCentralizer]

/-- Carrier equation for `Group.twoStepCentralizer`. -/
theorem twoStepCentralizer_def (G : Type*) [Group G] (k : ℕ) :
    (twoStepCentralizer G k : Set G) =
      { g : G | ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries k,
        ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) } := by
  ext g
  simp only [SetLike.mem_coe, twoStepCentralizer_eq_centralizerMod, Subgroup.mem_centralizerMod_iff,
    Set.mem_ofPred_eq]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← commutatorElement_inv, inv_mem_iff]

@[simp, grind =]
theorem mem_twoStepCentralizer_iff {G : Type*} [Group G] {k : ℕ} {g : G} :
    g ∈ twoStepCentralizer G k ↔
      ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries k,
        ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  rw [← SetLike.mem_coe, twoStepCentralizer_def, Set.mem_ofPred_eq]

/-- A subgroup $H \le G$ lies in `Group.twoStepCentralizer G k` if and only if
$[\gamma_k(G), H] \le \gamma_{k+2}(G)$. -/
theorem le_twoStepCentralizer_iff {G : Type*} [Group G] {k : ℕ} {H : Subgroup G} :
    H ≤ twoStepCentralizer G k ↔
      ⁅(⊤ : Subgroup G).lowerCentralSeries k, H⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  rw [twoStepCentralizer_eq_centralizerMod, Subgroup.le_centralizerMod_iff,
    Subgroup.commutator_comm]

/-- Symmetric commutator characterization of `H ≤ Group.twoStepCentralizer G k`. -/
theorem le_twoStepCentralizer_iff_commutator_le {G : Type*} [Group G] {k : ℕ} {H : Subgroup G} :
    H ≤ twoStepCentralizer G k ↔
      ⁅H, (⊤ : Subgroup G).lowerCentralSeries k⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  rw [twoStepCentralizer_eq_centralizerMod, Subgroup.le_centralizerMod_iff]

private lemma mem_twoStepCentralizer_iff_of_le_sup_zpowers {G : Type*} [Group G] {k : ℕ} {x g : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hgen : (⊤ : Subgroup G).lowerCentralSeries k ≤
      (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔ Subgroup.zpowers x) :
    g ∈ twoStepCentralizer G k ↔ ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  refine ⟨fun hg ↦ mem_twoStepCentralizer_iff.mp hg x hx, fun hxg ↦ ?_⟩
  let L2 := (⊤ : Subgroup G).lowerCentralSeries (k + 2)
  let φ := QuotientGroup.mk' L2
  have hmem : ∀ y : G, ⁅y, g⁆ ∈ L2 → φ y ∈ Subgroup.centralizer ({φ g} : Set (G ⧸ L2)) :=
    fun y hy ↦ by
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      have h1 : φ ⁅y, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hy
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
      exact h1.symm.eq
  have hle : (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔ Subgroup.zpowers x ≤
      (Subgroup.centralizer ({φ g} : Set (G ⧸ L2))).comap φ := by
    refine sup_le (fun y hy ↦ hmem y ?_) (Subgroup.zpowers_le.mpr (hmem x hxg))
    change ⁅y, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
    rw [lowerCentralSeries_succ]; exact Subgroup.commutator_mem_commutator hy (Subgroup.mem_top g)
  refine mem_twoStepCentralizer_iff.mpr fun y hy ↦ (QuotientGroup.eq_one_iff ⁅y, g⁆).mp ?_
  have hc := hle (hgen hy)
  simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq] at hc
  change φ ⁅y, g⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact hc.symm

/-- Every two-step centralizer `Group.twoStepCentralizer G k` is characteristic in $G$. -/
instance twoStepCentralizer_characteristic (G : Type*) [Group G] (k : ℕ) :
    (twoStepCentralizer G k).Characteristic := by
  refine ⟨fun ϕ ↦ Subgroup.ext fun g ↦ ?_⟩
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, mem_twoStepCentralizer_iff]
  have hfix : ∀ m : ℕ, ∀ z : G, ϕ z ∈ (⊤ : Subgroup G).lowerCentralSeries m ↔
      z ∈ (⊤ : Subgroup G).lowerCentralSeries m := fun m z ↦
    SetLike.ext_iff.mp (Subgroup.Characteristic.fixed
      (inferInstance : ((⊤ : Subgroup G).lowerCentralSeries m).Characteristic) ϕ) z
  refine ⟨fun h x hx ↦ (hfix (k + 2) ⁅x, g⁆).mp
      (by simpa [map_commutatorElement] using h (ϕ x) ((hfix k x).mpr hx)), fun hg y hy ↦ ?_⟩
  have hx : ϕ.symm y ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
    rwa [← hfix k (ϕ.symm y), ϕ.apply_symm_apply]
  simpa [map_commutatorElement] using (hfix (k + 2) ⁅ϕ.symm y, g⁆).mpr (hg (ϕ.symm y) hx)

/-- Every two-step centralizer `Group.twoStepCentralizer G k` is a normal subgroup of $G$. -/
instance twoStepCentralizer_normal (G : Type*) [Group G] (k : ℕ) :
    (twoStepCentralizer G k).Normal := by
  rw [twoStepCentralizer_eq_centralizerMod]
  exact Subgroup.instNormalCentralizerMod

/-- For every group $G$ and $k \in \mathbb{N}$, $[G, G] \le \mathrm{twoStepCentralizer}(G, k)$. -/
theorem commutator_le_twoStepCentralizer (G : Type*) [Group G] (k : ℕ) :
    commutator G ≤ twoStepCentralizer G k := by
  rw [← Subgroup.top_lowerCentralSeries_one, le_twoStepCentralizer_iff]
  exact Subgroup.commutator_lowerCentralSeries_le ⊤ k 1

/-- On any commutative group $G$, every two-step centralizer equals $\top$. -/
@[simp]
theorem twoStepCentralizer_eq_top_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G]
    (k : ℕ) : twoStepCentralizer G k = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_twoStepCentralizer_iff.mpr fun x _ ↦ by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' x g)]; exact one_mem _

/-- Quotient pullback of `Group.twoStepCentralizer`: whenever $N \trianglelefteq G$ satisfies
$N \le \gamma_{k+2}(G)$, pulling back `Group.twoStepCentralizer (G ⧸ N) k` along
$G \twoheadrightarrow G / N$ recovers `Group.twoStepCentralizer G k`. -/
theorem comap_twoStepCentralizer_mk' {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {k : ℕ}
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :
    (twoStepCentralizer (G ⧸ N) k).comap (QuotientGroup.mk' N) = twoStepCentralizer G k := by
  let q := QuotientGroup.mk' N
  have hmap : ∀ m : ℕ, ((⊤ : Subgroup G).lowerCentralSeries m).map q =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries m := fun m ↦ by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
  ext g
  simp only [Subgroup.mem_comap, mem_twoStepCentralizer_iff]
  refine ⟨fun hq x hx ↦ ?_, fun hg y hy ↦ ?_⟩
  · have hc := hq (q x) (hmap k ▸ ⟨x, hx, rfl⟩)
    rw [← map_commutatorElement, ← hmap (k + 2), Subgroup.mem_map] at hc
    obtain ⟨z, hz, hzq⟩ := hc
    have hker : z⁻¹ * ⁅x, g⁆ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hzq, inv_mul_cancel]
    simpa using mul_mem hz (hN hker)
  · rw [← hmap k] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← map_commutatorElement, ← hmap (k + 2)]
    exact Subgroup.mem_map_of_mem q (hg x hx)

/-- Surjective quotient image of `Group.twoStepCentralizer` when $N \le \gamma_{k+2}(G)$. -/
theorem map_twoStepCentralizer_mk' {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {k : ℕ}
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :
    (twoStepCentralizer G k).map (QuotientGroup.mk' N) = twoStepCentralizer (G ⧸ N) k := by
  rw [← comap_twoStepCentralizer_mk' hN]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) _

/-- Blackburn's **first two-step centralizer** $P_1(G) \coloneqq C_G(\gamma_1(G) / \gamma_3(G))$
(`0`-indexed `lowerCentralSeries`, corresponding to $C_G(\gamma_2(G) / \gamma_4(G))$ in $1$-indexed
conventions). -/
def firstTwoStepCentralizer (G : Type*) [Group G] : Subgroup G :=
  twoStepCentralizer G 1

/-- Definitional unfolding of `Group.firstTwoStepCentralizer`. -/
theorem firstTwoStepCentralizer_def (G : Type*) [Group G] :
    firstTwoStepCentralizer G = twoStepCentralizer G 1 := by
  rw [firstTwoStepCentralizer]

@[simp, grind =]
theorem mem_firstTwoStepCentralizer_iff {G : Type*} [Group G] {g : G} :
    g ∈ firstTwoStepCentralizer G ↔
      ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries 1,
        ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 3 := by
  rw [firstTwoStepCentralizer_def, mem_twoStepCentralizer_iff]

/-- Subgroup containment characterization for `Group.firstTwoStepCentralizer`. -/
theorem le_firstTwoStepCentralizer_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ≤ firstTwoStepCentralizer G ↔
      ⁅H, (⊤ : Subgroup G).lowerCentralSeries 1⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := by
  rw [firstTwoStepCentralizer_def, le_twoStepCentralizer_iff_commutator_le]

/-- `Group.firstTwoStepCentralizer G` is characteristic in $G$. -/
instance firstTwoStepCentralizer_characteristic (G : Type*) [Group G] :
    (firstTwoStepCentralizer G).Characteristic := by
  rw [firstTwoStepCentralizer_def]; infer_instance

/-- `Group.firstTwoStepCentralizer G` is normal in $G$. -/
instance firstTwoStepCentralizer_normal (G : Type*) [Group G] :
    (firstTwoStepCentralizer G).Normal := by
  rw [firstTwoStepCentralizer_def]; infer_instance

/-- For every group $G$, $[G, G] \le P_1(G)$. -/
theorem commutator_le_firstTwoStepCentralizer (G : Type*) [Group G] :
    commutator G ≤ firstTwoStepCentralizer G := by
  rw [firstTwoStepCentralizer_def]; exact commutator_le_twoStepCentralizer G 1

/-- On any commutative group $G$, `Group.firstTwoStepCentralizer G = ⊤`. -/
@[simp]
theorem firstTwoStepCentralizer_eq_top_of_isMulCommutative (G : Type*) [Group G]
    [IsMulCommutative G] : firstTwoStepCentralizer G = ⊤ := by
  rw [firstTwoStepCentralizer_def, twoStepCentralizer_eq_top_of_isMulCommutative]

/-- Quotient pullback of `Group.firstTwoStepCentralizer` when $N \le \gamma_3(G)$. -/
theorem comap_firstTwoStepCentralizer_mk' {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries 3) :
    (firstTwoStepCentralizer (G ⧸ N)).comap (QuotientGroup.mk' N) =
      firstTwoStepCentralizer G := by
  rw [firstTwoStepCentralizer_def, firstTwoStepCentralizer_def]
  exact comap_twoStepCentralizer_mk' hN

/-- Quotient pushforward of `Group.firstTwoStepCentralizer` when $N \le \gamma_3(G)$. -/
theorem map_firstTwoStepCentralizer_mk' {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ (⊤ : Subgroup G).lowerCentralSeries 3) :
    (firstTwoStepCentralizer G).map (QuotientGroup.mk' N) =
      firstTwoStepCentralizer (G ⧸ N) := by
  rw [firstTwoStepCentralizer_def, firstTwoStepCentralizer_def]
  exact map_twoStepCentralizer_mk' hN

/-- Right-iterated **Blackburn commutator sequence** starting at $s_1 \in G$ and repeatedly
commuting on the right with $s \in G$: $u_0 = s_1$ and $u_{j+1} = [u_j, s]$. -/
def blackburnSeq {G : Type*} [Group G] (s s₁ : G) : ℕ → G
  | 0 => s₁
  | j + 1 => ⁅blackburnSeq s s₁ j, s⁆

@[simp, grind =]
theorem blackburnSeq_zero {G : Type*} [Group G] (s s₁ : G) :
    blackburnSeq s s₁ 0 = s₁ := by
  rw [blackburnSeq]

@[simp, grind =]
theorem blackburnSeq_succ {G : Type*} [Group G] (s s₁ : G) (j : ℕ) :
    blackburnSeq s s₁ (j + 1) = ⁅blackburnSeq s s₁ j, s⁆ := by
  rw [blackburnSeq]

/-- Definitional recursion equation for `Group.blackburnSeq`. -/
theorem blackburnSeq_def {G : Type*} [Group G] (s s₁ : G) (j : ℕ) :
    blackburnSeq s s₁ j = @Nat.rec (fun _ ↦ G) s₁ (fun _ x ↦ ⁅x, s⁆) j := by
  induction j with
  | zero => rw [blackburnSeq_zero]; rfl
  | succ j ih => rw [blackburnSeq_succ, ih]

/-- Every term `Group.blackburnSeq s s₁ j` lies in `(⊤ : Subgroup G).lowerCentralSeries j`. -/
theorem blackburnSeq_mem_lowerCentralSeries {G : Type*} [Group G] (s s₁ : G) (j : ℕ) :
    blackburnSeq s s₁ j ∈ (⊤ : Subgroup G).lowerCentralSeries j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [blackburnSeq_succ, lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top s)

end TwoStepCentralizer

end Group

namespace MonoidHom

/-- Group homomorphisms preserve `Group.blackburnSeq`. -/
@[simp, grind =]
theorem map_blackburnSeq {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (s s₁ : G) (j : ℕ) :
    f (Group.blackburnSeq s s₁ j) = Group.blackburnSeq (f s) (f s₁) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Group.blackburnSeq_succ, map_commutatorElement, ih, Group.blackburnSeq_succ]

end MonoidHom

/-! ### 2. Lower Central Quotients and Prime-Index Two-Step Centralizers in Maximal Class -/

namespace IsMaximalClassPGroup

section LowerCentralQuotientsAndIndex

private lemma eq_sup_zpowers_of_prime_card {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : q.Prime) {K H : Subgroup G} {x : G} (hKH : K ≤ H) (hx : x ∈ H) (hx_not : x ∉ K)
    (hcard : Nat.card ↥H = q * Nat.card ↥K) : H = K ⊔ Subgroup.zpowers x := by
  have hlt : K < K ⊔ Subgroup.zpowers x :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hx_not (heq ▸ Subgroup.mem_sup_right (mem_zpowers x))
  have hMH : K ⊔ Subgroup.zpowers x ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hx)
  obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hlt.le
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hMH
  have hab : a * b = q := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥K)) <| by
    calc Nat.card ↥K * (a * b) = (Nat.card ↥K * a) * b := (mul_assoc _ _ _).symm
      _ = Nat.card ↥H := by rw [← ha, ← hb]
      _ = Nat.card ↥K * q := by rw [hcard, mul_comm]
  have ha1 : a ≠ 1 := fun h ↦ hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by simp [ha, h]))
  have hb1 : b = 1 := by
    rcases hq.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with h | h
    · exact absurd h ha1
    · rw [h] at hab; exact Nat.eq_of_mul_eq_mul_left hq.pos (hab.trans (mul_one q).symm)
  exact (Subgroup.eq_of_le_of_card_ge hMH (by simp [hb, hb1])).symm

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma not_le_lowerCentralSeries_of_lt (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {i j : ℕ} (hij : i < j) (hjn : j ≤ n - 1) :
    ¬ (⊤ : Subgroup G).lowerCentralSeries i ≤ (⊤ : Subgroup G).lowerCentralSeries j := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  intro hle
  have hle' := Subgroup.card_le_of_le hle
  have hlt : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries j) <
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries i) := by
    rw [hG.natCard_lowerCentralSeries hcard (by omega) hjn]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [lowerCentralSeries_zero, Subgroup.card_top, hcard]
      exact Nat.pow_lt_pow_right hp.one_lt (by have := hG.three_le_of_natCard_eq_pow hcard; omega)
    · rw [hG.natCard_lowerCentralSeries hcard hi1 (by omega)]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), for every $1 \le m \le n - 1$ the
quotient $G / \gamma_m(G)$ has order $p^{m+1}$. -/
theorem natCard_quotient_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    Nat.card (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) = p ^ (m + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hn : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((⊤ : Subgroup G).lowerCentralSeries m)
  rw [hcard, hG.natCard_lowerCentralSeries hcard hm1 hmn,
    show p ^ n = p ^ (m + 1) * p ^ (n - 1 - m) by
      rw [← pow_add, show m + 1 + (n - 1 - m) = n by omega]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul.symm

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), for every $1 \le m \le n - 1$ the
quotient $G / \gamma_m(G)$ is nilpotent of exact nilpotency class $m$. -/
theorem nilpotencyClass_quotient_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    Group.nilpotencyClass (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) = m := by
  let q := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries m)
  have hsurj := QuotientGroup.mk'_surjective ((⊤ : Subgroup G).lowerCentralSeries m)
  have hbot :
      (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m)).lowerCentralSeries m = ⊥ := by
    rw [← Subgroup.map_top_of_surjective q hsurj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have : Group.IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m, hbot⟩
  have hle : Group.nilpotencyClass (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) ≤ m :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) ≤ m - 1 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      ← Subgroup.map_top_of_surjective q hsurj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact not_le_lowerCentralSeries_of_lt hG hcard (by omega) hmn
  omega

/-- **Lower central quotient descent**: in a maximal-class $p$-group $G$ of order $p^n$ ($p$
prime), for every $2 \le m \le n - 1$ the quotient $G / \gamma_m(G)$ is a maximal-class $p$-group
of order $p^{m+1}$ and nilpotency class $m$. -/
theorem quotient_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n - 1) :
    IsMaximalClassPGroup p (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) :=
  isMaximalClassPGroup_iff.mpr ⟨m + 1, by omega, hG.natCard_quotient_lowerCentralSeries hcard
    (by omega) hmn, hG.nilpotencyClass_quotient_lowerCentralSeries hcard (by omega) hmn⟩

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), every successive lower central
factor $\gamma_k(G) / \gamma_{k+1}(G)$ with $1 \le k \le n - 2$ has exact prime order $p$. -/
theorem natCard_lowerCentralSeries_factor (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    Nat.card (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hle := (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    hG.natCard_lowerCentralSeries hcard hk1 (by omega),
    hG.natCard_lowerCentralSeries hcard (by omega) (by omega),
    show p ^ (n - 1 - k) = p * p ^ (n - 1 - (k + 1)) by
      rw [← pow_succ', show n - 1 - (k + 1) + 1 = n - 1 - k by omega]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul.symm

/-- Every lower central factor $\gamma_k(G) / \gamma_{k+1}(G)$ ($1 \le k \le n - 2$) in a
maximal-class $p$-group of order $p^n$ is cyclic. -/
theorem isCyclic_lowerCentralSeries_factor (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    IsCyclic (↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries k)) :=
  isCyclic_of_prime_card (hG.natCard_lowerCentralSeries_factor hcard hk1 hkn)

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), if $1 \le k \le n - 2$ and
$x \in \gamma_k(G) \setminus \gamma_{k+1}(G)$, then $\gamma_k(G) = \gamma_{k+1}(G) \vee
\langle x \rangle$. -/
theorem lowerCentralSeries_eq_sup_zpowers (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) {x : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hx_not : x ∉ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    (⊤ : Subgroup G).lowerCentralSeries k =
      (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔ Subgroup.zpowers x := by
  have hp : p.Prime := Fact.out; have : Finite G := hG.finite
  refine eq_sup_zpowers_of_prime_card hp ((⊤ : Subgroup G).lowerCentralSeries_antitone
    (Nat.le_succ k)) hx hx_not ?_
  rw [hG.natCard_lowerCentralSeries hcard hk1 (by omega), hG.natCard_lowerCentralSeries hcard
    (by omega) (by omega), ← pow_succ', show n - 1 - (k + 1) + 1 = n - 1 - k by omega]

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), every two-step
centralizer `Group.twoStepCentralizer G k` with $1 \le k \le n - 3$ is a proper subgroup of $G$. -/
theorem twoStepCentralizer_ne_top (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    Group.twoStepCentralizer G k ≠ ⊤ := by
  have hp : p.Prime := Fact.out; have : Finite G := hG.finite; intro htop
  have hle := Subgroup.card_le_of_le (by rw [lowerCentralSeries_succ,
    ← Group.le_twoStepCentralizer_iff, htop] :
    (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 2))
  rw [hG.natCard_lowerCentralSeries hcard (Nat.le_trans hk1 (Nat.le_succ k)) (by omega),
    hG.natCard_lowerCentralSeries hcard (by omega) (by omega)] at hle
  exact (Nat.pow_lt_pow_right hp.one_lt (by omega : n - 1 - (k + 2) < n - 1 - (k + 1))).not_ge hle

/-- **Prime index of two-step centralizers in maximal class** (Huppert III.14.4): in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), every two-step centralizer
`Group.twoStepCentralizer G k` with $1 \le k \le n - 3$ has exact index $p$. -/
theorem index_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    (Group.twoStepCentralizer G k).index = p := by
  have hp : p.Prime := Fact.out; have : Finite G := hG.finite
  have hlt : (⊤ : Subgroup G).lowerCentralSeries (k + 1) <
      (⊤ : Subgroup G).lowerCentralSeries k :=
    lt_of_le_of_ne ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k)) fun heq ↦
      not_le_lowerCentralSeries_of_lt hG hcard (Nat.lt_succ_self k) (by omega) heq.symm.le
  obtain ⟨x, hx, hx_not⟩ := exists_mem_notMem_of_lt hlt
  have hgen := hG.lowerCentralSeries_eq_sup_zpowers hcard hk1 (by omega) hx hx_not
  let K₁ := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
  let K₂ := (⊤ : Subgroup G).lowerCentralSeries (k + 2)
  have hcomm_mem : ∀ g : G, ⁅x, g⁆ ∈ K₁ := fun g ↦ by
    rw [show K₁ = ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆ from
      lowerCentralSeries_succ ⊤ k]
    exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
  let φ : G →* (↥K₁ ⧸ K₂.subgroupOf K₁) :=
    { toFun := fun g ↦ QuotientGroup.mk ⟨⁅x, g⁆, hcomm_mem g⟩
      map_one' := by rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; simp
      map_mul' := fun g₁ g₂ ↦ by
        have hconj_mem : g₁ * ⁅x, g₂⁆ * g₁⁻¹ ∈ K₁ := (inferInstance : K₁.Normal).conj_mem _
          (hcomm_mem g₂) g₁
        have hsplit : (⟨⁅x, g₁ * g₂⁆, hcomm_mem (g₁ * g₂)⟩ : ↥K₁) =
            ⟨⁅x, g₁⁆, hcomm_mem g₁⟩ * ⟨g₁ * ⁅x, g₂⁆ * g₁⁻¹, hconj_mem⟩ := by
          ext; simp [commutatorElement_def, mul_assoc]
        have hconj_eq : (QuotientGroup.mk (s := K₂.subgroupOf K₁)
            ⟨g₁ * ⁅x, g₂⁆ * g₁⁻¹, hconj_mem⟩) = QuotientGroup.mk ⟨⁅x, g₂⁆, hcomm_mem g₂⟩ := by
          rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf, Subgroup.coe_div,
            div_eq_mul_inv, ← inv_mem_iff]
          have hinv : ((g₁ * ⁅x, g₂⁆ * g₁⁻¹) * ⁅x, g₂⁆⁻¹)⁻¹ = ⁅⁅x, g₂⁆, g₁⁆ := by
            simp [commutatorElement_def, mul_assoc]
          rw [hinv, show K₂ = ⁅K₁, (⊤ : Subgroup G)⁆ from lowerCentralSeries_succ ⊤ (k + 1)]
          exact Subgroup.commutator_mem_commutator (hcomm_mem g₂) (Subgroup.mem_top g₁)
        rw [hsplit, QuotientGroup.mk_mul, hconj_eq] }
  have hker : φ.ker = Group.twoStepCentralizer G k := by
    ext g
    rw [MonoidHom.mem_ker, Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers hx hgen.le]
    change QuotientGroup.mk (s := K₂.subgroupOf K₁) ⟨⁅x, g⁆, hcomm_mem g⟩ = 1 ↔ ⁅x, g⁆ ∈ K₂
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hdvd : (Group.twoStepCentralizer G k).index ∣ p := by
    rw [← hker, Subgroup.index_ker,
      ← hG.natCard_lowerCentralSeries_factor (k := k + 1) hcard (by omega) (by omega)]
    exact Subgroup.card_subgroup_dvd_card φ.range
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact absurd (Subgroup.index_eq_one.mp h1) (hG.twoStepCentralizer_ne_top hcard hn hk1 hkn)
  · exact hp_eq

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), every two-step
centralizer `Group.twoStepCentralizer G k` with $1 \le k \le n - 3$ has order $p^{n-1}$. -/
theorem natCard_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    Nat.card ↥(Group.twoStepCentralizer G k) = p ^ (n - 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hmul := (Group.twoStepCentralizer G k).card_mul_index
  rw [hcard, hG.index_twoStepCentralizer hcard hn hk1 hkn,
    show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.pos hmul

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), $P_1(G) \ne \top$. -/
theorem firstTwoStepCentralizer_ne_top (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    Group.firstTwoStepCentralizer G ≠ ⊤ :=
  Group.firstTwoStepCentralizer_def G ▸ hG.twoStepCentralizer_ne_top hcard hn le_rfl (by omega)

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$),
$[G : P_1(G)] = p$. -/
theorem index_firstTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    (Group.firstTwoStepCentralizer G).index = p :=
  Group.firstTwoStepCentralizer_def G ▸ hG.index_twoStepCentralizer hcard hn le_rfl (by omega)

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$),
$|P_1(G)| = p^{n-1}$. -/
theorem natCard_firstTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    Nat.card ↥(Group.firstTwoStepCentralizer G) = p ^ (n - 1) :=
  Group.firstTwoStepCentralizer_def G ▸ hG.natCard_twoStepCentralizer hcard hn le_rfl (by omega)

end LowerCentralQuotientsAndIndex

/-! ### 3. Blackburn's Fundamental Centralizer Theorem for Odd Primes -/

section BlackburnFundamentalTheorem

private lemma lie_right_derivation {L : Type*} [LieRing L] (a b x : L) :
    ⁅⁅a, b⁆, x⁆ = ⁅⁅a, x⁆, b⁆ + ⁅a, ⁅b, x⁆⁆ := by
  rw [← lie_skew ⁅a, b⁆ x, leibniz_lie, ← lie_skew x a, ← lie_skew x b, neg_lie, lie_neg]
  abel

private lemma one_add_pow_eq_sum_range {R : Type*} [Ring R] (d : R) (n : ℕ) :
    (1 + d) ^ n = ∑ m ∈ Finset.range (n + 1), n.choose m • d ^ m := by
  rw [add_comm 1 d, (Commute.one_right d).add_pow n]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, ← nsmul_eq_mul']

private lemma sum_range_one_add_pow {R : Type*} [Ring R] (d : R) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 + d) ^ i =
      ∑ m ∈ Finset.range n, n.choose (m + 1) • d ^ m
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_one_add_pow d n, one_add_pow_eq_sum_range d n,
      Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← add_nsmul, add_comm (n.choose (m + 1)), ← Nat.choose_succ_succ n m]
    · simp

private lemma neg_pow_end_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) :
    ∀ (n : ℕ) (x : M), ((-δ) ^ n) x = (-1 : ℤ) ^ n • (δ ^ n) x
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, neg_pow_end_apply δ n x, LinearMap.neg_apply, map_zsmul,
      ← neg_zsmul, pow_succ', neg_one_mul, ← mul_apply_eq_comp, ← pow_succ']

private lemma sum_range_one_sub_pow_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M)
    {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p) (x : M) :
    (∑ i ∈ Finset.range p, ((1 - δ) ^ i) x) =
      p • x + (∑ t ∈ Finset.range (p - 2),
          p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • (δ ^ (t + 1)) x)) + (δ ^ (p - 1)) x := by
  have h1 := congrArg (fun f : Module.End ℤ M ↦ f x) (sum_range_one_add_pow (-δ) p)
  rw [← sub_eq_add_neg 1 δ, LinearMap.sum_apply, LinearMap.sum_apply] at h1
  rw [h1]
  conv_lhs => rw [show p = p - 2 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [LinearMap.smul_apply, show p - 2 + 1 + 1 = p by omega]
  have hp1_even : Even (p - 1) := by obtain ⟨q, hq⟩ := hp_odd; exact ⟨q, by omega⟩
  have hlast : p.choose p • ((-δ) ^ (p - 2 + 1)) x = (δ ^ (p - 1)) x := by
    rw [show p - 2 + 1 = p - 1 by omega, Nat.choose_self, one_smul, neg_pow_end_apply,
      hp1_even.neg_one_pow, one_zsmul]
  have hmid : (∑ t ∈ Finset.range (p - 2), p.choose (t + 1 + 1) • ((-δ) ^ (t + 1)) x) =
      ∑ t ∈ Finset.range (p - 2), p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • (δ ^ (t + 1)) x) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [neg_pow_end_apply]
  rw [show p.choose (0 + 1) • ((-δ) ^ 0) x = p • x by simp, hlast, hmid,
    add_comm (∑ t ∈ Finset.range (p - 2), _) (p • x)]

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma firstTwoStepCentralizer_eq_commutator_sup_zpowers (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {s₁ : G}
    (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G) :
    Group.firstTwoStepCentralizer G = commutator G ⊔ Subgroup.zpowers s₁ := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  refine eq_sup_zpowers_of_prime_card hp (Group.commutator_le_firstTwoStepCentralizer G)
    hs₁ hs₁_not ?_
  rw [hG.natCard_firstTwoStepCentralizer hcard hn, hG.natCard_commutator hcard, ← pow_succ',
    show n - 2 + 1 = n - 1 by omega]

private lemma top_eq_firstTwoStepCentralizer_sup_zpowers (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {s : G}
    (hs : s ∉ Group.firstTwoStepCentralizer G) :
    (⊤ : Subgroup G) = Group.firstTwoStepCentralizer G ⊔ Subgroup.zpowers s := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  refine eq_sup_zpowers_of_prime_card hp le_top (Subgroup.mem_top s) hs ?_
  rw [Subgroup.card_top, hcard, hG.natCard_firstTwoStepCentralizer hcard hn, ← pow_succ',
    Nat.sub_add_cancel (by omega)]

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 4$), any $s \notin P_1(G)$
and $s_1 \in P_1(G) \setminus [G, G]$ generate $G$. -/
theorem closure_pair_eq_top_of_firstTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {s s₁ : G}
    (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G)
    (hs : s ∉ Group.firstTwoStepCentralizer G) :
    Subgroup.closure ({s, s₁} : Set G) = ⊤ := by
  have : Finite G := hG.finite
  refine frattini_nongenerating ?_
  rw [hG.frattini_eq_commutator]
  refine eq_top_iff.mpr ?_
  rw [hG.top_eq_firstTwoStepCentralizer_sup_zpowers hcard hn hs,
    hG.firstTwoStepCentralizer_eq_commutator_sup_zpowers hcard hn hs₁ hs₁_not]
  exact sup_le
    (sup_le le_sup_right ((zpowers_le.mpr (subset_closure (by simp))).trans le_sup_left))
    ((zpowers_le.mpr (subset_closure (by simp))).trans le_sup_left)

private lemma blackburnSeq_one_notMem_lowerCentralSeries_two (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {s s₁ : G}
    (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G)
    (hs : s ∉ Group.firstTwoStepCentralizer G) :
    Group.blackburnSeq s s₁ 1 ∉ (⊤ : Subgroup G).lowerCentralSeries 2 := fun hu1 ↦ by
  have hcl_top := hG.closure_pair_eq_top_of_firstTwoStepCentralizer hcard hn hs₁ hs₁_not hs
  have hcomm_s1s : ⁅s, s₁⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    rw [← commutatorElement_inv]; exact inv_mem hu1
  have hle2 : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    conv_lhs => rw [lowerCentralSeries_succ, lowerCentralSeries_zero, ← hcl_top]
    exact Subgroup.commutator_closure_pair_le_of_normal hcomm_s1s
  exact not_le_lowerCentralSeries_of_lt hG hcard (by decide : 1 < 2) (by omega) hle2

private lemma dvd_of_nsmul_lowerCentralLieOf_eq_zero (hG : IsMaximalClassPGroup p G) {n m t : ℕ}
    (hcard : Nat.card G = p ^ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 2) {y : G}
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries m)
    (hy_not : y ∉ (⊤ : Subgroup G).lowerCentralSeries (m + 1))
    (ht : t • Group.lowerCentralLieOf G m
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m ⟨y, hy⟩) = 0) :
    p ∣ t := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  rw [← map_nsmul, ← hF.gradedSymbol_pow] at ht
  have hpow : y ^ t ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
    simpa using (hF.gradedSymbol_eq_zero_iff m (⟨y, hy⟩ ^ t)).mp
      (Group.lowerCentralLieOf_injective G m (ht.trans (map_zero _).symm))
  let K₁ := (⊤ : Subgroup G).lowerCentralSeries m
  let K₂ := (⊤ : Subgroup G).lowerCentralSeries (m + 1)
  let qy : ↥K₁ ⧸ K₂.subgroupOf K₁ := QuotientGroup.mk ⟨y, hy⟩
  have hqy_ne : qy ≠ 1 := fun h1 ↦ by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1; exact hy_not h1
  have hord_dvd : orderOf qy ∣ p :=
    (hG.natCard_lowerCentralSeries_factor hcard hm1 hmn) ▸ orderOf_dvd_natCard qy
  have hord_eq : orderOf qy = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left fun h1 ↦ hqy_ne (orderOf_eq_one_iff.mp h1)
  have hqy_pow : qy ^ t = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hpow
  exact hord_eq ▸ orderOf_dvd_iff_pow_eq_one.mpr hqy_pow

private lemma blackburnSeq_notMem_of_minimal {H : Type*} [Group H]
    (hH : IsMaximalClassPGroup p H) {k : ℕ} (hk2 : 2 ≤ k) (hcard : Nat.card H = p ^ (k + 4))
    (hmin : ∀ i, 1 ≤ i → i < k →
      Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H i)
    {s s₁ : H} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer H) (hs₁_not : s₁ ∉ commutator H)
    (hs : s ∉ Group.firstTwoStepCentralizer H) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Group.blackburnSeq s s₁ j ∉ (⊤ : Subgroup H).lowerCentralSeries (j + 1) := by
  have htop_sup := hH.top_eq_firstTwoStepCentralizer_sup_zpowers hcard (by omega) hs
  revert hjk
  refine Nat.le_induction
    (fun _ ↦ hH.blackburnSeq_one_notMem_lowerCentralSeries_two hcard (by omega) hs₁ hs₁_not hs)
    (fun i hi1 ih _ hui_succ ↦ ?_) j hj1
  have hgen_i := hH.lowerCentralSeries_eq_sup_zpowers hcard hi1 (by omega)
    (Group.blackburnSeq_mem_lowerCentralSeries s s₁ i) (ih (by omega))
  have hs_mem := (Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers
    (Group.blackburnSeq_mem_lowerCentralSeries s s₁ i) hgen_i.le).mpr hui_succ
  exact hH.twoStepCentralizer_ne_top hcard (by omega) hi1 (by omega)
    (eq_top_iff.mpr <| htop_sup ▸ sup_le (hmin i hi1 (by omega)) (Subgroup.zpowers_le.mpr hs_mem))

private lemma two_mul_prime_le_of_minimal_blackburn_counterexample (hp_odd : Odd p)
    {H : Type*} [Group H] (hH : IsMaximalClassPGroup p H) {k : ℕ} (hk2 : 2 ≤ k)
    (hcard : Nat.card H = p ^ (k + 4))
    (hmin : ∀ i, 1 ≤ i → i < k →
      Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H i)
    {s s₁ : H} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer H) (hs₁_not : s₁ ∉ commutator H)
    (hs : s ∉ Group.firstTwoStepCentralizer H)
    (hv_not : ⁅Group.blackburnSeq s s₁ k, s₁⁆ ∉ (⊤ : Subgroup H).lowerCentralSeries (k + 2)) :
    2 * p ≤ k + 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hP1_sup := hH.firstTwoStepCentralizer_eq_commutator_sup_zpowers hcard (by omega) hs₁ hs₁_not
  have htop_sup := hH.top_eq_firstTwoStepCentralizer_sup_zpowers hcard (by omega) hs
  let u := Group.blackburnSeq s s₁
  have hu_mem : ∀ j : ℕ, u j ∈ (⊤ : Subgroup H).lowerCentralSeries j :=
    Group.blackburnSeq_mem_lowerCentralSeries s s₁
  let v : H := ⁅u k, s₁⁆
  have hv_mem : v ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
    rw [lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (hu_mem k) (Subgroup.mem_top s₁)
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := H)
  let x₀ : Group.LowerCentralLieRing H :=
    Group.lowerCentralLieOf H 0 (hF.gradedSymbol 0 ⟨s, Subgroup.mem_top s⟩)
  let e : ℕ → Group.LowerCentralLieRing H := fun j ↦
    Group.lowerCentralLieOf H j (hF.gradedSymbol j ⟨u j, hu_mem j⟩)
  have he_succ : ∀ j : ℕ, ⁅e j, x₀⁆ = e (j + 1) := fun j ↦ by
    simpa [e, x₀, u] using Group.lowerCentralLieOf_lie H j 0 ⟨u j, hu_mem j⟩ ⟨s, Subgroup.mem_top s⟩
  have he_zero_right : ∀ j : ℕ, j < k → ⁅e j, e 0⁆ = 0 := fun j hjk ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · exact lie_self (e 0)
    · have hmem2 := Group.mem_twoStepCentralizer_iff.mp (hmin j hj_pos hjk hs₁) (u j) (hu_mem j)
      have hlie := Group.lowerCentralLieOf_lie H j 0 ⟨u j, hu_mem j⟩ ⟨s₁, hu_mem 0⟩
      rw [show ⁅e j, e 0⁆ = _ from hlie, (hF.gradedSymbol_eq_zero_iff (j + 1) _).mpr hmem2,
        map_zero]
  have he_lt_k : ∀ a b : ℕ, a + b < k → ⁅e a, e b⁆ = 0 := fun a ↦ by
    induction a with
    | zero => intro b h0b; rw [← lie_skew (e 0) (e b), he_zero_right b (by omega), neg_zero]
    | succ a ih =>
      intro b hab
      have h0 : ⁅⁅e a, e b⁆, x₀⁆ = 0 := by rw [ih b (by omega), zero_lie]
      rwa [lie_right_derivation, he_succ, he_succ, ih (b + 1) (by omega), add_zero] at h0
  let w : Group.LowerCentralLieRing H :=
    Group.lowerCentralLieOf H (k + 1) (hF.gradedSymbol (k + 1) ⟨v, hv_mem⟩)
  have hek_e0 : ⁅e k, e 0⁆ = w := by
    simpa [e, w, v, u] using Group.lowerCentralLieOf_lie H k 0 ⟨u k, hu_mem k⟩ ⟨s₁, hu_mem 0⟩
  have he_sum_k : ∀ a : ℕ, a ≤ k → ⁅e a, e (k - a)⁆ = (-1 : ℤ) ^ a • (-w) := fun a ↦ by
    induction a with
    | zero => intro _; simp only [Nat.sub_zero, pow_zero, one_zsmul]; rw [← lie_skew, hek_e0]
    | succ a ih =>
      intro ha
      have h0 : ⁅⁅e a, e (k - 1 - a)⁆, x₀⁆ = 0 := by
        rw [he_lt_k a (k - 1 - a) (by omega), zero_lie]
      rw [lie_right_derivation, he_succ, he_succ, show k - 1 - a + 1 = k - a by omega,
        show k - 1 - a = k - (a + 1) by omega, ih (by omega)] at h0
      rw [pow_succ', neg_one_mul, neg_zsmul]
      exact eq_neg_of_add_eq_zero_left h0
  have hk_odd : Odd k := by
    by_contra hk_not_odd
    have hk_even := Nat.not_odd_iff_even.mp hk_not_odd
    have h1 := he_sum_k k le_rfl
    rw [Nat.sub_self, hek_e0, hk_even.neg_one_pow, one_zsmul] at h1
    have h2w : (2 : ℕ) • w = 0 := by rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr h1
    have hp_le2 := Nat.le_of_dvd (by decide)
      (dvd_of_nsmul_lowerCentralLieOf_eq_zero hH hcard (by omega) (by omega) hv_mem hv_not h2w)
    omega
  have hk3 : 3 ≤ k := by obtain ⟨t, ht⟩ := hk_odd; omega
  have he0_w : ⁅e 0, w⁆ = 0 := by
    have hw_eq : w = ⁅e 1, e (k - 1)⁆ := by simpa using (he_sum_k 1 (by omega)).symm
    rw [hw_eq, leibniz_lie, he_lt_k 0 1 (by omega), he_lt_k 0 (k - 1) (by omega),
      zero_lie, lie_zero, add_zero]
  have hv_s1_mem : ⁅v, s₁⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 3) := by
    have hw_e0 : ⁅w, e 0⁆ = 0 := by rw [← lie_skew w (e 0), he0_w, neg_zero]
    have hlie := Group.lowerCentralLieOf_lie H (k + 1) 0 ⟨v, hv_mem⟩ ⟨s₁, hu_mem 0⟩
    rw [show ⁅w, e 0⁆ = _ from hlie] at hw_e0
    exact (hF.gradedSymbol_eq_zero_iff (k + 2) _).mp
      (Group.lowerCentralLieOf_injective H (k + 2) (hw_e0.trans (map_zero _).symm))
  have hgen_k1 := hH.lowerCentralSeries_eq_sup_zpowers hcard (by omega) (by omega) hv_mem hv_not
  have hP1_k1 : Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H (k + 1) :=
    hP1_sup ▸ sup_le (Group.commutator_le_twoStepCentralizer H (k + 1)) (Subgroup.zpowers_le.mpr
      ((Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers hv_mem hgen_k1.le).mpr hv_s1_mem))
  have hvs_mem : ⁅v, s⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 2) := by
    rw [lowerCentralSeries_succ]; exact Subgroup.commutator_mem_commutator hv_mem (mem_top s)
  have hvs_not : ⁅v, s⁆ ∉ (⊤ : Subgroup H).lowerCentralSeries (k + 3) := fun hvs3 ↦
    hH.twoStepCentralizer_ne_top hcard (by omega) (by omega) (by omega) <| eq_top_iff.mpr <|
      htop_sup ▸ sup_le hP1_k1 (Subgroup.zpowers_le.mpr
        ((Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers hv_mem hgen_k1.le).mpr hvs3))
  let z : Group.LowerCentralLieRing H :=
    Group.lowerCentralLieOf H (k + 2) (hF.gradedSymbol (k + 2) ⟨⁅v, s⁆, hvs_mem⟩)
  have hw_x0 : ⁅w, x₀⁆ = z := by
    simpa [w, x₀, z] using Group.lowerCentralLieOf_lie H (k + 1) 0 ⟨v, hv_mem⟩ ⟨s, mem_top s⟩
  have he0_ek1 : ⁅e 0, e (k + 1)⁆ = 0 := by
    have hu_k1_sup : u (k + 1) ∈
        (⊤ : Subgroup H).lowerCentralSeries (k + 2) ⊔ Subgroup.zpowers v :=
      hgen_k1 ▸ hu_mem (k + 1)
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hu_k1_sup
    obtain ⟨n_el, hn_el, z_el, hz_el, hprod⟩ := Set.mem_mul.mp hu_k1_sup
    obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz_el
    have hn_k1 := (⊤ : Subgroup H).lowerCentralSeries_antitone (Nat.le_succ (k + 1)) hn_el
    have hsub_eq :
        (⟨u (k + 1), hu_mem (k + 1)⟩ : ↥((⊤ : Subgroup H).lowerCentralSeries (k + 1))) =
          ⟨n_el, hn_k1⟩ * (⟨v, hv_mem⟩ ^ c) := by
      ext; rw [Subgroup.coe_mul, Subgroup.coe_zpow]; exact hprod.symm
    have hsym_eq : hF.gradedSymbol (k + 1) ⟨u (k + 1), hu_mem (k + 1)⟩ =
        c • hF.gradedSymbol (k + 1) ⟨v, hv_mem⟩ := by
      rw [hsub_eq, hF.gradedSymbol_mul, hF.gradedSymbol_zpow,
        (hF.gradedSymbol_eq_zero_iff (k + 1) ⟨n_el, hn_k1⟩).mpr hn_el, zero_add]
    have he_k1_eq : e (k + 1) = c • w := by
      change Group.lowerCentralLieOf H (k + 1) _ = _; rw [hsym_eq, map_zsmul]
    rw [he_k1_eq, lie_zsmul, he0_w, smul_zero]
  have he_sum_k1 : ∀ a : ℕ, a ≤ k + 1 →
      ⁅e a, e (k + 1 - a)⁆ = ((-1 : ℤ) ^ a * (a : ℤ)) • z := fun a ↦ by
    induction a with
    | zero => intro _; simpa using he0_ek1
    | succ a ih =>
      intro ha
      have hder := congrArg (fun y ↦ ⁅y, x₀⁆) (he_sum_k a (by omega))
      rw [lie_right_derivation, he_succ, he_succ, zsmul_lie, neg_lie, hw_x0,
        show k - a + 1 = k + 1 - a by omega,
        show k - a = k + 1 - (a + 1) by omega, ih (by omega)] at hder
      rw [eq_sub_of_add_eq hder, zsmul_neg, sub_eq_add_neg, ← neg_zsmul, ← neg_zsmul, ← add_zsmul]
      congr 1; push_cast; rw [pow_succ']; ring
  obtain ⟨m, hm_odd⟩ := hk_odd
  let half : ℕ := m + 1
  have hmid := he_sum_k1 half (by omega)
  rw [show k + 1 - half = half by omega, lie_self] at hmid
  have hhalf_z : half • z = 0 := by
    rcases Nat.even_or_odd half with h_ev | h_od
    · rw [h_ev.neg_one_pow, one_mul, natCast_zsmul] at hmid; exact hmid.symm
    · rw [h_od.neg_one_pow, neg_one_mul, neg_zsmul, natCast_zsmul] at hmid
      exact neg_eq_zero.mp hmid.symm
  have hhalf_ge_p := Nat.le_of_dvd (by omega)
    (dvd_of_nsmul_lowerCentralLieOf_eq_zero hH hcard (by omega) (by omega) hvs_mem hvs_not hhalf_z)
  omega

private lemma isMulCommutative_lowerCentralSeries_of_two_mul_prime_le {H : Type*} [Group H]
    (hH : IsMaximalClassPGroup p H) {k : ℕ} (hcard : Nat.card H = p ^ (k + 4))
    (h2p : 2 * p ≤ k + 1) :
    IsMulCommutative ↥((⊤ : Subgroup H).lowerCentralSeries (k + 1 - p)) := by
  have hp : p.Prime := Fact.out
  have := hp.two_le
  have : Finite H := hH.finite
  have : Group.IsNilpotent H := hH.isNilpotent
  have hbot : (⊤ : Subgroup H).lowerCentralSeries (k + 3) = ⊥ := by
    rw [← (by simpa using hH.nilpotencyClass_eq_of_natCard_eq_pow hcard :
      Group.nilpotencyClass H = k + 3), Subgroup.lowerCentralSeries_nilpotencyClass]
  let r : ℕ := k + 1 - p
  let A : Subgroup H := (⊤ : Subgroup H).lowerCentralSeries r
  have hAr1_bot : ⁅A, (⊤ : Subgroup H).lowerCentralSeries (r + 1)⁆ = ⊥ :=
    le_bot_iff.mp <| (Subgroup.commutator_lowerCentralSeries_le ⊤ r (r + 1)).trans <|
      ((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega)).trans_eq hbot
  let K_sub := ((⊤ : Subgroup H).lowerCentralSeries (r + 1)).subgroupOf A
  have : IsCyclic (↥A ⧸ K_sub) :=
    isCyclic_of_prime_card (hH.natCard_lowerCentralSeries_factor hcard (by omega) (by omega))
  have hker_cent : (QuotientGroup.mk' K_sub).ker ≤ Subgroup.center ↥A := fun y hy ↦
    Subgroup.mem_center_iff.mpr fun a ↦ Subtype.ext <| commutatorElement_eq_one_iff_mul_comm.mp <|
      Subgroup.mem_bot.mp <| hAr1_bot ▸ Subgroup.commutator_mem_commutator a.property
        (Subgroup.mem_subgroupOf.mp ((QuotientGroup.ker_mk' K_sub).le hy))
  exact (QuotientGroup.mk' K_sub).isMulCommutative_of_isCyclic_of_ker_le_center hker_cent

private lemma commutator_lt_firstTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    commutator G < Group.firstTwoStepCentralizer G := by
  have hp : p.Prime := Fact.out
  refine lt_of_le_of_ne (Group.commutator_le_firstTwoStepCentralizer G) fun heq ↦ ?_
  have h1 := hG.natCard_commutator hcard
  have h2 := hG.natCard_firstTwoStepCentralizer hcard hn
  rw [heq] at h1
  have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : n - 2 < n - 1)
  omega

private lemma pow_prime_mem_lowerCentralSeries_of_minimal {H : Type*} [Group H]
    (hH : IsMaximalClassPGroup p H) {k : ℕ} (hk2 : 2 ≤ k) (hcard : Nat.card H = p ^ (k + 4))
    (hmin : ∀ i, 1 ≤ i → i < k →
      Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H i)
    {s : H} (hs : s ∉ Group.firstTwoStepCentralizer H) :
    s ^ p ∈ (⊤ : Subgroup H).lowerCentralSeries k := by
  have : Finite H := hH.finite
  have htop_sup := hH.top_eq_firstTwoStepCentralizer_sup_zpowers hcard (by omega) hs
  have hall : ∀ i : ℕ, 1 ≤ i → i ≤ k → s ^ p ∈ (⊤ : Subgroup H).lowerCentralSeries i :=
    fun i hi1 ↦ Nat.le_induction
      (fun _ ↦ by
        rw [Subgroup.top_lowerCentralSeries_one, ← hH.frattini_eq_commutator]
        exact hH.isPGroup.top_agemo_one_le_frattini
          (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top s)))
      (fun j hj1 ih _ ↦ by
        have hsp_j : s ^ p ∈ (⊤ : Subgroup H).lowerCentralSeries j := ih (by omega)
        by_contra hsp_not
        have hgen_j := hH.lowerCentralSeries_eq_sup_zpowers hcard hj1 (by omega) hsp_j hsp_not
        have hcomm_sps : ⁅s ^ p, s⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2) := by
          rw [commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl s).pow_left p)]
          exact one_mem _
        have hs_j :=
          (Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers hsp_j hgen_j.le).mpr hcomm_sps
        exact hH.twoStepCentralizer_ne_top hcard (by omega) hj1 (by omega)
          (eq_top_iff.mpr <| htop_sup ▸ sup_le (hmin j hj1 (by omega))
            (Subgroup.zpowers_le.mpr hs_j)))
      i hi1
  exact hall k (by omega) le_rfl

private lemma false_of_minimal_blackburn_counterexample (hp_odd : Odd p)
    {H : Type*} [Group H] (hH : IsMaximalClassPGroup p H) {k : ℕ} (hk2 : 2 ≤ k)
    (hcard : Nat.card H = p ^ (k + 4))
    (hmin : ∀ i, 1 ≤ i → i < k →
      Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H i)
    (hfail : ¬ Group.firstTwoStepCentralizer H ≤ Group.twoStepCentralizer H k) : False := by
  open scoped IsMulCommutative in
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have : Finite H := hH.finite
  have : Group.IsNilpotent H := hH.isNilpotent
  have hbot : (⊤ : Subgroup H).lowerCentralSeries (k + 3) = ⊥ := by
    rw [← (by simpa using hH.nilpotencyClass_eq_of_natCard_eq_pow hcard :
      Group.nilpotencyClass H = k + 3), Subgroup.lowerCentralSeries_nilpotencyClass]
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (⊤ : Subgroup H), s ∉ Group.firstTwoStepCentralizer H := by
    by_contra! hall
    exact hH.firstTwoStepCentralizer_ne_top hcard (by omega) (eq_top_iff.mpr hall)
  obtain ⟨s₁, hs₁, hs₁_not⟩ :=
    exists_mem_notMem_of_lt (commutator_lt_firstTwoStepCentralizer hH hcard (by omega))
  have hP1_sup := hH.firstTwoStepCentralizer_eq_commutator_sup_zpowers hcard (by omega) hs₁ hs₁_not
  let u := Group.blackburnSeq s s₁
  have hu_mem : ∀ j : ℕ, u j ∈ (⊤ : Subgroup H).lowerCentralSeries j :=
    Group.blackburnSeq_mem_lowerCentralSeries s s₁
  have hu_not : ∀ j : ℕ, 1 ≤ j → j ≤ k → u j ∉ (⊤ : Subgroup H).lowerCentralSeries (j + 1) :=
    fun j hj1 hjk ↦ hH.blackburnSeq_notMem_of_minimal hk2 hcard hmin hs₁ hs₁_not hs hj1 hjk
  have hv_not : ⁅u k, s₁⁆ ∉ (⊤ : Subgroup H).lowerCentralSeries (k + 2) := fun hv2 ↦ by
    have hgen_k := hH.lowerCentralSeries_eq_sup_zpowers hcard (by omega) (by omega)
      (hu_mem k) (hu_not k (by omega) le_rfl)
    have hs1_mem :=
      (Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers (hu_mem k) hgen_k.le).mpr hv2
    exact hfail (hP1_sup.symm ▸ sup_le (Group.commutator_le_twoStepCentralizer H k)
      (Subgroup.zpowers_le.mpr hs1_mem))
  have h2p_le := two_mul_prime_le_of_minimal_blackburn_counterexample hp_odd hH hk2 hcard hmin
    hs₁ hs₁_not hs hv_not
  have hsp_k := pow_prime_mem_lowerCentralSeries_of_minimal hH hk2 hcard hmin hs
  let r : ℕ := k + 1 - p
  let A : Subgroup H := (⊤ : Subgroup H).lowerCentralSeries r
  have : IsMulCommutative ↥A :=
    isMulCommutative_lowerCentralSeries_of_two_mul_prime_le hH hcard h2p_le
  let τ_mul : ↥A →* ↥A :=
    { toFun := fun a ↦ ⟨s * a * s⁻¹, (inferInstance : A.Normal).conj_mem _ a.property s⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp [mul_assoc] }
  let τ : Module.End ℤ (Additive ↥A) := τ_mul.toAdditive.toIntLinearMap
  let δ : Module.End ℤ (Additive ↥A) := 1 - τ
  let uA : ℕ → Additive ↥A := fun m ↦
    Additive.ofMul ⟨u (r + m),
      ((⊤ : Subgroup H).lowerCentralSeries_antitone (Nat.le_add_right r m)) (hu_mem (r + m))⟩
  have hδ_pow_uA : ∀ d m : ℕ, (δ ^ d) (uA m) = uA (m + d) := fun d ↦ by
    induction d with
    | zero => intro m; simp
    | succ d ih =>
      intro m
      rw [pow_succ', mul_apply_eq_comp, ih m]
      apply Additive.toMul.injective; ext
      simp only [δ, LinearMap.sub_apply, one_apply_eq_self, toMul_sub, div_eq_mul_inv,
        Subgroup.coe_mul, InvMemClass.coe_inv]
      change u (r + (m + d)) * (s * u (r + (m + d)) * s⁻¹)⁻¹ = u (r + (m + (d + 1)))
      have hidx : r + (m + (d + 1)) = r + (m + d) + 1 := by omega
      dsimp only [u]; rw [hidx, Group.blackburnSeq_succ, commutatorElement_def]; simp [mul_assoc]
  have hsum_τ_uA : ∀ m : ℕ, ∑ i ∈ Finset.range p, (τ ^ i) (uA m) = 0 := fun m ↦ by
    let g := u (r + m - 1)
    have hgj : ⁅g, s⁆ = u (r + m) := by
      change ⁅u (r + m - 1), s⁆ = u (r + m)
      rw [← Group.blackburnSeq_succ, show r + m - 1 + 1 = r + m by omega]
    have htele : ∀ n : ℕ, s ^ n * g * (s ^ n)⁻¹ =
        (Additive.toMul (-∑ i ∈ Finset.range n, (τ ^ i) (uA m))).val * g := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        have hsgs : s * g * s⁻¹ = (Additive.toMul (-uA m)).val * g := by
          change s * g * s⁻¹ = (u (r + m))⁻¹ * g
          rw [← hgj]; simp [commutatorElement_def, mul_assoc]
        have hτ_sum : s * (Additive.toMul (-∑ i ∈ Finset.range n, (τ ^ i) (uA m))).val * s⁻¹ =
            (Additive.toMul (-∑ i ∈ Finset.range n, (τ ^ (i + 1)) (uA m))).val := by
          change (Additive.toMul (τ (-∑ i ∈ Finset.range n, (τ ^ i) (uA m)))).val = _
          rw [map_neg, map_sum]; congr 3
          exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_apply_eq_comp]
        calc s ^ (n + 1) * g * (s ^ (n + 1))⁻¹
            = (s * (s ^ n * g * (s ^ n)⁻¹) * s⁻¹) := by rw [pow_succ', mul_inv_rev]; group
          _ = (s * (Additive.toMul (-∑ i ∈ Finset.range n, (τ ^ i) (uA m))).val * s⁻¹) *
                (s * g * s⁻¹) := by rw [ihn]; group
          _ = (Additive.toMul (-∑ i ∈ Finset.range (n + 1), (τ ^ i) (uA m))).val * g := by
            rw [hτ_sum, hsgs, ← mul_assoc]; congr 1
            rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, neg_add_rev,
              add_comm (-uA m), toMul_add, Subgroup.coe_mul]
    have hg_mem : g ∈ (⊤ : Subgroup H).lowerCentralSeries (k - p) :=
      ((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega : k - p ≤ r + m - 1))
        (hu_mem (r + m - 1))
    have hsp_g : ⁅s ^ p, g⁆ = 1 := Subgroup.mem_bot.mp (hbot ▸
      ((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega))
        (Subgroup.commutator_lowerCentralSeries_le ⊤ k (k - p)
          (Subgroup.commutator_mem_commutator hsp_k hg_mem)))
    have hmul1 : Additive.toMul (-∑ i ∈ Finset.range p, (τ ^ i) (uA m)) = 1 := Subtype.ext <|
      (mul_left_inj g).mp ((htele p).symm.trans (by
        rw [commutatorElement_eq_one_iff_mul_comm.mp hsp_g, mul_inv_cancel_right, Subgroup.coe_one,
          one_mul]))
    exact neg_eq_zero.mp (Additive.toMul.injective (hmul1.trans toMul_zero.symm))
  have hexpand_uA : ∀ m : ℕ, p • uA m + (∑ t ∈ Finset.range (p - 2),
      p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • uA (m + (t + 1)))) + uA (m + (p - 1)) = 0 :=
    fun m ↦ by
      have h0 := hsum_τ_uA m
      have h1_sub : (1 - δ : Module.End ℤ (Additive ↥A)) = τ := by ext a; simp [δ]
      rw [← h1_sub, sum_range_one_sub_pow_apply δ hp3 hp_odd (uA m), hδ_pow_uA] at h0
      convert h0 using 2; congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hδ_pow_uA]
  let B_sub : AddSubgroup (Additive ↥A) :=
    ((⊤ : Subgroup H).lowerCentralSeries (k + 2)).subgroupOf A |>.toAddSubgroup
  have hmem_B_iff : ∀ a : Additive ↥A,
      a ∈ B_sub ↔ (Additive.toMul a).val ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 2) :=
    fun _ ↦ Iff.rfl
  have hchoose_B : ∀ t < p - 2, ∀ a : Additive ↥A, p • a ∈ B_sub →
      p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • a) ∈ B_sub := fun t ht a ha ↦ by
    obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega : t + 2 ≠ 0) (by omega : t + 2 < p)
    rw [hq, mul_comm p q, mul_smul]
    exact B_sub.nsmul_mem
      (by rw [← smul_comm ((-1 : ℤ) ^ (t + 1)) p]; exact B_sub.zsmul_mem ha _) q
  have hpow_mem_k2 : ∀ d m : ℕ, 2 ≤ m → m ≤ p → p - m = d →
      ∀ y ∈ (⊤ : Subgroup H).lowerCentralSeries (r + m),
        y ^ p ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 2) := fun d ↦ by
    induction d with
    | zero =>
      intro m _ hmp hd y hy; rw [show r + m = k + 1 by omega] at hy
      let K₁ := (⊤ : Subgroup H).lowerCentralSeries (k + 1)
      let K₂ := (⊤ : Subgroup H).lowerCentralSeries (k + 2)
      have hq : (QuotientGroup.mk (s := K₂.subgroupOf K₁) ⟨y, hy⟩) ^ p = 1 := by
        rw [← hH.natCard_lowerCentralSeries_factor (k := k + 1) hcard (by omega) (by omega)]
        exact pow_card_eq_one'
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
    | succ d ihd =>
      intro m hm2 hmp hd
      have hnext := ihd (m + 1) (by omega) (by omega) (by omega)
      have huA_p : p • uA m ∈ B_sub := by
        have hlast_mem : uA (m + (p - 1)) ∈ B_sub := (hmem_B_iff _).mpr
          (((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega)) (hu_mem (r + (m + (p - 1)))))
        have hmid_mem : (∑ t ∈ Finset.range (p - 2),
            p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • uA (m + (t + 1)))) ∈ B_sub :=
          B_sub.sum_mem fun t ht ↦ hchoose_B t (Finset.mem_range.mp ht) _
            ((hmem_B_iff _).mpr (hnext _ (((⊤ : Subgroup H).lowerCentralSeries_antitone
              (by omega)) (hu_mem (r + (m + (t + 1)))))))
        have hex := hexpand_uA m; rw [add_assoc] at hex
        rw [eq_neg_of_add_eq_zero_left hex]; exact B_sub.neg_mem (B_sub.add_mem hmid_mem hlast_mem)
      have hgen_j := hH.lowerCentralSeries_eq_sup_zpowers hcard (by omega) (by omega)
        (hu_mem (r + m)) (hu_not (r + m) (by omega) (by omega))
      intro y hy
      rw [hgen_j, ← SetLike.mem_coe, Subgroup.normal_mul] at hy
      obtain ⟨z_el, hz_el, w_el, hw_el, rfl⟩ := Set.mem_mul.mp hy
      obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw_el
      have hcomm_zu : Commute z_el ((u (r + m)) ^ c) := by
        change z_el * (u (r + m)) ^ c = (u (r + m)) ^ c * z_el
        simpa only [Subgroup.coe_mul] using congrArg Subtype.val (mul_comm'
          (⟨z_el, (⊤ : Subgroup H).lowerCentralSeries_antitone (by omega) hz_el⟩ : ↥A)
          (⟨(u (r + m)) ^ c, zpow_mem ((⊤ : Subgroup H).lowerCentralSeries_antitone
            (Nat.le_add_right r m) (hu_mem (r + m))) c⟩ : ↥A))
      have hpow_swap : ((u (r + m)) ^ c) ^ p = ((u (r + m)) ^ p) ^ c := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm c (p : ℤ), zpow_mul, zpow_natCast]
      rw [hcomm_zu.mul_pow, hpow_swap]
      exact mul_mem (hnext z_el (by simpa [Nat.add_assoc] using hz_el))
        (zpow_mem ((hmem_B_iff (p • uA m)).mp huA_p) c)
  have hpow_r2 := hpow_mem_k2 (p - 2) 2 le_rfl (by omega) rfl
  have hcomm_A : ∀ x ∈ A, ⁅x, s₁⁆ ∈ A := fun x hx ↦
    (⊤ : Subgroup H).lowerCentralSeries_antitone (Nat.le_succ r)
      (by rw [lowerCentralSeries_succ]; exact Subgroup.commutator_mem_commutator hx (mem_top s₁))
  let δ₁_mul : ↥A →* ↥A :=
    { toFun := fun a ↦ ⟨⁅(a : H), s₁⁆, hcomm_A a a.property⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by
        ext; change ⁅(a : H) * (b : H), s₁⁆ = ⁅(a : H), s₁⁆ * ⁅(b : H), s₁⁆
        let a1 : ↥A := ⟨⁅(a : H), s₁⁆, hcomm_A a a.property⟩
        let b1 : ↥A := ⟨⁅(b : H), s₁⁆, hcomm_A b b.property⟩
        have hab1 : (a : H) * (b1 : H) = (b1 : H) * (a : H) := by
          simpa only [Subgroup.coe_mul] using congrArg Subtype.val (mul_comm' a b1)
        rw [commutatorElement_mul_left_eq_conj_mul]
        change (a : H) * (b1 : H) * (a : H)⁻¹ * (a1 : H) = (a1 : H) * (b1 : H)
        rw [hab1, mul_inv_cancel_right]
        simpa only [Subgroup.coe_mul] using congrArg Subtype.val (mul_comm' b1 a1) }
  let δ₁ : Additive ↥A →+ Additive ↥A := δ₁_mul.toAdditive
  have hex_0 := congrArg δ₁ (hexpand_uA 0)
  rw [map_add, map_add, map_nsmul, map_sum, map_zero] at hex_0
  have hcomm_u_s1 : ∀ j, 1 ≤ j → j < k →
      ⁅u j, s₁⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2) := fun j hj1 hjk ↦
    Group.mem_twoStepCentralizer_iff.mp (hmin j hj1 hjk hs₁) (u j) (hu_mem j)
  have hterm1_B : p • δ₁ (uA 0) ∈ B_sub := (hmem_B_iff _).mpr <| by
    simpa [uA, δ₁, δ₁_mul] using hpow_r2 ⁅u r, s₁⁆ (hcomm_u_s1 r (by omega) (by omega))
  have hterm2_B : (∑ t ∈ Finset.range (p - 2),
      δ₁ (p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • uA (0 + (t + 1))))) ∈ B_sub :=
    B_sub.sum_mem fun t ht ↦ by
      have htp : t < p - 2 := Finset.mem_range.mp ht
      rw [map_nsmul, map_zsmul]
      refine hchoose_B t htp _ ((hmem_B_iff _).mpr ?_)
      simpa [uA, δ₁, δ₁_mul] using hpow_r2 ⁅u (r + (t + 1)), s₁⁆
        (((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega))
          (hcomm_u_s1 (r + (t + 1)) (by omega) (by omega)))
  have hlast_B : δ₁ (uA (0 + (p - 1))) ∈ B_sub := by
    rw [eq_neg_of_add_eq_zero_right hex_0]; exact B_sub.neg_mem (B_sub.add_mem hterm1_B hterm2_B)
  exact hv_not <| by
    have hmem := (hmem_B_iff (δ₁ (uA (0 + (p - 1))))).mp hlast_B
    change ⁅u (r + (0 + (p - 1))), s₁⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 2) at hmem
    rwa [show r + (0 + (p - 1)) = k by omega] at hmem

/-- **Blackburn's Fundamental Centralizer Theorem** (Blackburn 1958; Huppert III.14.14): for any
odd prime $p$, any maximal-class $p$-group $G$ of order $p^n$ ($n \ge 4$), and every $k$ with
$1 \le k \le n - 4$ (`0`-indexed `lowerCentralSeries`),
$$[P_1(G), \gamma_k(G)] \le \gamma_{k+2}(G).$$ -/
theorem commutator_firstTwoStepCentralizer_lowerCentralSeries_le (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 4) :
    ⁅Group.firstTwoStepCentralizer G, (⊤ : Subgroup G).lowerCentralSeries k⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  rw [← Group.le_twoStepCentralizer_iff_commutator_le]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [Group.firstTwoStepCentralizer_def]
    · by_contra hfail
      let N := (⊤ : Subgroup G).lowerCentralSeries (k + 3)
      have hQ := hG.quotient_lowerCentralSeries hcard (by omega) (by omega : k + 3 ≤ n - 1)
      have hQ_card :=
        hG.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega : k + 3 ≤ n - 1)
      have hminQ : ∀ i, 1 ≤ i → i < k →
          Group.firstTwoStepCentralizer (G ⧸ N) ≤ Group.twoStepCentralizer (G ⧸ N) i :=
        fun i hi1 hik ↦ by
          rw [← Group.map_firstTwoStepCentralizer_mk' ((⊤ : Subgroup G).lowerCentralSeries_antitone
                (by omega : 3 ≤ k + 3)),
            ← Group.map_twoStepCentralizer_mk' ((⊤ : Subgroup G).lowerCentralSeries_antitone
                (by omega : i + 2 ≤ k + 3))]
          exact Subgroup.map_mono (ih i hik hi1 (by omega))
      have hfailQ : ¬ Group.firstTwoStepCentralizer (G ⧸ N) ≤
          Group.twoStepCentralizer (G ⧸ N) k := fun hleQ ↦ by
        have hcomap := Subgroup.comap_mono (f := QuotientGroup.mk' N) hleQ
        rw [Group.comap_firstTwoStepCentralizer_mk' ((⊤ : Subgroup G).lowerCentralSeries_antitone
              (by omega : 3 ≤ k + 3)),
          Group.comap_twoStepCentralizer_mk' ((⊤ : Subgroup G).lowerCentralSeries_antitone
              (by omega : k + 2 ≤ k + 3))] at hcomap
        exact hfail hcomap
      exact false_of_minimal_blackburn_counterexample hp_odd hQ hk2 hQ_card hminQ hfailQ

/-- **Equality of two-step centralizers for odd prime $p$** (Blackburn 1958; Huppert III.14.14):
in a maximal-class $p$-group $G$ of order $p^n$ ($p$ odd prime, $n \ge 4$), every two-step
centralizer `Group.twoStepCentralizer G k` with $1 \le k \le n - 4$ coincides with
`Group.firstTwoStepCentralizer G`. -/
theorem twoStepCentralizer_eq_firstTwoStepCentralizer (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 4) :
    Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G := by
  have : Finite G := hG.finite
  have hle := Group.le_twoStepCentralizer_iff_commutator_le.mpr
    (hG.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard hn hk1 hkn)
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hG.natCard_twoStepCentralizer hcard hn hk1 (by omega),
    hG.natCard_firstTwoStepCentralizer hcard hn]

/-! ### 4. Uniform Blackburn Generators for Odd Primes -/

/-- For any maximal-class $p$-group $G$ of order $p^n$ ($p$ odd prime, $n \ge 4$) and any elements
$s_1 \in P_1(G) \setminus [G, G]$ and $s \notin P_1(G) \cup \mathrm{twoStepCentralizer}(G, n - 3)$,
every term $u_j = \mathrm{blackburnSeq}(s, s_1, j)$ with $1 \le j \le n - 2$ generates
$\gamma_j(G) / \gamma_{j+1}(G)$. -/
theorem blackburnSeq_mem_and_notMem_lowerCentralSeries (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {s s₁ : G} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G)
    (hs₁' : s ∉ Group.firstTwoStepCentralizer G)
    (hs₂' : s ∉ Group.twoStepCentralizer G (n - 3)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) :
    Group.blackburnSeq s s₁ j ∈ (⊤ : Subgroup G).lowerCentralSeries j ∧
      Group.blackburnSeq s s₁ j ∉ (⊤ : Subgroup G).lowerCentralSeries (j + 1) := by
  refine ⟨Group.blackburnSeq_mem_lowerCentralSeries s s₁ j, ?_⟩
  revert hjn
  refine Nat.le_induction
    (fun _ ↦ hG.blackburnSeq_one_notMem_lowerCentralSeries_two hcard hn hs₁ hs₁_not hs₁')
    (fun i hi1 ih _ hui_succ ↦ ?_) j hj1
  have hgen_i := hG.lowerCentralSeries_eq_sup_zpowers hcard hi1 (by omega)
    (Group.blackburnSeq_mem_lowerCentralSeries s s₁ i) (ih (by omega))
  have hs_mem := (Group.mem_twoStepCentralizer_iff_of_le_sup_zpowers
    (Group.blackburnSeq_mem_lowerCentralSeries s s₁ i) hgen_i.le).mpr hui_succ
  rcases eq_or_lt_of_le (by omega : i ≤ n - 3) with rfl | hi_lt
  · exact hs₂' hs_mem
  · rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard hn hi1 (by omega)] at hs_mem
    exact hs₁' hs_mem

/-- **Existence of uniform Blackburn generators** (Blackburn 1958; Huppert III.14.15): for any odd
prime $p$ and any maximal-class $p$-group $G$ of order $p^n$ ($n \ge 4$), there exist $s, s_1 \in G$
such that $\langle s, s_1 \rangle = G$, $s_1 \in P_1(G) \setminus [G, G]$,
$s \notin P_1(G) \cup \mathrm{twoStepCentralizer}(G, n - 3)$, every right-iterated commutator
$u_j = \mathrm{blackburnSeq}(s, s_1, j)$ ($1 \le j \le n - 2$) lies in
$\gamma_j(G) \setminus \gamma_{j+1}(G)$, and $[u_j, s_1] \in \gamma_{j+2}(G)$ for all
$1 \le j \le n - 4$. -/
theorem exists_blackburn_generators (hp_odd : Odd p) (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    ∃ s s₁ : G, Subgroup.closure ({s, s₁} : Set G) = ⊤ ∧ s₁ ∈ Group.firstTwoStepCentralizer G ∧
      s₁ ∉ commutator G ∧ s ∉ Group.firstTwoStepCentralizer G ∧
      s ∉ Group.twoStepCentralizer G (n - 3) ∧
      (∀ j, 1 ≤ j → j ≤ n - 2 →
        Group.blackburnSeq s s₁ j ∈ (⊤ : Subgroup G).lowerCentralSeries j ∧
          Group.blackburnSeq s s₁ j ∉ (⊤ : Subgroup G).lowerCentralSeries (j + 1)) ∧
      (∀ j, 1 ≤ j → j ≤ n - 4 →
        ⁅Group.blackburnSeq s s₁ j, s₁⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (j + 2)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have : Finite G := hG.finite
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨s₁, hs₁, hs₁_not⟩ :=
    exists_mem_notMem_of_lt (commutator_lt_firstTwoStepCentralizer hG hcard hn)
  let H₁ := Group.firstTwoStepCentralizer G
  let H₂ := Group.twoStepCentralizer G (n - 3)
  have hex_s : ∃ s : G, s ∉ H₁ ∧ s ∉ H₂ := by
    by_contra! hcov
    let S₁ : Finset G := Finset.univ.filter (· ∈ H₁)
    let S₂ : Finset G := Finset.univ.filter (· ∈ H₂)
    have hcard_f : ∀ K : Subgroup G, (Finset.univ.filter (· ∈ K)).card = Nat.card ↥K := fun K ↦ by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    have hle_sum : p ^ n ≤ p ^ (n - 1) + p ^ (n - 1) := calc
      p ^ n = (Finset.univ : Finset G).card := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card fun g _ ↦ by
          by_cases hg1 : g ∈ H₁
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hcov g hg1⟩)
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ = p ^ (n - 1) + p ^ (n - 1) := by
          rw [hcard_f H₁, hcard_f H₂, hG.natCard_firstTwoStepCentralizer hcard hn,
            hG.natCard_twoStepCentralizer hcard hn (by omega) le_rfl]
    have hpow : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3le := Nat.mul_le_mul_right (p ^ (n - 1)) hp3
    have hpos : 0 < p ^ (n - 1) := pow_pos hp.pos _
    omega
  obtain ⟨s, hs₁', hs₂'⟩ := hex_s
  refine ⟨s, s₁, hG.closure_pair_eq_top_of_firstTwoStepCentralizer hcard hn hs₁ hs₁_not hs₁',
    hs₁, hs₁_not, hs₁', hs₂',
    fun j hj1 hjn ↦ hG.blackburnSeq_mem_and_notMem_lowerCentralSeries hp_odd hcard hn
      hs₁ hs₁_not hs₁' hs₂' hj1 hjn,
    fun j hj1 hjn4 ↦ ?_⟩
  have hs₁_j : s₁ ∈ Group.twoStepCentralizer G j := by
    rwa [hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard hn hj1 hjn4]
  exact Group.mem_twoStepCentralizer_iff.mp hs₁_j (Group.blackburnSeq s s₁ j)
    (Group.blackburnSeq_mem_lowerCentralSeries s s₁ j)

end BlackburnFundamentalTheorem

end IsMaximalClassPGroup

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Group

section Witnesses

private lemma commutatorElement_inl_inr {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (n : N) (g : G) :
    ⁅(SemidirectProduct.inl n : N ⋊[φ] G), (SemidirectProduct.inr g : N ⋊[φ] G)⁆ =
      SemidirectProduct.inl (n * (φ g n)⁻¹) := by
  have h := SemidirectProduct.inl_aut (φ := φ) g n⁻¹
  rw [map_inv] at h
  rw [commutatorElement_def, ← map_inv, ← map_inv, mul_assoc (SemidirectProduct.inl n),
    mul_assoc (SemidirectProduct.inl n), ← h, ← map_mul]

private def shiftFiveThreeVec (t : ZMod 5) (v : Fin 3 → ZMod 5) : Fin 3 → ZMod 5
  | ⟨0, _⟩ => v 0 + t * v 1 + 3 * t * (t - 1) * v 2
  | ⟨1, _⟩ => v 1 + t * v 2
  | ⟨2, _⟩ => v 2

private lemma shiftFiveThreeVec_zero (v : Fin 3 → ZMod 5) : shiftFiveThreeVec 0 v = v := by
  funext ⟨i, hi⟩; interval_cases i <;> simp [shiftFiveThreeVec]

private lemma shiftFiveThreeVec_add_apply (s t : ZMod 5) (v : Fin 3 → ZMod 5) :
    shiftFiveThreeVec s (shiftFiveThreeVec t v) = shiftFiveThreeVec (s + t) v := by
  have hc2 : 3 * t * (t - 1) + s * t + 3 * s * (s - 1) = 3 * (s + t) * (s + t - 1) := by
    revert s t; decide
  funext ⟨i, hi⟩; interval_cases i
  · change (v 0 + t * v 1 + 3 * t * (t - 1) * v 2) + s * (v 1 + t * v 2) +
        3 * s * (s - 1) * v 2 = v 0 + (s + t) * v 1 + 3 * (s + t) * (s + t - 1) * v 2
    rw [← hc2]; ring
  · change (v 1 + t * v 2) + s * v 2 = v 1 + (s + t) * v 2; ring
  · rfl

private lemma shiftFiveThreeVec_map_add (t : ZMod 5) (v w : Fin 3 → ZMod 5) :
    shiftFiveThreeVec t (v + w) = shiftFiveThreeVec t v + shiftFiveThreeVec t w := by
  funext ⟨i, hi⟩; interval_cases i <;> simp only [shiftFiveThreeVec, Pi.add_apply] <;> ring

/-- Unipotent shift action of $\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ on
$\mathrm{Multiplicative}((\mathbb{Z}/5\mathbb{Z})^3)$ sending $1 \mapsto (v \mapsto (v_0 + v_1,
v_1 + v_2, v_2))$. -/
def unipotentShiftFiveThreeHom :
    Multiplicative (ZMod 5) →* MulAut (Multiplicative (Fin 3 → ZMod 5)) where
  toFun t :=
    { toFun := fun v ↦
        Multiplicative.ofAdd (shiftFiveThreeVec (Multiplicative.toAdd t) (Multiplicative.toAdd v))
      invFun := fun v ↦ Multiplicative.ofAdd
        (shiftFiveThreeVec (-Multiplicative.toAdd t) (Multiplicative.toAdd v))
      left_inv := fun v ↦ by simp [shiftFiveThreeVec_add_apply, shiftFiveThreeVec_zero]
      right_inv := fun v ↦ by simp [shiftFiveThreeVec_add_apply, shiftFiveThreeVec_zero]
      map_mul' := fun v w ↦ by simp [← ofAdd_add, shiftFiveThreeVec_map_add] }
  map_one' := MulEquiv.ext fun v ↦ by simp [shiftFiveThreeVec_zero]
  map_mul' s t := MulEquiv.ext fun v ↦ by simp [MulAut.mul_apply, shiftFiveThreeVec_add_apply]

/-- Definitional evaluation of `Group.unipotentShiftFiveThreeHom`. -/
theorem unipotentShiftFiveThreeHom_def (t : ZMod 5) (v : Fin 3 → ZMod 5) :
    unipotentShiftFiveThreeHom (Multiplicative.ofAdd t) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (fun i ↦ match i with
        | ⟨0, _⟩ => v 0 + t * v 1 + 3 * t * (t - 1) * v 2
        | ⟨1, _⟩ => v 1 + t * v 2
        | ⟨2, _⟩ => v 2) := by
  rw [unipotentShiftFiveThreeHom]; rfl

/-- Concrete maximal-class $5$-group $(\mathbb{Z}/5\mathbb{Z})^3 \rtimes (\mathbb{Z}/5\mathbb{Z})$
of order $5^4 = 625$. -/
abbrev UnipotentShiftFiveThree : Type :=
  Multiplicative (Fin 3 → ZMod 5) ⋊[unipotentShiftFiveThreeHom] Multiplicative (ZMod 5)

/-- `Group.UnipotentShiftFiveThree` has cardinality $5^4 = 625$. -/
theorem natCard_unipotentShiftFiveThree : Nat.card UnipotentShiftFiveThree = 5 ^ 4 := by
  let e : UnipotentShiftFiveThree ≃ Multiplicative (Fin 3 → ZMod 5) × Multiplicative (ZMod 5) :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  decide

/-- `Group.UnipotentShiftFiveThree` has nilpotency class $3$. -/
theorem nilpotencyClass_unipotentShiftFiveThree :
    Group.nilpotencyClass UnipotentShiftFiveThree = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have hcard := natCard_unipotentShiftFiveThree
  have : Finite UnipotentShiftFiveThree := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have : Group.IsNilpotent UnipotentShiftFiveThree := (IsPGroup.of_card hcard).isNilpotent
  have hle : Group.nilpotencyClass UnipotentShiftFiveThree ≤ 3 :=
    IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (p := 5) (by decide : 2 ≤ 4) hcard
  have hnle : ¬ Group.nilpotencyClass UnipotentShiftFiveThree ≤ 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]; intro hbot
    let e₂ : Fin 3 → ZMod 5 := fun i ↦ if i = 2 then 1 else 0
    let s₁ : UnipotentShiftFiveThree := SemidirectProduct.inl (Multiplicative.ofAdd e₂)
    let s : UnipotentShiftFiveThree := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    let d : (Fin 3 → ZMod 5) → (Fin 3 → ZMod 5) := fun v ↦ v - shiftFiveThreeVec 1 v
    have hstep : ∀ v : Fin 3 → ZMod 5,
        ⁅(SemidirectProduct.inl (Multiplicative.ofAdd v) : UnipotentShiftFiveThree), s⁆ =
          SemidirectProduct.inl (Multiplicative.ofAdd (d v)) := fun v ↦ by
      rw [commutatorElement_inl_inr, unipotentShiftFiveThreeHom_def]
      congr 1; change Multiplicative.ofAdd v * (Multiplicative.ofAdd (shiftFiveThreeVec 1 v))⁻¹ = _
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
    have h2 : blackburnSeq s s₁ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (d (d e₂))) := by
      simp only [blackburnSeq_succ, blackburnSeq_zero, s₁, hstep]
    have heq1 : blackburnSeq s s₁ 2 = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ blackburnSeq_mem_lowerCentralSeries s s₁ 2)
    have h1_coord : (Multiplicative.toAdd (blackburnSeq s s₁ 2).left) 0 = 1 := by
      rw [h2, SemidirectProduct.left_inl, toAdd_ofAdd]
      simp only [d, shiftFiveThreeVec, Pi.sub_apply, e₂]; decide
    rw [heq1] at h1_coord; exact zero_ne_one h1_coord
  omega

/-- `Group.UnipotentShiftFiveThree` is a maximal-class $5$-group of order $5^4 = 625$. -/
theorem isMaximalClassPGroup_five_unipotentShiftFiveThree :
    IsMaximalClassPGroup 5 UnipotentShiftFiveThree :=
  isMaximalClassPGroup_iff.mpr
    ⟨4, by decide, natCard_unipotentShiftFiveThree, nilpotencyClass_unipotentShiftFiveThree⟩

/-- On `Group.UnipotentShiftFiveThree`, Blackburn's first two-step centralizer has index $5$. -/
theorem index_firstTwoStepCentralizer_unipotentShiftFiveThree :
    (firstTwoStepCentralizer UnipotentShiftFiveThree).index = 5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  isMaximalClassPGroup_five_unipotentShiftFiveThree.index_firstTwoStepCentralizer
    natCard_unipotentShiftFiveThree (by decide)

/-- Separation witness: `Group.firstTwoStepCentralizer UnipotentShiftFiveThree ≠ ⊤`. -/
theorem firstTwoStepCentralizer_unipotentShiftFiveThree_ne_top :
    firstTwoStepCentralizer UnipotentShiftFiveThree ≠ ⊤ :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  isMaximalClassPGroup_five_unipotentShiftFiveThree.firstTwoStepCentralizer_ne_top
    natCard_unipotentShiftFiveThree (by decide)

/-- Commutative separation witness of the same order $5^4 = 625$: on the elementary abelian
$5$-group `Multiplicative (Fin 4 → ZMod 5)`, `Group.firstTwoStepCentralizer` equals $\top$. -/
theorem firstTwoStepCentralizer_fin_four_zmod_five :
    firstTwoStepCentralizer (Multiplicative (Fin 4 → ZMod 5)) = ⊤ :=
  firstTwoStepCentralizer_eq_top_of_isMulCommutative _

/-- Sharpness of $4 \le n$ in `IsMaximalClassPGroup.firstTwoStepCentralizer_ne_top`: on the
order-$p^3$ maximal-class Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` ($n = 3$),
$\gamma_2 = \bot$, so `Group.firstTwoStepCentralizer` equals $\top$. -/
theorem firstTwoStepCentralizer_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    firstTwoStepCentralizer (TauCeti.HeisenbergGroup (ZMod p)) = ⊤ := by
  have hH : IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
    isMaximalClassPGroup_heisenbergGroup_zmod
  have : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod p)) := hH.isNilpotent
  have hcl : Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod p)) = 2 :=
    hH.nilpotencyClass_eq_of_natCard_eq_pow
      (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])
  have hbot2 : (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))).lowerCentralSeries 2 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  rw [eq_top_iff, le_firstTwoStepCentralizer_iff, Subgroup.commutator_comm,
    ← lowerCentralSeries_succ, hbot2]
  exact bot_le

end Witnesses

end Group

end

module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Nilpotent.Hypercenter

import PaperLib.GroupTheory.Factorization.Basic
import PaperLib.GroupTheory.Finite.Hall.Solvable

/-!
# Hall Systems, System Normalizers, and Intersection Counts

This module develops the foundational theory of Hall systems and system normalizers in finite
groups over `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Hall systems (`PaperLib.Subgroup.IsHallSystem`)**: collections of subgroups containing a unique
   Hall $\pi$-subgroup for each subset $\pi \subseteq \pi(G)$ of prime divisors of $|G|$ whose
   members pairwise permute as subgroups, together with boundary members ($\bot$ and $\top$),
   uniqueness of normal Hall members, conjugation and isomorphism invariance, and uniqueness in
   finite nilpotent groups.
2. **System normalizers (`PaperLib.Subgroup.systemNormalizer`,
   `PaperLib.Subgroup.IsSystemNormalizer`)**: the intersection
   $\bigcap_{K \in \mathcal{H}} N_G(K)$ of the normalizers of all members of a Hall system
   $\mathcal{H}$, conjugation equivariance, isomorphism invariance, and identification $D = \top$
   in finite nilpotent groups.
3. **Minimum system-normalizer intersection count
   (`PaperLib.Group.minSystemNormalizerInterCount`)**: the least positive number of system
   normalizers of $G$ whose intersection equals the hypercenter $Z_\infty(G)$, together with
   Finset and indexed-family comparison bounds and isomorphism invariance.

## Main definitions

- `PaperLib.Subgroup.IsHallSystem`: Hall system of a finite group.
- `PaperLib.Subgroup.systemNormalizer`: system normalizer $D(\mathcal{H})$ of a collection of
  subgroups.
- `PaperLib.Subgroup.IsSystemNormalizer`: predicate for being a system normalizer of a group.
- `PaperLib.Group.minSystemNormalizerInterCount`: minimum positive number of system normalizers
  whose intersection equals the hypercenter.

## Main results

- `PaperLib.Subgroup.IsHallSystem.bot_mem`, `PaperLib.Subgroup.IsHallSystem.top_mem`,
  `PaperLib.Subgroup.IsHallPiSubgroup.eq_of_normal`, `PaperLib.Subgroup.IsHallSystem.mem_of_normal`:
  boundary and normal Hall members.
- `PaperLib.Subgroup.IsHallSystem.map_mulEquiv`,
  `PaperLib.Subgroup.isHallSystem_image_map_mulEquiv_iff`,
  `PaperLib.Subgroup.IsHallSystem.conj_smul`,
  `PaperLib.Subgroup.systemNormalizer_map_mulEquiv`,
  `PaperLib.Subgroup.systemNormalizer_conj_smul`,
  `PaperLib.Subgroup.IsSystemNormalizer.conj_smul`,
  `PaperLib.Subgroup.IsSystemNormalizer.map_mulEquiv`,
  `PaperLib.Subgroup.isSystemNormalizer_map_mulEquiv_iff`: conjugation and isomorphism invariance.
- `PaperLib.Subgroup.isSystemNormalizer_of_isNilpotent`: nilpotent characterization.
- `PaperLib.Group.minSystemNormalizerInterCount_le_of_exists`,
  `PaperLib.Group.le_minSystemNormalizerInterCount_of_forall`,
  `PaperLib.Group.minSystemNormalizerInterCount_eq_of_bounds`,
  `PaperLib.Group.le_minSystemNormalizerInterCount_of_forall_family`,
  `PaperLib.Group.minSystemNormalizerInterCount_le_of_exists_family`,
  `PaperLib.MulEquiv.minSystemNormalizerInterCount_eq`: intersection-count bounds and isomorphism
  invariance.

## References

- P. Hall, *On the System Normalizers of a Soluble Group*, Proceedings of the London Mathematical
  Society s2-43 (1938), 507–528, DOI `10.1112/plms/s2-43.6.507`.
- K. Doerk and T. O. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics **4**,
  De Gruyter, 1992, DOI `10.1515/9783110870138`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics **80**,
  Springer, 1982, DOI `10.1007/978-1-4684-0128-8`.
* Ting Gong, Yuan Lu, Yong Yang, Michael Ruofan Zeng, *On Intersections of System Normalizers*,
  arXiv:2609.22764 (2026) (source licensed under CC BY 4.0).

## Tags

finite groups, Hall system, system normalizer, hypercenter, nilpotent groups
-/

public section

open scoped Pointwise

namespace PaperLib

namespace Subgroup

open _root_.Subgroup

/-! ### 1. Hall systems and boundary/normal uniqueness -/

section HallSystemDefs

variable {G : Type*} [Group G]

/-- A collection `ℋ` of subgroups of a finite group `G` is a *Hall system*
(`PaperLib.Subgroup.IsHallSystem`) if every member of `ℋ` is a Hall `π`-subgroup for some subset
`π` of the prime divisors of `|G|`, every such subset `π` has a unique Hall `π`-subgroup in `ℋ`,
and any two members of `ℋ` permute as subgroups. -/
def IsHallSystem (ℋ : Set (_root_.Subgroup G)) : Prop :=
  (∀ K ∈ ℋ, ∃ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors ∧
    K.IsHallPiSubgroup (π : Set ℕ)) ∧
  (∀ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors →
    ∃! K, K ∈ ℋ ∧ K.IsHallPiSubgroup (π : Set ℕ)) ∧
  (∀ K₁ ∈ ℋ, ∀ K₂ ∈ ℋ, Commute (K₁ : Set G) (K₂ : Set G))

/-- Definitional expansion of `PaperLib.Subgroup.IsHallSystem`. -/
theorem isHallSystem_def (ℋ : Set (_root_.Subgroup G)) :
    IsHallSystem ℋ =
      ((∀ K ∈ ℋ, ∃ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors ∧
        K.IsHallPiSubgroup (π : Set ℕ)) ∧
      (∀ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors →
        ∃! K, K ∈ ℋ ∧ K.IsHallPiSubgroup (π : Set ℕ)) ∧
      (∀ K₁ ∈ ℋ, ∀ K₂ ∈ ℋ, Commute (K₁ : Set G) (K₂ : Set G))) := by
  rfl

/-- Logical characterization of `PaperLib.Subgroup.IsHallSystem`. -/
@[grind =]
theorem isHallSystem_iff {ℋ : Set (_root_.Subgroup G)} :
    IsHallSystem ℋ ↔
      (∀ K ∈ ℋ, ∃ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors ∧
        K.IsHallPiSubgroup (π : Set ℕ)) ∧
      (∀ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors →
        ∃! K, K ∈ ℋ ∧ K.IsHallPiSubgroup (π : Set ℕ)) ∧
      (∀ K₁ ∈ ℋ, ∀ K₂ ∈ ℋ, Commute (K₁ : Set G) (K₂ : Set G)) := by
  rfl

/-- Every member of a Hall system is a Hall `π`-subgroup for some subset `π` of prime divisors of
`|G|`. -/
theorem IsHallSystem.exists_isHallPiSubgroup {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ)
    {K : _root_.Subgroup G} (hK : K ∈ ℋ) :
    ∃ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors ∧ K.IsHallPiSubgroup (π : Set ℕ) :=
  hℋ.1 K hK

/-- For every subset `π` of prime divisors of `|G|`, a Hall system contains a unique Hall
`π`-subgroup. -/
theorem IsHallSystem.existsUnique {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ)
    {π : Finset ℕ} (hπ : π ⊆ (Nat.card G).primeFactors) :
    ∃! K, K ∈ ℋ ∧ K.IsHallPiSubgroup (π : Set ℕ) :=
  hℋ.2.1 π hπ

/-- Any two members of a Hall system permute as subgroups. -/
theorem IsHallSystem.commute {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ)
    {K₁ K₂ : _root_.Subgroup G} (hK₁ : K₁ ∈ ℋ) (hK₂ : K₂ ∈ ℋ) :
    Commute (K₁ : Set G) (K₂ : Set G) :=
  hℋ.2.2 K₁ hK₁ K₂ hK₂

/-- Every Hall `∅`-subgroup of a group `G` is equal to `⊥`. -/
theorem eq_bot_of_isHallPiSubgroup_empty {K : _root_.Subgroup G}
    (hK : K.IsHallPiSubgroup (∅ : Set ℕ)) : K = ⊥ := by
  have hsub : Subsingleton K := isPiGroup_empty_iff_subsingleton.mp hK.1
  exact eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)

/-- Every Hall system of `G` contains the trivial subgroup `⊥`. -/
theorem IsHallSystem.bot_mem {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ) :
    (⊥ : _root_.Subgroup G) ∈ ℋ := by
  obtain ⟨K, ⟨hKmem, hKpi⟩, _⟩ := hℋ.existsUnique (Finset.empty_subset _)
  simpa [eq_bot_of_isHallPiSubgroup_empty (by simpa using hKpi)] using hKmem

end HallSystemDefs

section HallSystemBasic

variable {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

/-- Restricting a prime set `π` to the prime divisors of `|G|` preserves `IsHallPiSubgroup`. -/
theorem isHallPiSubgroup_inter_primeFactors_iff {π : Set ℕ} {H : _root_.Subgroup G} :
    H.IsHallPiSubgroup (π ∩ ((Nat.card G).primeFactors : Set ℕ)) ↔ H.IsHallPiSubgroup π := by
  rw [isHallPiSubgroup_iff_of_finite, isHallPiSubgroup_iff_of_finite,
    isPiGroup_iff_prime_dvd_card, isPiGroup_iff_prime_dvd_card]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p hp hdvd ↦ (h1 p hp hdvd).1, fun p hp hpπ hdvd ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun p hp hdvd ↦ ⟨h1 p hp hdvd,
      Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (card_subgroup_dvd_card H), Nat.card_pos.ne'⟩⟩,
      fun p hp hpπ hdvd ↦ h2 p hp hpπ.1 hdvd⟩⟩
  have hmem : p ∈ ((Nat.card G).primeFactors : Set ℕ) :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans H.index_dvd_card, Nat.card_pos.ne'⟩
  exact h2 p hp ⟨hpπ, hmem⟩ hdvd

/-- The trivial subgroup `⊥` is a Hall `∅`-subgroup of `G`. -/
theorem isHallPiSubgroup_bot :
    (⊥ : _root_.Subgroup G).IsHallPiSubgroup (∅ : Set ℕ) := by
  rw [isHallPiSubgroup_iff_of_finite]
  exact ⟨IsPiGroup.of_bot ∅ G, fun p _ hp _ ↦ hp⟩

/-- The full subgroup `⊤` is a Hall `π(G)`-subgroup of `G`. -/
theorem isHallPiSubgroup_top :
    (⊤ : _root_.Subgroup G).IsHallPiSubgroup ((Nat.card G).primeFactors : Set ℕ) := by
  rw [isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
  refine ⟨fun p hp hdvd ↦ Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.card_pos.ne'⟩,
    fun p hp _ hdvd ↦ hp.not_dvd_one (_root_.Subgroup.index_top (G := G) ▸ hdvd)⟩
  simpa using hdvd

/-- Every Hall `π(G)`-subgroup of `G` is equal to `⊤`. -/
theorem eq_top_of_isHallPiSubgroup_primeFactors {K : _root_.Subgroup G}
    (hK : K.IsHallPiSubgroup ((Nat.card G).primeFactors : Set ℕ)) : K = ⊤ := by
  rw [← index_eq_one]
  by_contra hne
  let p := K.index.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd : p ∣ K.index := Nat.minFac_dvd K.index
  have hpG : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans K.index_dvd_card, Nat.card_pos.ne'⟩
  exact hK.not_dvd_index hp hpG hdvd

/-- Every Hall system of `G` contains the full subgroup `⊤`. -/
theorem IsHallSystem.top_mem {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ) :
    (⊤ : _root_.Subgroup G) ∈ ℋ := by
  obtain ⟨K, ⟨hKmem, hKpi⟩, _⟩ := hℋ.existsUnique (Finset.Subset.refl _)
  simpa [eq_top_of_isHallPiSubgroup_primeFactors hKpi] using hKmem

/-- If `N` is a normal Hall `π`-subgroup of `G`, then `N` is the unique Hall `π`-subgroup of `G`.
-/
theorem IsHallPiSubgroup.eq_of_normal {π : Set ℕ} {N H : _root_.Subgroup G} [N.Normal]
    (hN : N.IsHallPiSubgroup π) (hH : H.IsHallPiSubgroup π) : H = N := by
  have hpi : IsPiGroup π (H.map (QuotientGroup.mk' N)) := hH.1.map (QuotientGroup.mk' N)
  have hcard_one : Nat.card (H.map (QuotientGroup.mk' N)) = 1 := by
    by_contra hne
    let p := (Nat.card (H.map (QuotientGroup.mk' N))).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hdvd : p ∣ Nat.card (H.map (QuotientGroup.mk' N)) := Nat.minFac_dvd _
    have hpπ : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hpi) p hp hdvd
    have hdvd_idx : p ∣ N.index := by
      rw [N.index_eq_card]
      exact hdvd.trans (_root_.Subgroup.card_subgroup_dvd_card _)
    exact hN.not_dvd_index hp hpπ hdvd_idx
  have hmap_bot : H.map (QuotientGroup.mk' N) = ⊥ :=
    _root_.Subgroup.eq_bot_of_card_eq _ hcard_one
  have hle : H ≤ N := by
    rw [← QuotientGroup.ker_mk' N, ← _root_.Subgroup.map_eq_bot_iff]
    exact hmap_bot
  exact _root_.Subgroup.eq_of_le_of_card_ge hle (hN.natCard_eq hH).le

/-- Every normal Hall `π`-subgroup of `G` belongs to every Hall system of `G`. -/
theorem IsHallSystem.mem_of_normal {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ)
    {π : Set ℕ} {N : _root_.Subgroup G} [N.Normal] (hN : N.IsHallPiSubgroup π) : N ∈ ℋ := by
  classical
  let π₀ : Finset ℕ := (Nat.card G).primeFactors.filter (· ∈ π)
  have hπ₀_sub : π₀ ⊆ (Nat.card G).primeFactors := Finset.filter_subset _ _
  have hπ₀_eq : (π₀ : Set ℕ) = π ∩ ((Nat.card G).primeFactors : Set ℕ) := by
    ext p
    simp [π₀]
    tauto
  have hN₀ : N.IsHallPiSubgroup (π₀ : Set ℕ) := by
    rw [hπ₀_eq]
    exact isHallPiSubgroup_inter_primeFactors_iff.mpr hN
  obtain ⟨K, ⟨hKmem, hKpi⟩, _⟩ := hℋ.existsUnique hπ₀_sub
  rwa [← IsHallPiSubgroup.eq_of_normal hN₀ hKpi]

end HallSystemBasic

section HallSystemTransport

variable {G G' : Type*} [Group G] [Group G']

/-- Group isomorphisms transport Hall systems. -/
theorem IsHallSystem.map_mulEquiv {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ)
    (e : G ≃* G') : IsHallSystem (_root_.Subgroup.map e.toMonoidHom '' ℋ) := by
  have hcard : Nat.card G' = Nat.card G := Nat.card_congr e.symm.toEquiv
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨π, hπ, hKpi⟩ := hℋ.exists_isHallPiSubgroup hK
    exact ⟨π, hcard ▸ hπ, hKpi.map_mulEquiv e⟩
  · intro π hπ
    obtain ⟨K, ⟨hKmem, hKpi⟩, huniq⟩ := hℋ.existsUnique (hcard ▸ hπ)
    refine ⟨K.map e.toMonoidHom, ⟨⟨K, hKmem, rfl⟩, hKpi.map_mulEquiv e⟩, ?_⟩
    rintro _ ⟨⟨K', hK'mem, rfl⟩, hK'pi⟩
    have hK'pi' : K'.IsHallPiSubgroup (π : Set ℕ) :=
      (isHallPiSubgroup_map_mulEquiv_iff e).mp hK'pi
    rw [huniq K' ⟨hK'mem, hK'pi'⟩]
  · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
    rw [Commute, SemiconjBy, _root_.Subgroup.coe_map, _root_.Subgroup.coe_map,
      MulEquiv.coe_toMonoidHom, ← Set.image_mul, ← Set.image_mul]
    exact congrArg (Set.image e) (hℋ.commute hK₁ hK₂).eq

/-- Equivalence invariance of `PaperLib.Subgroup.IsHallSystem` under group isomorphisms. -/
@[grind =]
theorem isHallSystem_image_map_mulEquiv_iff {ℋ : Set (_root_.Subgroup G)} (e : G ≃* G') :
    IsHallSystem (_root_.Subgroup.map e.toMonoidHom '' ℋ) ↔ IsHallSystem ℋ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have himg : _root_.Subgroup.map e.symm.toMonoidHom ''
      (_root_.Subgroup.map e.toMonoidHom '' ℋ) = ℋ := by
    ext K
    simp only [Set.mem_image, exists_exists_and_eq_and]
    have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
      ext x; exact e.symm_apply_apply x
    constructor
    · rintro ⟨K', hK', rfl⟩
      simpa [_root_.Subgroup.map_map, hcomp] using hK'
    · intro hK
      refine ⟨K, hK, ?_⟩
      rw [_root_.Subgroup.map_map, hcomp, _root_.Subgroup.map_id]
  rwa [himg] at hm

/-- Conjugation by any group element preserves Hall systems. -/
theorem IsHallSystem.conj_smul {ℋ : Set (_root_.Subgroup G)} (hℋ : IsHallSystem ℋ) (g : G) :
    IsHallSystem ((fun K : _root_.Subgroup G ↦ MulAut.conj g • K) '' ℋ) :=
  hℋ.map_mulEquiv (MulAut.conj g)

end HallSystemTransport

/-! ### 2. System normalizers and invariance -/

section SystemNormalizer

variable {G G' : Type*} [Group G] [Group G']

/-- The *system normalizer* `PaperLib.Subgroup.systemNormalizer ℋ` of a collection of subgroups `ℋ`
of `G` is the intersection `⨅ K ∈ ℋ, Subgroup.normalizer (K : Set G)`. -/
def systemNormalizer (ℋ : Set (_root_.Subgroup G)) : _root_.Subgroup G :=
  ⨅ K ∈ ℋ, _root_.Subgroup.normalizer (K : Set G)

/-- Definitional expansion of `PaperLib.Subgroup.systemNormalizer`. -/
theorem systemNormalizer_def (ℋ : Set (_root_.Subgroup G)) :
    systemNormalizer ℋ = ⨅ K ∈ ℋ, _root_.Subgroup.normalizer (K : Set G) := by
  rfl

/-- Membership characterization for `PaperLib.Subgroup.systemNormalizer`: `g ∈ D(ℋ)` if and only
if `g` normalizes every subgroup `K ∈ ℋ`. -/
@[grind =]
theorem mem_systemNormalizer_iff {ℋ : Set (_root_.Subgroup G)} {g : G} :
    g ∈ systemNormalizer ℋ ↔ ∀ K ∈ ℋ, g ∈ _root_.Subgroup.normalizer (K : Set G) := by
  simp [systemNormalizer_def]

/-- Pushing a system normalizer forward along a group isomorphism yields the system normalizer of
the transported collection. -/
theorem systemNormalizer_map_mulEquiv (ℋ : Set (_root_.Subgroup G)) (e : G ≃* G') :
    (systemNormalizer ℋ).map e.toMonoidHom =
      systemNormalizer (_root_.Subgroup.map e.toMonoidHom '' ℋ) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [_root_.Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_systemNormalizer_iff,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    _root_.Subgroup.mem_normalizer_iff]
  refine forall₂_congr fun K _ ↦ ?_
  constructor
  · intro hk h
    simpa [map_mul, map_inv] using hk (e.symm h)
  · intro hk h
    simpa [map_mul, map_inv] using hk (e h)

/-- Conjugation equivariance of `PaperLib.Subgroup.systemNormalizer`. -/
theorem systemNormalizer_conj_smul (ℋ : Set (_root_.Subgroup G)) (g : G) :
    MulAut.conj g • systemNormalizer ℋ =
      systemNormalizer ((fun K : _root_.Subgroup G ↦ MulAut.conj g • K) '' ℋ) :=
  systemNormalizer_map_mulEquiv ℋ (MulAut.conj g)

section SystemNormalizerPred

/-- A subgroup `D ≤ G` of a finite group `G` is a *system normalizer*
(`PaperLib.Subgroup.IsSystemNormalizer`) if `D = PaperLib.Subgroup.systemNormalizer ℋ` for some
Hall system `ℋ` of `G`. -/
def IsSystemNormalizer (D : _root_.Subgroup G) : Prop :=
  ∃ ℋ : Set (_root_.Subgroup G), IsHallSystem ℋ ∧ D = systemNormalizer ℋ

/-- Definitional expansion of `PaperLib.Subgroup.IsSystemNormalizer`. -/
theorem isSystemNormalizer_def (D : _root_.Subgroup G) :
    IsSystemNormalizer D =
      (∃ ℋ : Set (_root_.Subgroup G), IsHallSystem ℋ ∧ D = systemNormalizer ℋ) := by
  rfl

/-- Logical characterization of `PaperLib.Subgroup.IsSystemNormalizer`. -/
@[grind =]
theorem isSystemNormalizer_iff {D : _root_.Subgroup G} :
    IsSystemNormalizer D ↔
      ∃ ℋ : Set (_root_.Subgroup G), IsHallSystem ℋ ∧ D = systemNormalizer ℋ := by
  rfl

/-- Conjugation by any element preserves system normalizers. -/
theorem IsSystemNormalizer.conj_smul {D : _root_.Subgroup G} (hD : IsSystemNormalizer D) (g : G) :
    IsSystemNormalizer (MulAut.conj g • D) := by
  obtain ⟨ℋ, hℋ, rfl⟩ := hD
  exact ⟨_, hℋ.conj_smul g, systemNormalizer_conj_smul ℋ g⟩

/-- Group isomorphisms transport system normalizers. -/
theorem IsSystemNormalizer.map_mulEquiv {D : _root_.Subgroup G} (hD : IsSystemNormalizer D)
    (e : G ≃* G') : IsSystemNormalizer (D.map e.toMonoidHom) := by
  obtain ⟨ℋ, hℋ, rfl⟩ := hD
  exact ⟨_, hℋ.map_mulEquiv e, systemNormalizer_map_mulEquiv ℋ e⟩

/-- Equivalence invariance of `PaperLib.Subgroup.IsSystemNormalizer` under group isomorphisms. -/
@[grind =]
theorem isSystemNormalizer_map_mulEquiv_iff {D : _root_.Subgroup G} (e : G ≃* G') :
    IsSystemNormalizer (D.map e.toMonoidHom) ↔ IsSystemNormalizer D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  simpa [_root_.Subgroup.map_map, hcomp] using hm

end SystemNormalizerPred

section FiniteSystemNormalizer

variable [Finite G]

/-- In a finite nilpotent group `G`, the unique system normalizer is `⊤`. -/
theorem isSystemNormalizer_of_isNilpotent [_root_.Group.IsNilpotent G] {D : _root_.Subgroup G} :
    IsSystemNormalizer D ↔ D = ⊤ := by
  constructor
  · rintro ⟨ℋ, hℋ, rfl⟩
    rw [eq_top_iff]
    intro g _
    rw [mem_systemNormalizer_iff]
    intro K hK
    obtain ⟨π, _, hKpi⟩ := hℋ.exists_isHallPiSubgroup hK
    have hKnorm : K.Normal := hKpi.normal_of_isNilpotent
    rw [_root_.Subgroup.normalizer_eq_top]
    trivial
  · rintro rfl
    let ℋ : Set (_root_.Subgroup G) :=
      { K : _root_.Subgroup G | ∃ π : Finset ℕ, π ⊆ (Nat.card G).primeFactors ∧
        K = _root_.Subgroup.piCore (π : Set ℕ) G }
    refine ⟨ℋ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro K ⟨π, hπ, rfl⟩
      exact ⟨π, hπ,
        _root_.Subgroup.isHallPiSubgroup_piCore_of_isNilpotent (π := (π : Set ℕ)) (G := G)⟩
    · intro π hπ
      refine ⟨_root_.Subgroup.piCore (π : Set ℕ) G,
        ⟨⟨π, hπ, rfl⟩,
          _root_.Subgroup.isHallPiSubgroup_piCore_of_isNilpotent (π := (π : Set ℕ)) (G := G)⟩,
        ?_⟩
      rintro K ⟨_, hKpi⟩
      exact (_root_.Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent).mp hKpi
    · rintro K₁ ⟨_, _, rfl⟩ K₂ ⟨_, _, rfl⟩
      exact _root_.Subgroup.commute_coe_of_le_normalizer_left
        _root_.Subgroup.le_normalizer_of_normal
    · symm
      rw [eq_top_iff]
      intro g _
      rw [mem_systemNormalizer_iff]
      rintro K ⟨_, _, rfl⟩
      rw [_root_.Subgroup.normalizer_eq_top]
      trivial

end FiniteSystemNormalizer

end SystemNormalizer

end Subgroup

/-! ### 3. Minimum system-normalizer intersection count -/

namespace Group

section MinIntersection

/-- The *minimum system-normalizer intersection count* of a finite group `G`, defined as the least
positive cardinality of a nonempty finite collection of system normalizers of `G` whose intersection
equals `Subgroup.hypercenter G` (and `0` if no such collection exists). -/
noncomputable def minSystemNormalizerInterCount (G : Type*) [_root_.Group G] : ℕ :=
  sInf { k : ℕ | ∃ F : Finset (_root_.Subgroup G), F.Nonempty ∧ F.card = k ∧
    (∀ D ∈ F, Subgroup.IsSystemNormalizer D) ∧ (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G }

/-- Definitional expansion of `PaperLib.Group.minSystemNormalizerInterCount`. -/
theorem minSystemNormalizerInterCount_def (G : Type*) [_root_.Group G] :
    minSystemNormalizerInterCount G =
      sInf { k : ℕ | ∃ F : Finset (_root_.Subgroup G), F.Nonempty ∧ F.card = k ∧
        (∀ D ∈ F, Subgroup.IsSystemNormalizer D) ∧
        (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G } := by
  rfl

variable {G : Type*} [_root_.Group G]

/-- Upper bound for `PaperLib.Group.minSystemNormalizerInterCount` from an explicit nonempty finite
set of system normalizers intersecting in `Subgroup.hypercenter G`. -/
theorem minSystemNormalizerInterCount_le_of_exists (F : Finset (_root_.Subgroup G))
    (hF_ne : F.Nonempty) (hsys : ∀ D ∈ F, Subgroup.IsSystemNormalizer D)
    (hinter : (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G) :
    minSystemNormalizerInterCount G ≤ F.card :=
  Nat.sInf_le ⟨F, hF_ne, rfl, hsys, hinter⟩

/-- Lower bound for `PaperLib.Group.minSystemNormalizerInterCount` when every nonempty finite set
of system normalizers intersecting in `Subgroup.hypercenter G` has cardinality at least `m`. -/
theorem le_minSystemNormalizerInterCount_of_forall {m : ℕ}
    (hne : ∃ F : Finset (_root_.Subgroup G), F.Nonempty ∧
      (∀ D ∈ F, Subgroup.IsSystemNormalizer D) ∧ (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G)
    (hlb : ∀ F : Finset (_root_.Subgroup G), F.Nonempty →
      (∀ D ∈ F, Subgroup.IsSystemNormalizer D) →
      (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G → m ≤ F.card) :
    m ≤ minSystemNormalizerInterCount G := by
  obtain ⟨F₀, hF₀_ne, hF₀_sys, hF₀_int⟩ := hne
  refine le_csInf ⟨F₀.card, F₀, hF₀_ne, rfl, hF₀_sys, hF₀_int⟩ ?_
  rintro k ⟨F, hF_ne, rfl, hsys, hinter⟩
  exact hlb F hF_ne hsys hinter

/-- Exact characterization of `PaperLib.Group.minSystemNormalizerInterCount G = m` via matching
lower and upper Finset bounds. -/
theorem minSystemNormalizerInterCount_eq_of_bounds {m : ℕ}
    (hex : ∃ F : Finset (_root_.Subgroup G), F.Nonempty ∧ F.card = m ∧
      (∀ D ∈ F, Subgroup.IsSystemNormalizer D) ∧ (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G)
    (hlb : ∀ F : Finset (_root_.Subgroup G), F.Nonempty →
      (∀ D ∈ F, Subgroup.IsSystemNormalizer D) →
      (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter G → m ≤ F.card) :
    minSystemNormalizerInterCount G = m := by
  obtain ⟨F, hF_ne, rfl, hsys, hinter⟩ := hex
  exact le_antisymm
    (minSystemNormalizerInterCount_le_of_exists F hF_ne hsys hinter)
    (le_minSystemNormalizerInterCount_of_forall ⟨F, hF_ne, hsys, hinter⟩ hlb)

private theorem iInf_image_finset_eq [DecidableEq (_root_.Subgroup G)] {k : ℕ}
    (D : Fin k → _root_.Subgroup G) :
    (⨅ d ∈ Finset.univ.image D, d) = ⨅ i, D i := by
  ext x
  simp only [_root_.Subgroup.mem_iInf, Finset.mem_image]
  exact ⟨fun h i ↦ h (D i) ⟨i, Finset.mem_univ i, rfl⟩, by rintro h d ⟨i, _, rfl⟩; exact h i⟩

/-- Indexed-family lower bound for `PaperLib.Group.minSystemNormalizerInterCount` when
`Subgroup.hypercenter G ≠ ⊤`. -/
theorem le_minSystemNormalizerInterCount_of_forall_family {m : ℕ}
    (hhyper : _root_.Subgroup.hypercenter G ≠ ⊤)
    (hex : ∃ (k : ℕ) (D : Fin k → _root_.Subgroup G),
      (∀ i, Subgroup.IsSystemNormalizer (D i)) ∧ (⨅ i, D i) = _root_.Subgroup.hypercenter G)
    (hlb : ∀ (k : ℕ) (D : Fin k → _root_.Subgroup G),
      (∀ i, Subgroup.IsSystemNormalizer (D i)) →
      (⨅ i, D i) = _root_.Subgroup.hypercenter G → m ≤ k) :
    m ≤ minSystemNormalizerInterCount G := by
  classical
  have toFinset : ∀ (k : ℕ) (D : Fin k → _root_.Subgroup G),
      (∀ i, Subgroup.IsSystemNormalizer (D i)) → (⨅ i, D i) = _root_.Subgroup.hypercenter G →
      ∃ F : Finset (_root_.Subgroup G), F.Nonempty ∧ F.card ≤ k ∧
        (∀ d ∈ F, Subgroup.IsSystemNormalizer d) ∧
        (⨅ d ∈ F, d) = _root_.Subgroup.hypercenter G := by
    intro k D hsys hinter
    let F := Finset.univ.image D
    have hinterF : (⨅ d ∈ F, d) = _root_.Subgroup.hypercenter G :=
      (iInf_image_finset_eq D).trans hinter
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hinterF
      exact hhyper hinterF.symm
    exact ⟨F, hF_ne, Finset.card_image_le.trans (by simp),
      fun d hd ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd; exact hsys i, hinterF⟩
  obtain ⟨k₀, D₀, hsys₀, hinter₀⟩ := hex
  obtain ⟨F₀, hF₀_ne, _, hF₀_sys, hF₀_int⟩ := toFinset k₀ D₀ hsys₀ hinter₀
  refine le_minSystemNormalizerInterCount_of_forall ⟨F₀, hF₀_ne, hF₀_sys, hF₀_int⟩ ?_
  intro F _ hsys hinter
  let e := F.equivFin
  let D : Fin F.card → _root_.Subgroup G := fun i ↦ (e.symm i).val
  have hinterD : (⨅ i, D i) = _root_.Subgroup.hypercenter G := by
    rw [← hinter]
    apply le_antisymm
    · refine le_iInf fun d ↦ le_iInf fun hd ↦ ?_
      exact iInf_le_of_le (e ⟨d, hd⟩) (by simp [D])
    · refine le_iInf fun i ↦ ?_
      exact iInf_le_of_le (e.symm i).val (iInf_le _ (e.symm i).property)
  exact hlb F.card D (fun i ↦ hsys _ (e.symm i).property) hinterD

/-- Indexed-family upper bound for `PaperLib.Group.minSystemNormalizerInterCount` when
`Subgroup.hypercenter G ≠ ⊤`. -/
theorem minSystemNormalizerInterCount_le_of_exists_family
    (hhyper : _root_.Subgroup.hypercenter G ≠ ⊤) {k : ℕ} (D : Fin k → _root_.Subgroup G)
    (hsys : ∀ i, Subgroup.IsSystemNormalizer (D i))
    (hinter : (⨅ i, D i) = _root_.Subgroup.hypercenter G) :
    minSystemNormalizerInterCount G ≤ k := by
  classical
  let F := Finset.univ.image D
  have hinterF : (⨅ d ∈ F, d) = _root_.Subgroup.hypercenter G :=
    (iInf_image_finset_eq D).trans hinter
  have hF_ne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hinterF
    exact hhyper hinterF.symm
  have hle : minSystemNormalizerInterCount G ≤ F.card :=
    minSystemNormalizerInterCount_le_of_exists F hF_ne
      (fun d hd ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd; exact hsys i) hinterF
  exact hle.trans (Finset.card_image_le.trans (by simp))

end MinIntersection

end Group

private theorem map_systemNormalizerFinset {H H' : Type*} [_root_.Group H] [_root_.Group H']
    (φ : H ≃* H') (F : Finset (_root_.Subgroup H)) (hF_ne : F.Nonempty)
    (hsys : ∀ D ∈ F, Subgroup.IsSystemNormalizer D)
    (hinter : (⨅ D ∈ F, D) = _root_.Subgroup.hypercenter H) :
    ∃ F' : Finset (_root_.Subgroup H'), F'.Nonempty ∧ F'.card = F.card ∧
      (∀ D' ∈ F', Subgroup.IsSystemNormalizer D') ∧
      (⨅ D' ∈ F', D') = _root_.Subgroup.hypercenter H' := by
  classical
  let mapSub : _root_.Subgroup H → _root_.Subgroup H' := _root_.Subgroup.map φ.toMonoidHom
  have hinj : Function.Injective mapSub := _root_.Subgroup.map_injective φ.injective
  let F' := F.image mapSub
  refine ⟨F', hF_ne.image mapSub, Finset.card_image_of_injective F hinj, ?_, ?_⟩
  · rintro D' hD'
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hD'
    exact (hsys D hD).map_mulEquiv φ
  · have hmap_inf : (⨅ D ∈ F, D).map φ.toMonoidHom = ⨅ D' ∈ F', D' := by
      ext y
      obtain ⟨x, rfl⟩ := φ.surjective y
      simp only [_root_.Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
        _root_.Subgroup.mem_iInf]
      constructor
      · rintro h D' hD'
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hD'
        rw [_root_.Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
        exact h D hD
      · intro h D hD
        have := h (mapSub D) (Finset.mem_image_of_mem mapSub hD)
        rwa [_root_.Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at this
    rw [← _root_.Subgroup.map_hypercenter_mulEquiv φ, ← hinter]
    exact hmap_inf.symm

/-- Group isomorphisms preserve `PaperLib.Group.minSystemNormalizerInterCount`. -/
theorem MulEquiv.minSystemNormalizerInterCount_eq {G G' : Type*} [_root_.Group G] [_root_.Group G']
    (e : G ≃* G') :
    Group.minSystemNormalizerInterCount G = Group.minSystemNormalizerInterCount G' := by
  simp only [Group.minSystemNormalizerInterCount_def]
  congr 1
  ext k
  constructor
  · rintro ⟨F, hF_ne, rfl, hsys, hinter⟩
    exact map_systemNormalizerFinset e F hF_ne hsys hinter
  · rintro ⟨F', hF'_ne, rfl, hsys', hinter'⟩
    exact map_systemNormalizerFinset e.symm F' hF'_ne hsys' hinter'

end PaperLib
